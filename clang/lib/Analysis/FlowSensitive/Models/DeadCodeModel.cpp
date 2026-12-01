//===-- DeadCodeModel.cpp ---------------------------------------*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "clang/Analysis/FlowSensitive/Models/DeadCodeModel.h"

#include "clang/AST/ASTContext.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/ParentMapContext.h"
#include "clang/AST/Stmt.h"
#include "clang/Analysis/CFG.h"
#include "clang/Analysis/FlowSensitive/DataflowEnvironment.h"
#include "clang/Analysis/FlowSensitive/Formula.h"
#include "clang/Analysis/FlowSensitive/NoopLattice.h"
#include "clang/Analysis/FlowSensitive/Value.h"

namespace clang::dataflow {
namespace {

enum class EvaluatedBool { Unknown, True, False };

const Formula *buildFormula(const Expr *E, const Environment &Env) {
  if (!E)
    return nullptr;

  E = E->IgnoreParenImpCasts();
  if (!E->getType()->isBooleanType())
    return nullptr;

  Value *V = Env.getValue(*E);
  if (!V) {
    if (const auto *Ref = dyn_cast<DeclRefExpr>(E))
      V = Env.getValue(*Ref->getDecl());
  }

  if (const auto *BV = dyn_cast_or_null<BoolValue>(V))
    return &BV->formula();

  auto &Arena = Env.arena();

  if (const auto *BL = dyn_cast<CXXBoolLiteralExpr>(E))
    return &Arena.makeLiteral(BL->getValue());

  if (const auto *U = dyn_cast<UnaryOperator>(E)) {
    if (U->getOpcode() == UO_LNot) {
      if (const Formula *Sub = buildFormula(U->getSubExpr(), Env))
        return &Arena.makeNot(*Sub);
    }
  }

  if (const auto *BO = dyn_cast<BinaryOperator>(E)) {
    const Formula *Left = buildFormula(BO->getLHS(), Env);
    const Formula *Right = buildFormula(BO->getRHS(), Env);
    if (Left && Right) {
      switch (BO->getOpcode()) {
      case BO_LAnd:
        return &Arena.makeAnd(*Left, *Right);
      case BO_LOr:
        return &Arena.makeOr(*Left, *Right);
      case BO_EQ:
        return &Arena.makeEquals(*Left, *Right);
      case BO_NE:
        return &Arena.makeNot(Arena.makeEquals(*Left, *Right));
      default:
        break;
      }
    }
  }

  return nullptr;
}

EvaluatedBool evaluateCondition(const Expr *Cond, const Environment &Env) {
  const Formula *F = buildFormula(Cond, Env);
  if (!F)
    return EvaluatedBool::Unknown;

  if (Env.proves(*F))
    return EvaluatedBool::True;

  if (Env.proves(Env.arena().makeNot(*F)))
    return EvaluatedBool::False;

  return EvaluatedBool::Unknown;
}

const IfStmt *getEnclosingIf(const Stmt *S, ASTContext &Ctx) {
  const Stmt *Curr = S;
  while (Curr) {
    const auto &Parents = Ctx.getParents(*Curr);
    if (Parents.empty())
      return nullptr;

    // FIXME : Parents[0] is not always the correct choice
    const Stmt *ParentStmt = Parents[0].get<Stmt>();
    if (!ParentStmt)
      return nullptr;

    if (const auto *If = dyn_cast<IfStmt>(ParentStmt)) {
      if (If->getCond() == Curr)
        return If;
      return nullptr;
    }

    if (isa<ImplicitCastExpr>(ParentStmt) || isa<ParenExpr>(ParentStmt) ||
        isa<ExprWithCleanups>(ParentStmt) || isa<UnaryOperator>(ParentStmt) ||
        isa<BinaryOperator>(ParentStmt)) {
      Curr = ParentStmt;
      continue;
    }

    return nullptr;
  }
  return nullptr;
}

// Invalidate state of variables passed as non-const reference arguments.
bool checkFunctionParamByRef(Environment &Env,
                             const CallExpr *Call) {
  auto Callee = Call->getDirectCallee();
  if (Callee) {
    for (unsigned int i = 0, E = std::min(Call->getNumArgs(),
                                          Callee->getNumParams());
          i < E; i++) {
      const ParmVarDecl *Param = Callee->getParamDecl(i);
      const Expr *Arg = Call->getArg(i);
      bool IsNonConstRef =
          !Param->getType().getNonReferenceType().isConstQualified();
      QualType NonRefType = Param->getType().getNonReferenceType();
      if (IsNonConstRef && Param->getType()->isReferenceType() &&
        NonRefType->isBooleanType()) {
        if (const auto *Loc = Env.getStorageLocation(*Arg)) {
          Env.setValue(*Loc, Env.makeAtomicBoolValue());
        }
      }
    }
    return true;
  }

  return false;
}

// Invalidate state of variables captured by reference in a lambda
void checkCapturedVariables(LambdaExpr::capture_range Captures, Environment &Env) {
  for (const clang::LambdaCapture &Capture : Captures) {
    if (Capture.getCaptureKind() == clang::LCK_ByRef) {
      const auto *Var = dyn_cast<VarDecl>(Capture.getCapturedVar());
      if (!Var || !Var->getType()->isBooleanType())
        continue;

      // TODO: use ExprMutationAnalyzer to check for modifications
      if (const auto *Loc = Env.getStorageLocation(*Var)) {
        Env.setValue(*Loc, Env.makeAtomicBoolValue());
      }
    }
  }
}

bool checkLambdaCallCaptureByRef(Environment &Env,
                                 const CXXOperatorCallExpr *Call) {
  if (!Call || Call->getOperator() != clang::OO_Call) {
    return false;
  }

  const Expr *Callee = Call->getArg(0)->IgnoreParenCasts();
  const auto *Lambda = [&]() -> const LambdaExpr * {
    if (const auto *DRE = dyn_cast<DeclRefExpr>(Callee)) {
      if (const auto *VD = dyn_cast<VarDecl>(DRE->getDecl())) {
        if (const Expr *Init = VD->getInit())
          return dyn_cast<LambdaExpr>(Init->IgnoreUnlessSpelledInSource());
      }
    }
    return dyn_cast<LambdaExpr>(Callee->IgnoreUnlessSpelledInSource());
  }();

  if (!Lambda)
    return false;

  checkCapturedVariables(Lambda->captures(), Env);
  return true;
}

// Invalidate state of variables captured by reference in a lambda function
// that is used as a function parameter
bool checkLambdaAsParam(Environment &Env, const Stmt *S) {
  const auto *CCall = dyn_cast<CXXConstructExpr>(S);
  if (!CCall)
    return false;

  auto Ctor = CCall->getConstructor();
  if (!Ctor || Ctor->getParent()->isLambda())
    return false;
  
  for (const Expr *Arg :
                   llvm::ArrayRef(CCall->getArgs(), CCall->getNumArgs())) {
    if (!Arg)
      continue;

    const Expr *ThisCall = Arg->IgnoreParenImpCasts();
    if (!ThisCall)
      continue;

    clang::QualType Type = ThisCall->getType();
    if (Type->isReferenceType()) {
      Type = Type->getPointeeType();
    }
    const auto *Record = Type->getAsCXXRecordDecl();
    if (!Record || !Record->isLambda())
      continue;

    const clang::CXXMethodDecl *Method = Record->getLambdaCallOperator();
    if (!Method || !Method->getBody())
      continue;

    auto Captures = Record->captures();
    checkCapturedVariables(Captures, Env);
  }

  return true;
}
} // namespace

DeadCodeDiagnoser::DeadCodeDiagnoser() = default;

// TODO: add support for modifications via captured pointers.
void DeadCodeModel::transfer(const CFGElement &E, NoopLattice &State,
                             Environment &Env) {
  /*auto StmtElt = E.getAs<CFGStmt>();
  if (!StmtElt)
    return;
  
  const auto *Call = dyn_cast<CallExpr>(StmtElt->getStmt());
  if (Call) {
    if (const auto *CCall = dyn_cast<CXXOperatorCallExpr>(Call)) {
      if (checkLambdaCallCaptureByRef(Env, CCall))
        return;
    
    }
    checkFunctionParamByRef(Env, Call);
  }
  checkLambdaAsParam(Env, StmtElt->getStmt());*/
  
}

DeadCodeDiagnoser::ResultType DeadCodeDiagnoser::operator()(
    const CFGElement &Elt, ASTContext &Ctx,
    const TransferStateForDiagnostics<NoopLattice> &State) {

  auto StmtElt = Elt.getAs<CFGStmt>();
  if (!StmtElt)
    return {};

  const IfStmt *If = getEnclosingIf(StmtElt->getStmt(), Ctx);
  if (!If)
    return {};

  if (If->getBeginLoc().isInvalid() ||
      Ctx.getSourceManager().isInSystemHeader(If->getBeginLoc()))
    return {};
  // FIXME: check then and else locations

  if (!State.Env.allows(State.Env.arena().makeLiteral(true)))
    return {};

  if (DiagnosedIfs.contains(If))
    return {};

  EvaluatedBool CondResult = evaluateCondition(If->getCond(), State.Env);

  ResultType Diagnostics;
  // FIXME: add markers to the first stmt of a compound stmt
  if (CondResult == EvaluatedBool::True && If->getElse()) {
    DiagnosedIfs.insert(If);
    Diagnostics.push_back(
        {If->getElse()->getBeginLoc(), DiagnosticType::Unreachable});
  } else if (CondResult == EvaluatedBool::False) {
    DiagnosedIfs.insert(If);
    Diagnostics.push_back(
        {If->getThen()->getBeginLoc(), DiagnosticType::Unreachable});
  }

  return Diagnostics;
}

} // namespace clang::dataflow
