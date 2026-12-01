//===--- DataflowDeadCodeCheck.cpp - clang-tidy-------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "DataflowDeadCodeCheck.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/DeclCXX.h"
#include "clang/ASTMatchers/ASTMatchFinder.h"
#include "clang/ASTMatchers/ASTMatchers.h"
#include "clang/Analysis/FlowSensitive/Models/DeadCodeModel.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/Support/Error.h"
#include <cassert>
#include <optional>
#include <utility>

#include "clang/Analysis/FlowSensitive/MatchSwitch.h"
#include "clang/Analysis/CFG.h"
using namespace clang::dataflow;

namespace clang::tidy::bugprone {

using ast_matchers::MatchFinder;
using dataflow::DeadCodeDiagnoser;
using dataflow::DeadCodeModel;
using Diagnoser = DeadCodeDiagnoser;
using Diagnostic = DeadCodeDiagnoser::DiagnosticEntry;
using ResultType = Diagnoser::ResultType;

static constexpr llvm::StringLiteral FuncID("fun");

//template <typename AnalysisT, typename Diagnostic>
llvm::Expected<llvm::SmallVector<Diagnostic>>
diagnoseFunction(const FunctionDecl &FuncDecl, ASTContext &ASTCtx,
                 DiagnosisCallbacks<DeadCodeModel, Diagnostic> Diagnoser,
                 DataflowAnalysisContext::Options CtxOptions) {
  std::int64_t MaxSATIterations = kDefaultMaxSATIterations;
  std::int32_t MaxBlockVisits = kDefaultMaxBlockVisits;

  llvm::Expected<AdornedCFG> Context = AdornedCFG::build(FuncDecl);
  if (!Context)
    return Context.takeError();

  auto Solver = std::make_unique<WatchedLiteralsSolver>(MaxSATIterations);
  DataflowAnalysisContext AnalysisContext(*Solver, CtxOptions);
  Environment Env(AnalysisContext, FuncDecl);
  DeadCodeModel Analysis = createAnalysis<DeadCodeModel>(ASTCtx, Env);
  llvm::SmallVector<Diagnostic> Diagnostics;
  CFGEltCallbacksTypeErased PostAnalysisCallbacks;
  if (Diagnoser.Before) {
    PostAnalysisCallbacks.Before =
        [&ASTCtx, &Diagnoser,
         &Diagnostics](const CFGElement &Elt,
                       const TypeErasedDataflowAnalysisState &State) mutable {
          auto EltDiagnostics = Diagnoser.Before(
              Elt, ASTCtx,
              TransferStateForDiagnostics<typename DeadCodeModel::Lattice>(
                  llvm::any_cast<const typename DeadCodeModel::Lattice &>(
                      State.Lattice.Value),
                  State.Env));
          llvm::move(EltDiagnostics, std::back_inserter(Diagnostics));
        };
  }
  if (Diagnoser.After) {
    PostAnalysisCallbacks.After =
        [&ASTCtx, &Diagnoser,
         &Diagnostics](const CFGElement &Elt,
                       const TypeErasedDataflowAnalysisState &State) mutable {
          auto EltDiagnostics = Diagnoser.After(
              Elt, ASTCtx,
              TransferStateForDiagnostics<typename DeadCodeModel::Lattice>(
                  llvm::any_cast<const typename DeadCodeModel::Lattice &>(
                      State.Lattice.Value),
                  State.Env));
          llvm::move(EltDiagnostics, std::back_inserter(Diagnostics));
        };
  }
  if (llvm::Error Err =
          runTypeErasedDataflowAnalysis(*Context, Analysis, Env,
                                        PostAnalysisCallbacks, MaxBlockVisits)
              .takeError())
    return std::move(Err);

  if (Solver->reachedLimit())
    return llvm::createStringError(llvm::errc::interrupted,
                                   "SAT solver timed out");

  return Diagnostics;
}

static std::optional<ResultType> analyzeFunction(const FunctionDecl &FuncDecl) {
  ASTContext &ASTCtx = FuncDecl.getASTContext();

  if (!FuncDecl.doesThisDeclarationHaveABody()) {
    return std::nullopt;
  }

  Diagnoser DiagnoserInstance;
  ResultType Diagnostics;

  clang::dataflow::DiagnosisCallbacks<DeadCodeModel, Diagnostic> Callbacks = {
    nullptr,
    DiagnoserInstance
  };

  DataflowAnalysisContext::Options CtxOptions;
  CtxOptions.ContextSensitiveOpts = ContextSensitiveOptions{2};

  if (llvm::Error E =
          diagnoseFunction(
              FuncDecl, ASTCtx, Callbacks, CtxOptions)
              .moveInto(Diagnostics)) {
    llvm::dbgs() << "Dataflow analysis failed: " << llvm::toString(std::move(E))
                 << ".\n";
    return std::nullopt;
  }



  return Diagnostics;
}

void DataflowDeadCodeCheck::registerMatchers(MatchFinder *Finder) {
  using namespace ast_matchers;
  Finder->addMatcher(
    functionDecl(
      isDefinition(),
      unless(isExpansionInSystemHeader()),
      unless(isTemplateInstantiation()),
      unless(hasDeclContext(cxxRecordDecl(isLambda())))
    )
    .bind(FuncID), this);
}

static unsigned FunctionCount = 0;

void DataflowDeadCodeCheck::check(const MatchFinder::MatchResult &Result) {
  const auto *FD = Result.Nodes.getNodeAs<FunctionDecl>(FuncID);
  
  if (Result.SourceManager->getDiagnostics().hasUncompilableErrorOccurred())
    return;

  const auto *FuncDecl = Result.Nodes.getNodeAs<FunctionDecl>(FuncID);
  assert(FuncDecl && "invalid FuncDecl matcher");
  if (FuncDecl->isImplicit()
    || Result.SourceManager->isInSystemHeader(FuncDecl->getLocation())
    || FuncDecl->isTemplated() || FuncDecl->isTemplateInstantiation())
    return;

  if (const auto Diagnostics = analyzeFunction(*FuncDecl)) {
    for (const auto &[Loc, Type] : *Diagnostics) {
      switch (Type) {
      case Diagnoser::DiagnosticType::Unreachable:
        diag(Loc, "unreachable code");
        break;
      }
    }
  }
  // FIXME: Clear DiagnosedIfs
}

} // namespace clang::tidy::bugprone
