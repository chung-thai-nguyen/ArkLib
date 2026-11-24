/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

import Lean
import ArkLib.ProofSystem.Binius.BinaryBasefold.FactorizedRound
import ArkLib.ProofSystem.Binius.BinaryBasefold.Steps

/-!
# Binary Basefold steps: axioms of the leaf theorems

The round-by-round knowledge soundness and the perfect completeness of the four
Binary Basefold steps (fold, commit, relay, final sum-check) at their own extractors,
knowledge-state functions and errors depend only on the standard axioms. The core interaction
composes these leaves, so a `sorry` reaching any of them would taint every composite.
The factorized sum-check check compares two rounds of the table implementation with the
polynomial implementation at arbitrary challenges.
-/

open Binius.BinaryBasefold.CoreInteraction
open Binius.BinaryBasefold.FactorizedRound
open Sumcheck Sumcheck.Structured

open Lean Elab Command

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for n in #[
      ``foldOracleVerifier_rbrKnowledgeSoundnessWith,
      ``commitOracleVerifier_rbrKnowledgeSoundnessWith,
      ``relayOracleVerifier_rbrKnowledgeSoundnessWith,
      ``finalSumcheckOracleVerifier_rbrKnowledgeSoundnessWith,
      ``foldOracleReduction_perfectCompleteness,
      ``commitOracleReduction_perfectCompleteness,
      ``relayOracleReduction_perfectCompleteness,
      ``finalSumcheckOracleReduction_perfectCompleteness,
      ``initialResidualPolynomial_eq,
      ``roundMessage_eq,
      ``restrict_residualPolynomial_eq] do
    let axioms ← collectAxioms n
    unless axioms.all allowed.contains do
      throwError "{n} depends on unexpected axioms: {axioms}"

example {L : Type} [Field L] [DecidableEq L] (t m : MultilinearPoly L 2) (c₀ c₁ : L) :
    let a := fun y : Fin 2 → Fin 2 => m.val.eval (y : Fin 2 → L)
    let b := fun y : Fin 2 → Fin 2 => t.val.eval (y : Fin 2 → L)
    let factors₀ := FactorTables.ofFunctions a b
    let factors₁ := restrict (0 : Fin 2) factors₀ c₀
    let factors₂ := restrict (1 : Fin 2) factors₁ c₁
    let H₀ := computeInitialSumcheckPolyExecutable 2 t m
    let H₁ := projectToNextSumcheckPolyExecutable 2 0 H₀ c₀
    let H₂ := projectToNextSumcheckPolyExecutable 2 1 H₁ c₁
    roundMessage (0 : Fin 2) factors₀ = getSumcheckRoundPolyExecutable 2 (boolDomain L 2) 0 H₀ ∧
      roundMessage (1 : Fin 2) factors₁ = getSumcheckRoundPolyExecutable 2 (boolDomain L 2) 1 H₁ ∧
      H₂.val = residualPolynomial factors₂ := by
  intro a b factors₀ factors₁ factors₂ H₀ H₁ H₂
  have h₀ : H₀.val = residualPolynomial factors₀ :=
    initialResidualPolynomial_eq t m a b (fun _ => rfl) (fun _ => rfl)
  have h₁ : H₁.val = residualPolynomial factors₁ :=
    restrict_residualPolynomial_eq (0 : Fin 2) factors₀ H₀ h₀ c₀
  have hMsg₀ : roundMessage (0 : Fin 2) factors₀ =
      getSumcheckRoundPolyExecutable 2 (boolDomain L 2) 0 H₀ :=
    roundMessage_eq (0 : Fin 2) factors₀ H₀ h₀
  have hMsg₁ : roundMessage (1 : Fin 2) factors₁ =
      getSumcheckRoundPolyExecutable 2 (boolDomain L 2) 1 H₁ :=
    roundMessage_eq (1 : Fin 2) factors₁ H₁ h₁
  have h₂ : H₂.val = residualPolynomial factors₂ :=
    restrict_residualPolynomial_eq (1 : Fin 2) factors₁ H₁ h₁ c₁
  exact ⟨hMsg₀, hMsg₁, h₂⟩
