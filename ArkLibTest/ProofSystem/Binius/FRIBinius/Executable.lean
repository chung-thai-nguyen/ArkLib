/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/

import ArkLibTest.ProofSystem.RingSwitching.Conformance.BiniusComposition
import ArkLib.ProofSystem.Binius.FRIBinius.Executable.Completeness
import ArkLib.ProofSystem.Binius.FRIBinius.Executable.Soundness

/-!
# Security of both executable FRI-Binius openings

The executable reductions have perfect completeness on the exact encoding relation. We check
ordinary knowledge soundness and soundness with two folds per block and distinct bases.
-/

open OracleComp OracleSpec Module
open Binius.BinaryBasefold
open ArkLibTest.RingSwitchingConformance.BiniusComposition BbfGf16Parameters

noncomputable section

namespace ArkLibTest.FRIBinius.Executable

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fintype Gf16 := Fintype.ofFinite Gf16
local instance : DecidableEq Gf16 := Classical.decEq Gf16
local instance : SampleableType Gf16 := SampleableType.ofFintype Gf16
local instance : Fact (Fintype.card (ZMod 2) = 2) := ⟨by simp⟩
local instance : Fact ((1 : ℕ) ∣ 1) := ⟨by decide⟩
/-- Reorder the two nonconstant directions; packing and folding need not use the same basis. -/
private def domainBasis : Basis (Fin 4) (ZMod 2) Gf16 := basis.reindex (Equiv.swap 1 2)

local instance : Fact (LinearIndependent (ZMod 2) ⇑domainBasis) :=
  ⟨domainBasis.linearIndependent⟩

local instance : Fact (domainBasis 0 = 1) := ⟨by
  rw [domainBasis, Basis.reindex_apply, show (Equiv.swap (1 : Fin 4) 2).symm 0 = 0 by decide]
  exact betaBasis_zero⟩

private def coords (x : Gf16) (u : Fin 2 → Fin 2) : ZMod 2 :=
  basis.repr x (finFunctionFinEquiv u)

private theorem rate : 1 + 1 < 2 ^ 2 := by decide
private theorem dimensions : 3 = 1 + 2 := rfl

private abbrev unrolled :=
  Binius.FRIBinius.Executable.unrolledReduction (K := ZMod 2) (ϑ := 1) (⇑basis) (⇑domainBasis)
    coords dimensions rate 8 ⟨basis, rfl, rfl⟩

private abbrev modular :=
  Binius.FRIBinius.Executable.modularReduction (K := ZMod 2) (ϑ := 1) (⇑basis) (⇑domainBasis)
    coords dimensions rate 8 ⟨basis, rfl, rfl⟩

variable {σ : Type} (init : ProbComp σ) (impl : QueryImpl []ₒ (StateT σ ProbComp))

example : OracleProof.perfectCompleteness init impl
    (Binius.FRIBinius.Executable.strictInputRelation (ϑ := 1) basis domainBasis rate dimensions)
    unrolled :=
  Binius.FRIBinius.Executable.unrolledReduction_perfectCompleteness
    (ϑ := 1) basis domainBasis rate dimensions 8 coords rfl init impl

example : OracleProof.perfectCompleteness init impl
    (Binius.FRIBinius.Executable.strictInputRelation (ϑ := 1) basis domainBasis rate dimensions)
    modular :=
  Binius.FRIBinius.Executable.modularReduction_perfectCompleteness
    (ϑ := 1) basis domainBasis rate dimensions 8 coords rfl init impl

example : OracleProof.knowledgeSoundness init impl
    (Binius.FRIBinius.Executable.inputRelation (ϑ := 1) basis domainBasis rate dimensions)
    (unrolled.verifier (Oₛₒ := fun i : Empty => nomatch i))
    (∑ i, Binius.FRIBinius.Executable.unrolledError (ϑ := 1) basis domainBasis rate 8 i) :=
  Binius.FRIBinius.Executable.unrolledVerifier_knowledgeSoundness
    (ϑ := 1) basis domainBasis rate 8 dimensions coords rfl init impl

example : OracleProof.knowledgeSoundness init impl
    (Binius.FRIBinius.Executable.inputRelation (ϑ := 1) basis domainBasis rate dimensions)
    (modular.verifier (Oₛₒ := fun i : Empty => nomatch i))
    (∑ i, Binius.FRIBinius.Executable.modularError (ϑ := 1) basis domainBasis rate 8 i) :=
  Binius.FRIBinius.Executable.modularVerifier_knowledgeSoundness
    (ϑ := 1) basis domainBasis rate 8 dimensions coords rfl init impl

section TwoFolds

open Binius.FRIBinius.Executable

local instance : Fact ((2 : ℕ) ∣ 2) := ⟨dvd_refl 2⟩

private theorem rateTwo : 2 + 1 < 4 := by decide
private theorem dimensionsTwo : 4 = 2 + 2 := rfl

private abbrev relationTwo := inputRelation (ϑ := 2) basis domainBasis rateTwo dimensionsTwo

example :
    let V := (unrolledReduction (ϑ := 2) (⇑basis) (⇑domainBasis) coords dimensionsTwo rateTwo 16
      ⟨basis, rfl, rfl⟩).verifier (Oₛₒ := fun i : Empty => nomatch i)
    let err := Binius.FRIBinius.Unrolled.concreteErrorWithBlockSize 2
      (L := Gf16) (ℓ' := 2) (R := 1) (ϑ := 2) 16
    OracleProof.knowledgeSoundness init impl relationTwo V err ∧
      OracleProof.soundness init impl relationTwo.language V err :=
  ⟨unrolledVerifier_knowledgeSoundness_withBlockSize (ϑ := 2) basis domainBasis rateTwo 16
      dimensionsTwo coords rfl init impl,
    unrolledVerifier_soundness_withBlockSize (ϑ := 2) basis domainBasis rateTwo 16
      dimensionsTwo coords rfl init impl⟩

example :
    let V := (modularReduction (ϑ := 2) (⇑basis) (⇑domainBasis) coords dimensionsTwo rateTwo 16
      ⟨basis, rfl, rfl⟩).verifier (Oₛₒ := fun i : Empty => nomatch i)
    let err := Binius.FRIBinius.RingSwitch.concreteErrorWithBlockSize 2
      (L := Gf16) (ℓ' := 2) (R := 1) (ϑ := 2) 16
    OracleProof.knowledgeSoundness init impl relationTwo V err ∧
      OracleProof.soundness init impl relationTwo.language V err :=
  ⟨modularVerifier_knowledgeSoundness_withBlockSize (ϑ := 2) basis domainBasis rateTwo 16
      dimensionsTwo coords rfl init impl,
    modularVerifier_soundness_withBlockSize (ϑ := 2) basis domainBasis rateTwo 16
      dimensionsTwo coords rfl init impl⟩

end TwoFolds

end ArkLibTest.FRIBinius.Executable

/--
info: 'Binius.FRIBinius.Executable.unrolledVerifier_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.FRIBinius.Executable.unrolledVerifier_rbrKnowledgeSoundness

/--
info: 'Binius.FRIBinius.Executable.modularVerifier_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.FRIBinius.Executable.modularVerifier_rbrKnowledgeSoundness
