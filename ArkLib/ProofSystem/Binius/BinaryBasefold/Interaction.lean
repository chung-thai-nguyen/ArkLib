/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.ProofSystem.Binius.Interaction
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Opening

/-!
# Binary Basefold in the interaction layer

The legacy bridge embeds the Binary Basefold schedule and keeps the honest prover, verifier
checks, input relations, and challenge errors of the core-and-query protocol.
-/

@[expose] public section

noncomputable section

open OracleSpec OracleComp ProtocolSpec Interactive.Legacy AdditiveNTT
open Interaction.TwoParty.Lens
open scoped ENNReal NNReal

namespace Binius.BinaryBasefold.Interaction

variable {r : ℕ} [NeZero r] {L : Type} [Field L] [Fintype L] [DecidableEq L]
  [SampleableType L]
variable (K : Type) [Field K] [Fintype K] [DecidableEq K] [Fact (Fintype.card K = 2)]
  [Algebra K L]
local instance [Finite K] : Fact (Nat.Prime (ringChar K)) := ⟨CharP.prime_ringChar K⟩
variable (β : Fin r → L) [Fact (LinearIndependent K β)] [Fact (β 0 = 1)]
variable {ℓ R ϑ : ℕ} [NeZero ℓ] [NeZero R] [NeZero ϑ]
  {h_rate : ℓ + R < r} [Fact (ϑ ∣ ℓ)]
variable (γ : ℕ)

open Binius.Interaction (ambient challengeOracle draw nodeError)

section Full

variable {Context : Type} (multiplier : Multiplier Context L ℓ) {𝓑 : Fin 2 ↪ L}

local notation "fullSpec" =>
  fullPSpec K β γ (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate)

local notation "legacyFullVerifier" =>
  FullBinaryBasefold.fullOracleVerifier K β multiplier γ (ϑ := ϑ)
    (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑)

local notation "legacyFullReduction" =>
  FullBinaryBasefold.fullOracleReduction K β multiplier γ (ϑ := ϑ)
    (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑)

/-- The oracle tree for the core interaction followed by the proximity check. -/
abbrev fullProtocol := oracleProtocol fullSpec

/-- The original uniform challenge distribution indexed by the oracle tree. -/
def fullChallengeImpl := draw (pSpec := fullSpec)

/-- The core-and-query verifier in the interaction layer. -/
def fullVerifier := embedOracleVerifier
  (pSpec := fullSpec) (Oₛₒ := fun i : Empty => nomatch i)
  legacyFullVerifier

/-- The core-and-query reduction in the interaction layer. -/
def fullReduction := Binius.Interaction.reduction
  (pSpec := fullSpec) (outputInterface := fun i : Empty => nomatch i) legacyFullReduction

/-- The legacy challenge error at the corresponding challenge node. -/
def fullChallengeError :=
  nodeError (FullBinaryBasefold.fullRbrKnowledgeError K β γ (ϑ := ϑ)
    (h_ℓ_add_R_rate := h_rate))

local notation "fullStrictInput" =>
  strictRoundRelation (multpoly := multiplier.polynomial) K β (ϑ := ϑ)
    (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑) 0
local notation "fullInput" =>
  roundRelation (multpoly := multiplier.polynomial) K β (ϑ := ϑ)
    (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑) 0
local notation "fullError" =>
  ((∑ j, FullBinaryBasefold.fullRbrKnowledgeError K β γ (ϑ := ϑ)
    (h_ℓ_add_R_rate := h_rate) j : ℝ≥0) : ℝ≥0∞)

/-- The embedded reduction is perfectly complete on the exact-encoding input relation. -/
theorem fullReduction_perfectCompleteness :
    (fullReduction K β γ multiplier (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑)).completeness
      (challengeOracle (pSpec := fullSpec)) fullStrictInput acceptRejectOracleRel 0 :=
  Binius.Interaction.completeness
    (pSpec := fullSpec) (outputInterface := fun i : Empty => nomatch i) legacyFullReduction
    (FullBinaryBasefold.fullOracleReduction_perfectCompleteness K β multiplier γ (ϑ := ϑ)
      (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑) (init := ambient.init) (impl := ambient.impl))

/-- The embedded verifier keeps the same error at each challenge node. -/
theorem fullVerifier_rbrKnowledgeSoundness :
    (fullVerifier K β γ multiplier (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑))
      |>.rbrKnowledgeSoundnessOfNodes
        (fun stmt wit => (stmt, wit) ∈ fullInput)
        (fun _ _ out wit => (out, wit) ∈ acceptRejectOracleRel)
        (fullChallengeImpl K β γ (ϑ := ϑ) (h_rate := h_rate))
        (fullChallengeError K β γ (ϑ := ϑ) (h_rate := h_rate)) :=
  Binius.Interaction.rbrKnowledgeSoundness
    (pSpec := fullSpec) (outputInterface := fun i : Empty => nomatch i) legacyFullVerifier
    (FullBinaryBasefold.fullOracleVerifier_rbrKnowledgeSoundness K β multiplier γ (ϑ := ϑ)
      (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑) (init := ambient.init) (impl := ambient.impl))

/-- Ordinary knowledge soundness holds at the original sum of challenge errors. -/
theorem fullVerifier_knowledgeSoundness :
    (fullVerifier K β γ multiplier (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑))
      |>.classicalKnowledgeSoundness (challengeOracle (pSpec := fullSpec))
        fullInput acceptRejectOracleRel
        (knowledgeOutputDecoderOn (fullProtocol K β γ (ϑ := ϑ) (h_rate := h_rate)))
        fullError :=
  Binius.Interaction.knowledgeSoundness
    (pSpec := fullSpec) (outputInterface := fun i : Empty => nomatch i) legacyFullVerifier
    (FullBinaryBasefold.fullOracleVerifier_knowledgeSoundness K β multiplier γ (ϑ := ϑ)
      (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑) (init := ambient.init) (impl := ambient.impl))

/-- Ordinary soundness holds at the same sum of challenge errors. -/
theorem fullVerifier_soundness :
    (fullVerifier K β γ multiplier (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑))
      |>.soundness (challengeOracle (pSpec := fullSpec))
        (fullInput).language acceptRejectOracleRel.language fullError :=
  Binius.Interaction.soundness
    (pSpec := fullSpec) (outputInterface := fun i : Empty => nomatch i) legacyFullVerifier
    (FullBinaryBasefold.fullOracleVerifier_soundness K β multiplier γ (ϑ := ϑ)
      (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑) (init := ambient.init) (impl := ambient.impl))

local notation "concreteError" =>
  FullBinaryBasefold.concreteBinaryBasefoldKnowledgeError L ℓ R ϑ γ

/-- Ordinary knowledge soundness also holds at the original closed-form bound. -/
theorem fullVerifier_knowledgeSoundness_concrete :
    (fullVerifier K β γ multiplier (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑))
      |>.classicalKnowledgeSoundness (challengeOracle (pSpec := fullSpec))
        fullInput acceptRejectOracleRel
        (knowledgeOutputDecoderOn (fullProtocol K β γ (ϑ := ϑ) (h_rate := h_rate)))
        concreteError :=
  Binius.Interaction.knowledgeSoundness
    (pSpec := fullSpec) (outputInterface := fun i : Empty => nomatch i) legacyFullVerifier
    (FullBinaryBasefold.fullOracleVerifier_knowledgeSoundness_concrete K β multiplier γ
      (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑) (init := ambient.init)
      (impl := ambient.impl))

/-- Ordinary soundness holds at the same closed-form bound. -/
theorem fullVerifier_soundness_concrete :
    (fullVerifier K β γ multiplier (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑))
      |>.soundness (challengeOracle (pSpec := fullSpec))
        (fullInput).language acceptRejectOracleRel.language concreteError :=
  Binius.Interaction.soundness
    (pSpec := fullSpec) (outputInterface := fun i : Empty => nomatch i) legacyFullVerifier
    (FullBinaryBasefold.fullOracleVerifier_soundness_concrete K β multiplier γ (ϑ := ϑ)
      (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑) (init := ambient.init) (impl := ambient.impl))

end Full

section Openings

open MvPolynomial RingSwitching

variable {StmtIn WitIn : Type} (witnessEquiv : WitIn ≃ MultilinearPoly L ℓ)

local notation "openingSpec" =>
  ((!p[] : ProtocolSpec 0) ++ₚ fullPSpec K β γ (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate))
local notation "openingError" => ProductClaim.openingError K β γ (ϑ := ϑ) (h_rate := h_rate)

/-- The opening protocol, including the zero-message claim reduction. -/
abbrev openingProtocol := oracleProtocol openingSpec

/-- The uniform sampler for the opening protocol's challenge nodes. -/
def openingChallengeImpl := draw (pSpec := openingSpec)

/-- The error at the corresponding legacy opening challenge. -/
def openingChallengeError := nodeError openingError

section Product

variable {Context : Type} (multiplier : Multiplier Context L ℓ)
  (toClaim : StmtIn → Context × L)

local notation "legacyProductVerifier" =>
  ProductClaim.openingVerifier K β multiplier toClaim γ (ϑ := ϑ) (h_rate := h_rate)
local notation "legacyProductReduction" =>
  ProductClaim.openingReduction K β multiplier toClaim witnessEquiv γ
    (ϑ := ϑ) (h_rate := h_rate)

/-- The Interactive verifier for the product claim at `multiplier`. -/
def productVerifier := embedOracleVerifier
  (pSpec := openingSpec) (Oₛₒ := fun i : Empty => nomatch i) legacyProductVerifier

/-- The Interactive reduction for the product claim at `multiplier`. -/
def productReduction := Binius.Interaction.reduction
  (pSpec := openingSpec) (outputInterface := fun i : Empty => nomatch i) legacyProductReduction

local notation "productStrictInput" =>
  ProductClaim.strictInputRelation K β multiplier toClaim witnessEquiv
    (ϑ := ϑ) (h_rate := h_rate)
local notation "productInput" =>
  ProductClaim.inputRelation K β multiplier toClaim witnessEquiv (ϑ := ϑ) (h_rate := h_rate)

/-- The product opening is perfectly complete for exact first-oracle encodings. -/
theorem productReduction_perfectCompleteness :
    (productReduction K β γ witnessEquiv multiplier toClaim (ϑ := ϑ) (h_rate := h_rate))
      |>.completeness (challengeOracle (pSpec := openingSpec))
        productStrictInput acceptRejectOracleRel 0 :=
  Binius.Interaction.completeness
    (pSpec := openingSpec) (outputInterface := fun i : Empty => nomatch i) legacyProductReduction
    (ProductClaim.openingReduction_perfectCompleteness K β multiplier toClaim witnessEquiv _
      γ ambient.init ambient.impl (ϑ := ϑ) (h_rate := h_rate) (by exact Set.Subset.rfl))

/-- The product opening retains its round-by-round knowledge error. -/
theorem productVerifier_rbrKnowledgeSoundness :
    (productVerifier K β γ multiplier toClaim (ϑ := ϑ) (h_rate := h_rate))
      |>.rbrKnowledgeSoundnessOfNodes
        (fun stmt wit => (stmt, wit) ∈ productInput)
        (fun _ _ out wit => (out, wit) ∈ acceptRejectOracleRel)
        (openingChallengeImpl K β γ (ϑ := ϑ) (h_rate := h_rate))
        (openingChallengeError K β γ (ϑ := ϑ) (h_rate := h_rate)) :=
  Binius.Interaction.rbrKnowledgeSoundness
    (pSpec := openingSpec) (outputInterface := fun i : Empty => nomatch i) legacyProductVerifier
    (ProductClaim.openingVerifier_rbrKnowledgeSoundness K β multiplier toClaim witnessEquiv _
      γ ambient.init ambient.impl (ϑ := ϑ) (h_rate := h_rate) (by exact Set.Subset.rfl))

/-- Ordinary knowledge soundness of the product opening at the sum of its challenge errors. -/
theorem productVerifier_knowledgeSoundness :
    (productVerifier K β γ multiplier toClaim (ϑ := ϑ) (h_rate := h_rate))
      |>.classicalKnowledgeSoundness (challengeOracle (pSpec := openingSpec))
        productInput acceptRejectOracleRel
        (knowledgeOutputDecoderOn (openingProtocol K β γ (ϑ := ϑ) (h_rate := h_rate)))
        ((∑ j, openingError j : ℝ≥0) : ℝ≥0∞) :=
  Binius.Interaction.knowledgeSoundness
    (pSpec := openingSpec) (outputInterface := fun i : Empty => nomatch i) legacyProductVerifier
    (ProductClaim.openingVerifier_knowledgeSoundness K β multiplier toClaim witnessEquiv _
      γ ambient.init ambient.impl (ϑ := ϑ) (h_rate := h_rate) (by exact Set.Subset.rfl))

end Product

section Evaluation

variable (evalQuery : StmtIn → MLPEvalStatement L ℓ)

local notation "legacyEvaluationVerifier" =>
  Opening.openingVerifier K β evalQuery γ (ϑ := ϑ) (h_rate := h_rate)
local notation "legacyEvaluationReduction" =>
  Opening.openingReduction K β evalQuery witnessEquiv γ (ϑ := ϑ) (h_rate := h_rate)

/-- The Interactive verifier at the equality multiplier for the evaluation claim. -/
def evaluationVerifier := embedOracleVerifier
  (pSpec := openingSpec) (Oₛₒ := fun i : Empty => nomatch i) legacyEvaluationVerifier

/-- The Interactive reduction for the evaluation claim. -/
def evaluationReduction := Binius.Interaction.reduction
  (pSpec := openingSpec) (outputInterface := fun i : Empty => nomatch i) legacyEvaluationReduction

local notation "evaluationStrictInput" =>
  Opening.strictInputRelation K β evalQuery witnessEquiv (ϑ := ϑ) (h_rate := h_rate)
local notation "evaluationInput" =>
  Opening.inputRelation K β evalQuery witnessEquiv (ϑ := ϑ) (h_rate := h_rate)

/-- The evaluation opening is perfectly complete for exact first-oracle encodings. -/
theorem evaluationReduction_perfectCompleteness :
    (evaluationReduction K β γ witnessEquiv evalQuery (ϑ := ϑ) (h_rate := h_rate))
      |>.completeness (challengeOracle (pSpec := openingSpec))
        evaluationStrictInput acceptRejectOracleRel 0 :=
  Binius.Interaction.completeness
    (pSpec := openingSpec) (outputInterface := fun i : Empty => nomatch i) legacyEvaluationReduction
    (Opening.openingReduction_perfectCompleteness K β evalQuery witnessEquiv γ
      ambient.init ambient.impl (ϑ := ϑ) (h_rate := h_rate))

/-- The evaluation opening retains its round-by-round knowledge error. -/
theorem evaluationVerifier_rbrKnowledgeSoundness :
    (evaluationVerifier K β γ evalQuery (ϑ := ϑ) (h_rate := h_rate))
      |>.rbrKnowledgeSoundnessOfNodes
        (fun stmt wit => (stmt, wit) ∈ evaluationInput)
        (fun _ _ out wit => (out, wit) ∈ acceptRejectOracleRel)
        (openingChallengeImpl K β γ (ϑ := ϑ) (h_rate := h_rate))
        (openingChallengeError K β γ (ϑ := ϑ) (h_rate := h_rate)) :=
  Binius.Interaction.rbrKnowledgeSoundness
    (pSpec := openingSpec) (outputInterface := fun i : Empty => nomatch i) legacyEvaluationVerifier
    (Opening.openingVerifier_rbrKnowledgeSoundness K β evalQuery witnessEquiv γ
      ambient.init ambient.impl (ϑ := ϑ) (h_rate := h_rate))

/-- Ordinary knowledge soundness of the evaluation opening at the sum of its challenge errors. -/
theorem evaluationVerifier_knowledgeSoundness :
    (evaluationVerifier K β γ evalQuery (ϑ := ϑ) (h_rate := h_rate))
      |>.classicalKnowledgeSoundness (challengeOracle (pSpec := openingSpec))
        evaluationInput acceptRejectOracleRel
        (knowledgeOutputDecoderOn (openingProtocol K β γ (ϑ := ϑ) (h_rate := h_rate)))
        ((∑ j, openingError j : ℝ≥0) : ℝ≥0∞) :=
  Binius.Interaction.knowledgeSoundness
    (pSpec := openingSpec) (outputInterface := fun i : Empty => nomatch i) legacyEvaluationVerifier
    (Opening.openingVerifier_knowledgeSoundness K β evalQuery witnessEquiv γ
      ambient.init ambient.impl (ϑ := ϑ) (h_rate := h_rate))

end Evaluation
end Openings

end Binius.BinaryBasefold.Interaction
