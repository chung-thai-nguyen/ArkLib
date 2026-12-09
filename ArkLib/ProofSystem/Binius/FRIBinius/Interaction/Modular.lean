/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.ProofSystem.Binius.Interaction
public import ArkLib.ProofSystem.Binius.FRIBinius.RingSwitch

/-!
# Modular FRI-Binius in the Interactive framework

The Interactive oracle tree embeds the existing tensor ring-switching reduction followed by the
Binary Basefold opening. Its prover and verifier preserve the legacy messages and query answers.
-/

@[expose] public section

noncomputable section

namespace Binius.FRIBinius.Interaction.Modular

open Module OracleComp OracleSpec RingSwitching.Packing
open scoped NNReal ENNReal Binius.FRIBinius

variable (κ : ℕ) {L : Type} [Field L] [Fintype L] [DecidableEq L] [SampleableType L]
  (K : Type) [Field K] [Algebra K L] (β : Basis (Fin (2 ^ κ)) K L)
  {𝔽₂ : Type} [Field 𝔽₂] [Fintype 𝔽₂] [Fact (Fintype.card 𝔽₂ = 2)]
  [Algebra 𝔽₂ L] [DecidableEq 𝔽₂] {r : ℕ} [NeZero r]
  (b : Basis (Fin r) 𝔽₂ L) [Fact (b 0 = 1)]
  {ℓ ℓ' R ϑ : ℕ} [NeZero ℓ'] [NeZero R] [NeZero ϑ] [Fact (ϑ ∣ ℓ')]
  (h_rate : ℓ' + R < r) (h_dim : ℓ = ℓ' + κ)

/-- The Interactive tree for the frontend and the subsequent Binary Basefold opening. -/
abbrev protocol (γ : ℕ) := Interactive.Legacy.oracleProtocol
  (RingSwitch.pSpec κ K β b (ϑ := ϑ) h_rate γ)

/-- The source evaluation claim and proximity of the first oracle to the packed encoding. -/
abbrev inputRelation := TensorPrefix.relIn (biniusProfile κ L K β) h_dim
  (RingSwitch.inputInterface b (ϑ := ϑ) h_rate)

/-- The same evaluation claim with an exact first-oracle encoding. -/
abbrev strictInputRelation := TensorPrefix.relIn (biniusProfile κ L K β) h_dim
  (RingSwitch.inputInterface b (ϑ := ϑ) h_rate).strictView

/-- The modular prover and verifier on the same Interactive oracle tree. -/
def reduction (γ : ℕ) := Binius.Interaction.reduction
  (outputInterface := fun i : Empty => nomatch i)
  (RingSwitch.fullReduction κ K β b (ϑ := ϑ) h_rate h_dim γ)

/-- The modular verifier on the Interactive oracle tree. -/
abbrev verifier (γ : ℕ) := (reduction κ K β b (ϑ := ϑ) h_rate h_dim γ).verifier

/-- The honest modular prover on the same oracle tree. -/
abbrev prover (γ : ℕ) := (reduction κ K β b (ϑ := ϑ) h_rate h_dim γ).prover

/-- The unchanged modular challenge sampler. -/
abbrev challengeOracle (γ : ℕ) := Binius.Interaction.challengeOracle
  (pSpec := RingSwitch.pSpec κ K β b (ϑ := ϑ) h_rate γ)

/-- Exact packed encodings give perfect completeness in the Interactive execution game. -/
theorem perfectCompleteness (γ : ℕ) :
    (reduction κ K β b (ϑ := ϑ) h_rate h_dim γ).completeness
      (challengeOracle κ K β b (ϑ := ϑ) h_rate γ)
      (strictInputRelation κ K β b (ϑ := ϑ) h_rate h_dim) acceptRejectOracleRel 0 :=
  Binius.Interaction.completeness
    (outputInterface := fun i : Empty => nomatch i)
    (RingSwitch.fullReduction κ K β b (ϑ := ϑ) h_rate h_dim γ)
    (RingSwitch.fullReduction_perfectCompleteness κ K β b (ϑ := ϑ) h_rate h_dim γ
      Binius.Interaction.ambient.init Binius.Interaction.ambient.impl)

/-- Round-by-round knowledge soundness transfers with the same error at each challenge. -/
theorem rbrKnowledgeSoundness (γ : ℕ) :
    (verifier κ K β b (ϑ := ϑ) h_rate h_dim γ).rbrKnowledgeSoundnessOfNodes
      (fun stmt w => (stmt, w) ∈ inputRelation κ K β b (ϑ := ϑ) h_rate h_dim)
      (fun _ _ out w => (out, w) ∈ acceptRejectOracleRel)
      (Binius.Interaction.draw (pSpec := RingSwitch.pSpec κ K β b (ϑ := ϑ) h_rate γ))
      (Binius.Interaction.nodeError (RingSwitch.fullError κ K β b (ϑ := ϑ) h_rate γ)) :=
  Binius.Interaction.rbrKnowledgeSoundness
    (outputInterface := fun i : Empty => nomatch i)
    (RingSwitch.fullVerifier κ K β b (ϑ := ϑ) h_rate h_dim γ)
    (RingSwitch.fullVerifier_rbrKnowledgeSoundness κ K β b (ϑ := ϑ) h_rate h_dim γ
      Binius.Interaction.ambient.init Binius.Interaction.ambient.impl)

/-- Ordinary knowledge soundness at the sum of the original challenge errors. -/
theorem knowledgeSoundness (γ : ℕ) :
    (verifier κ K β b (ϑ := ϑ) h_rate h_dim γ).classicalKnowledgeSoundness
      (challengeOracle κ K β b (ϑ := ϑ) h_rate γ)
      (inputRelation κ K β b (ϑ := ϑ) h_rate h_dim) acceptRejectOracleRel
      (Interactive.Legacy.knowledgeOutputDecoderOn (protocol κ K β b (ϑ := ϑ) h_rate γ))
      (↑(∑ j, RingSwitch.fullError κ K β b (ϑ := ϑ) h_rate γ j) : ℝ≥0∞) :=
  Binius.Interaction.knowledgeSoundness
    (outputInterface := fun i : Empty => nomatch i)
    (RingSwitch.fullVerifier κ K β b (ϑ := ϑ) h_rate h_dim γ)
    (RingSwitch.fullVerifier_knowledgeSoundness κ K β b (ϑ := ϑ) h_rate h_dim γ
      Binius.Interaction.ambient.init Binius.Interaction.ambient.impl)

/-- Ordinary soundness for the input language at the same challenge-error sum. -/
theorem soundness (γ : ℕ) :
    (verifier κ K β b (ϑ := ϑ) h_rate h_dim γ).soundness
      (challengeOracle κ K β b (ϑ := ϑ) h_rate γ)
      (inputRelation κ K β b (ϑ := ϑ) h_rate h_dim).language acceptRejectOracleRel.language
      (↑(∑ j, RingSwitch.fullError κ K β b (ϑ := ϑ) h_rate γ j) : ℝ≥0∞) :=
  Binius.Interaction.soundness
    (outputInterface := fun i : Empty => nomatch i)
    (RingSwitch.fullVerifier κ K β b (ϑ := ϑ) h_rate h_dim γ)
    (RingSwitch.fullVerifier_soundness κ K β b (ϑ := ϑ) h_rate h_dim γ
      Binius.Interaction.ambient.init Binius.Interaction.ambient.impl)

end Binius.FRIBinius.Interaction.Modular
