/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.ProofSystem.Binius.Interaction
public import ArkLib.ProofSystem.Binius.FRIBinius.RingSwitch

/-!
# Tensor ring switching in the Interactive framework

The reduction forwards the input oracle and returns a packed-polynomial evaluation claim
together with the original query and batching challenge. Completeness uses exact first-oracle
encodings at both endpoints; knowledge soundness uses the existing proximity relations.
-/

@[expose] public section

noncomputable section

namespace Binius.FRIBinius.Interaction.RingSwitch

open Module RingSwitching.Packing
open scoped NNReal Binius.FRIBinius

variable (κ : ℕ) {L : Type} [Field L] [Fintype L] [DecidableEq L] [SampleableType L]
  (K : Type) [Field K] [Algebra K L] (β : Basis (Fin (2 ^ κ)) K L)
  {𝔽₂ : Type} [Field 𝔽₂] [Fintype 𝔽₂] [Fact (Fintype.card 𝔽₂ = 2)]
  [Algebra 𝔽₂ L] {r : ℕ} [NeZero r] (b : Basis (Fin r) 𝔽₂ L)
  {ℓ ℓ' R ϑ : ℕ} [NeZero ℓ'] [NeZero R] [NeZero ϑ] [Fact (ϑ ∣ ℓ')]
  (h_rate : ℓ' + R < r) (h_dim : ℓ = ℓ' + κ)

local notation "profile" => biniusProfile κ L K β
local notation "interface" =>
  FRIBinius.RingSwitch.inputInterface b (ϑ := ϑ) h_rate
local notation "context" => FRIBinius.RingSwitch.Context κ (L := L) (ℓ := ℓ)

/-- The tensor ring-switching reduction with no changes to its oracle interfaces. -/
def reduction := Binius.Interaction.reduction
  (FRIBinius.RingSwitch.reduction κ K β b (ϑ := ϑ) h_rate h_dim)

omit [NeZero R] in
/-- Exact input encodings give exact output encodings for the packed evaluation claim. -/
theorem perfectCompleteness :
    (reduction κ K β b (ϑ := ϑ) h_rate h_dim).completeness
      Binius.Interaction.challengeOracle
      (TensorPrefix.relIn profile h_dim (interface).strictView)
      ((TensorPrefix.commitment (interface).strictView).evalRelWithContext context) 0 :=
  Binius.Interaction.completeness _
    (TensorPrefix.perfectCompleteness profile h_dim (interface).strictView
      Binius.Interaction.ambient.init Binius.Interaction.ambient.impl)

omit [NeZero R] in
/-- The reduction preserves the existing round-by-round knowledge error on each challenge. -/
theorem rbrKnowledgeSoundness :
    (reduction κ K β b (ϑ := ϑ) h_rate h_dim).verifier.rbrKnowledgeSoundnessOfNodes
      (fun x w => (x, w) ∈ TensorPrefix.relIn profile h_dim interface)
      (fun _ _ out w => (out, w) ∈
        (TensorPrefix.commitment interface).evalRelWithContext context)
      Binius.Interaction.draw (Binius.Interaction.nodeError (TensorPrefix.rbrError profile)) :=
  Binius.Interaction.rbrKnowledgeSoundness _
    (FRIBinius.RingSwitch.verifier_rbrKnowledgeSoundness κ K β b (ϑ := ϑ) h_rate h_dim
      Binius.Interaction.ambient.init Binius.Interaction.ambient.impl)

omit [NeZero R] in
/-- The ordinary knowledge error is the batching error plus the relocation sumcheck error. -/
theorem knowledgeSoundness :
    (reduction κ K β b (ϑ := ϑ) h_rate h_dim).verifier.classicalKnowledgeSoundness
      Binius.Interaction.challengeOracle
      (TensorPrefix.relIn profile h_dim interface)
      ((TensorPrefix.commitment interface).evalRelWithContext context)
      (Interactive.Legacy.knowledgeOutputDecoderOn _)
      (κ / Fintype.card L + ℓ' * (2 / Fintype.card L) : ℝ≥0) :=
  Binius.Interaction.knowledgeSoundness _
    (FRIBinius.RingSwitch.verifier_knowledgeSoundness κ K β b (ϑ := ϑ) h_rate h_dim
      Binius.Interaction.ambient.init Binius.Interaction.ambient.impl)

end Binius.FRIBinius.Interaction.RingSwitch
