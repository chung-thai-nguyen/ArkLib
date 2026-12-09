/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.FRIBinius.Executable
public import ArkLib.ProofSystem.Binius.FRIBinius.Unrolled.General

/-!
# Verifier agreement for executable unrolled FRI-Binius

The batching prefix carries the tensor in basis coordinates. The Binary BaseFold suffix uses
the original message and challenge types. Decoding the prefix preserves the full verification
computation, including rejection.
-/

@[expose] public section

namespace Binius.FRIBinius.Executable

open AdditiveNTT Module OracleSpec ProtocolSpec RingSwitching RingSwitching.Packing
open BinaryBasefold
open scoped Binius.FRIBinius

local instance : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩

variable {κ ℓ ℓ' R ϑ r : ℕ}
variable {K L : Type} [Field K] [Field L] [Fintype L] [DecidableEq L] [SampleableType L]
  [Algebra K L] [Algebra (ZMod 2) L] [NeZero r]
variable [NeZero ℓ'] [NeZero R] [NeZero ϑ] [Fact (ϑ ∣ ℓ')]
variable (β : Basis (Fin (2 ^ κ)) K L) (b : Basis (Fin r) (ZMod 2) L)
variable (hRate : ℓ' + R < r) (γ : ℕ)

/-- Decode the batching prefix and retain the original opening messages and challenges. -/
noncomputable def unrolledTranscriptMap :
    TranscriptMap (unrolledPSpec (κ := κ) (ϑ := ϑ) (⇑b) hRate γ)
      (Unrolled.pSpec κ K β b (ϑ := ϑ) hRate γ) :=
  (TensorPrefix.Computable.headTranscriptMap (biniusProfile κ L K β)).append
    (TranscriptMap.refl (openingPSpec (ϑ := ϑ) (⇑b) hRate γ))

/-- Decode the batching carrier and leave the Binary BaseFold suffix unchanged. -/
noncomputable def decodeUnrolledTranscript
    (tr : (unrolledPSpec (κ := κ) (ϑ := ϑ) (⇑b) hRate γ).FullTranscript) :
    (Unrolled.pSpec κ K β b (ϑ := ϑ) hRate γ).FullTranscript :=
  (unrolledTranscriptMap (ϑ := ϑ) β b hRate γ).decodeFull tr

omit [NeZero R] in
private theorem decodeUnrolledTranscript_eq
    (tr : (unrolledPSpec (κ := κ) (ϑ := ϑ) (⇑b) hRate γ).FullTranscript) :
    decodeUnrolledTranscript β b hRate γ tr =
      TensorPrefix.Computable.decodeHeadTranscript (biniusProfile κ L K β) tr.fst ++ₜ tr.snd :=
  TranscriptMap.decodeFull_append
    (TensorPrefix.Computable.headTranscriptMap (biniusProfile κ L K β))
    (TranscriptMap.refl (openingPSpec (ϑ := ϑ) (⇑b) hRate γ)) tr

variable [Fact (b 0 = 1)]

/-- Unrolled FRI-Binius returns the same verifier result on every executable transcript
as the specification on the decoded transcript. The coordinates must agree with the
packing basis; no honest-prover or input-relation hypothesis is needed. -/
theorem unrolledReduction_verify_eq
    (coordinates : L → (Fin κ → Fin 2) → K)
    (hc : coordinates = fun x u => β.repr x (finFunctionFinEquiv u))
    (h : ℓ = ℓ' + κ) (stmt : (Fin ℓ → L) × L)
    (ost : ∀ j, inputOracleFamily (ϑ := ϑ) (⇑b) hRate j)
    (tr : (unrolledPSpec (κ := κ) (ϑ := ϑ) (⇑b) hRate γ).FullTranscript) :
    (((unrolledReduction (ϑ := ϑ) (⇑β) (⇑b) coordinates h hRate γ ⟨β, rfl, hc⟩).verifier
      (Oₛₒ := fun i : Empty => nomatch i)).toVerifier
      (Oₛₒ := fun i : Empty => nomatch i)).verify
        (stmt, ost) tr =
      ((Unrolled.fullVerifier κ K β b (ϑ := ϑ) hRate h γ).toVerifier
        (Oₛₒ := fun i : Empty => nomatch i)).verify
          (stmt, ost) (decodeUnrolledTranscript β b hRate γ tr) := by
  let P := biniusProfile κ L K β
  let a := binaryBasefoldInput L b ℓ' R ϑ hRate
  have hb : (⇑β ∘ finFunctionFinEquiv) = ⇑P.basis :=
    (biniusProfile_basis_eq κ L K β).symm
  have hcoords : coordinates = fun x u => P.basis.repr x u := by
    simpa only [P, biniusProfile_basis_repr_eq] using hc
  have hHead : (TensorPrefix.Computable.headVerifier (TensorPrefix.commitment a).OStmt
      (⇑β ∘ finFunctionFinEquiv) coordinates h).toVerifier.verify (stmt, ost) tr.fst =
      (TensorPrefix.headVerifier P h a).toVerifier.verify (stmt, ost)
        (TensorPrefix.Computable.decodeHeadTranscript P tr.fst) := by
    rw [hb, hcoords]
    exact TensorPrefix.Computable.headVerifier_verify_decodeHeadTranscript P h a stmt ost tr.fst
  rw [decodeUnrolledTranscript_eq]
  unfold unrolledReduction appendOpeningReduction OracleReduction.append
    Unrolled.fullVerifier appendOpeningVerifier
  conv_lhs => erw [OracleVerifier.append_toVerifier (Oₛ₃ := fun i : Empty => nomatch i)]
  conv_rhs => erw [OracleVerifier.append_toVerifier (Oₛ₃ := fun i : Empty => nomatch i)]
  simp only [Verifier.append, FullTranscript.append_fst, FullTranscript.append_snd]
  change (do
      let s ← (TensorPrefix.Computable.headVerifier (TensorPrefix.commitment a).OStmt
        (⇑β ∘ finFunctionFinEquiv) coordinates h).toVerifier.verify (stmt, ost) tr.fst
      ((ProductClaim.openingVerifier (ZMod 2) b (multiplier (⇑β) coordinates h ⟨β, rfl, hc⟩)
        (ProductSumcheck.Statement.claim (m := ℓ')) γ (ϑ := ϑ) (h_rate := hRate)).toVerifier
        (Oₛₒ := fun i : Empty => nomatch i)).verify s tr.snd) = _
  rw [hHead, multiplier_eq (⇑β) coordinates h ⟨β, rfl, hc⟩ β rfl hc]
  rfl

end Binius.FRIBinius.Executable
