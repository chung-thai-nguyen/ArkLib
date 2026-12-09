/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.ProofSystem.Binius.FRIBinius.Executable
public import ArkLib.ProofSystem.Binius.FRIBinius.RingSwitch

/-!
# Agreement of the executable modular FRI-Binius verifier

The original verifier reads a decoded ring-switching prefix. The Binary Basefold opening
verifies the same remaining transcript without conversion.
-/

@[expose] public section

namespace Binius.FRIBinius.Executable

open Module ProtocolSpec RingSwitching RingSwitching.Packing
open scoped Binius.FRIBinius

local instance : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩

variable {κ ℓ ℓ' R ϑ r : ℕ}
variable {K L : Type} [Field K] [Field L] [Fintype L] [DecidableEq L] [SampleableType L]
  [Algebra K L] [Algebra (ZMod 2) L] [NeZero r]
variable [NeZero ℓ'] [NeZero R] [NeZero ϑ] [Fact (ϑ ∣ ℓ')]
variable (β : Basis (Fin (2 ^ κ)) K L) (b : Basis (Fin r) (ZMod 2) L)

/-- Decode the ring-switching prefix and retain the original opening messages and challenges. -/
noncomputable def modularTranscriptMap (hRate : ℓ' + R < r) (γ : ℕ) :
    TranscriptMap (modularPSpec (κ := κ) (ϑ := ϑ) (⇑b) hRate γ)
      (Binius.FRIBinius.RingSwitch.pSpec κ K β b (ϑ := ϑ) hRate γ) :=
  (TensorPrefix.Computable.ringSwitchTranscriptMap (biniusProfile κ L K β)).append
    (TranscriptMap.refl (openingPSpec (ϑ := ϑ) (⇑b) hRate γ))

omit [NeZero R] in
/-- Only the modular wire's ring-switching prefix is decoded. -/
theorem modularTranscriptMap_decodeFull (hRate : ℓ' + R < r) (γ : ℕ)
    (tr : (modularPSpec (κ := κ) (ϑ := ϑ) (⇑b) hRate γ).FullTranscript) :
    (modularTranscriptMap (ϑ := ϑ) β b hRate γ).decodeFull tr =
      TensorPrefix.Computable.decodeRingSwitchTranscript (biniusProfile κ L K β) tr.fst ++ₜ
        tr.snd :=
  TranscriptMap.decodeFull_append
    (TensorPrefix.Computable.ringSwitchTranscriptMap (biniusProfile κ L K β))
    (TranscriptMap.refl (openingPSpec (ϑ := ϑ) (⇑b) hRate γ)) tr

variable [Fact (b 0 = 1)]

/-- The executable verifier has the same result as the modular specification on every
transcript, after decoding the ring-switching prefix and retaining the opening suffix. -/
theorem modularReduction_verify_eq (coordinates : L → (Fin κ → Fin 2) → K)
    (hc : coordinates = fun x u => β.repr x (finFunctionFinEquiv u))
    (h : ℓ = ℓ' + κ) (hRate : ℓ' + R < r) (γ : ℕ)
    (stmt : (Fin ℓ → L) × L)
    (ost : ∀ j, inputOracleFamily (ϑ := ϑ) (⇑b) hRate j)
    (tr : (modularPSpec (κ := κ) (ϑ := ϑ) (⇑b) hRate γ).FullTranscript) :
    (((modularReduction (ϑ := ϑ) (⇑β) (⇑b) coordinates h hRate γ ⟨β, rfl, hc⟩).verifier
        (Oₛₒ := fun i : Empty => nomatch i)).toVerifier
        (Oₛₒ := fun i : Empty => nomatch i)).verify (stmt, ost) tr =
      ((Binius.FRIBinius.RingSwitch.fullVerifier κ K β b hRate h γ (ϑ := ϑ)).toVerifier
        (Oₛₒ := fun i : Empty => nomatch i)).verify (stmt, ost)
          (TensorPrefix.Computable.decodeRingSwitchTranscript (biniusProfile κ L K β) tr.fst ++ₜ
            tr.snd) := by
  let P := biniusProfile κ L K β
  let a := Binius.FRIBinius.RingSwitch.inputInterface b (ϑ := ϑ) hRate
  have hb : (⇑β ∘ finFunctionFinEquiv) = ⇑P.basis :=
    (biniusProfile_basis_eq κ L K β).symm
  have hCoordinates : coordinates = fun x u => P.basis.repr x u := by
    simpa only [P, biniusProfile_basis_repr_eq] using hc
  have hPrefix := TensorPrefix.Computable.ringSwitchReduction_verify_eq P h a
    (⇑β ∘ finFunctionFinEquiv) coordinates hb hCoordinates stmt ost tr.fst
  unfold modularReduction appendOpeningReduction OracleReduction.append
    Binius.FRIBinius.RingSwitch.fullVerifier appendOpeningVerifier
  conv_lhs => erw [OracleVerifier.append_toVerifier (Oₛ₃ := fun i : Empty => nomatch i)]
  conv_rhs => erw [OracleVerifier.append_toVerifier (Oₛ₃ := fun i : Empty => nomatch i)]
  simp only [Verifier.append, FullTranscript.append_fst, FullTranscript.append_snd]
  erw [hPrefix]
  rfl

end Binius.FRIBinius.Executable
