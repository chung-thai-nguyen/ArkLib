/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
import ArkLib.ProofSystem.Binius.BinaryBasefold.ProductClaim

/-! # Mathematical interfaces of the Binary Basefold opening and fold prover -/

open AdditiveNTT OracleSpec OracleComp Binius.BinaryBasefold

-- The mathematical multiplier does not require a decision procedure for equality in the field.
example {L : Type} [Field L] {ℓ : ℕ} (ctx : SumcheckBaseContext L ℓ) :
    (evalMultiplier.polynomial ctx).val = (eqMultiplier ctx.t_eval_point).val := rfl

variable {r ℓ R ϑ : ℕ} [NeZero r] [NeZero ℓ] [NeZero R] [NeZero ϑ]
variable {L : Type} [Field L] [Fintype L] [DecidableEq L]
variable (K : Type) [Field K] [Fintype K] [Algebra K L]
variable (β : Fin r → L) [Fact (LinearIndependent K β)] (hrate : ℓ + R < r)
variable {Context : Type}

-- On the state produced by a fold challenge, the fold forwards its input oracle family.
example (i : Fin ℓ) (s : FoldProverState K β (ϑ := ϑ) (h_ℓ_add_R_rate := hrate)
    (Context := Context) i 2) :
    (getFoldProverFinalOutput K β i s).1.2 = s.2.1 := rfl

-- Adapter completeness needs neither β₀ = 1 nor decidable equality in K.
example [Fact (Fintype.card K = 2)] [Fact (ϑ ∣ ℓ)]
    (A : Multiplier Context L ℓ) {S W : Type} (claim : S → Context × L)
    (poly : W ≃ MultilinearPoly L ℓ) {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl []ₒ (StateT σ ProbComp)) :
    (ProductClaim.frontReduction K β A claim poly (ϑ := ϑ) (h_rate := hrate)).perfectCompleteness
      init impl (ProductClaim.strictInputRelation K β A claim poly)
      (strictRoundRelation K β (𝓑 := boolEmbedding L) (multpoly := A.polynomial) 0) :=
  ProductClaim.frontReduction_perfectCompleteness K β A claim poly _ init impl Set.Subset.rfl

-- A zero-step fiber reads its sparse coefficient vector without changing indices.
example (i : Fin r) (j : Fin (ℓ + R - i.val)) :
    fiberCoeff K (ℓ := ℓ) (𝓡 := R) i 0 (destIdx := i) rfl j 0 =
      fun c : Fin (ℓ + R - i.val) →₀ K => c j := by
  funext c
  simp [fiberCoeff]

-- The query prover exposes its state family at both slots, with the same named parameters.
example [DecidableEq K] [hF₂ : Fact (Fintype.card K = 2)] [h₀ : Fact (β 0 = 1)]
    [hdiv : Fact (ϑ ∣ ℓ)] (γ : ℕ) (i : Fin 2) :
    (QueryPhase.queryOracleProver K β (γ_repetitions := γ) (ϑ := ϑ)
      (h_ℓ_add_R_rate := hrate) (hF₂ := hF₂) (h_β₀_eq_1 := h₀) (hdiv := hdiv)).PrvState i =
      QueryPhase.QueryPhaseProverState K β (ϑ := ϑ) (h_ℓ_add_R_rate := hrate) γ i := rfl
