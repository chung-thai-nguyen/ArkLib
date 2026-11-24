/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Sumcheck.Structured.SingleRound
public import ArkLib.ProofSystem.Sumcheck.Structured.FactorTables

/-!
# Factorized residual products in Binary Basefold

The product of the two multilinear extensions is the degree-two residual polynomial. The lemmas
here identify the initial product, each sum-check message, and the restriction after a challenge.
They do not change the prover's codeword folding or opening execution.
-/

@[expose] public section

namespace Binius.BinaryBasefold.FactorizedRound

open MvPolynomial Sumcheck Sumcheck.Structured
open Sumcheck.Structured.FactorTables (State evaluate evaluate_eq_eval_MLE tableFunction)
open scoped Polynomial

variable {L : Type} [Field L] [DecidableEq L]

private theorem sumcheckPolynomial_eq_cubeSum {ℓ : ℕ} [NeZero ℓ] (i : Fin ℓ)
    (H : MultiquadraticPoly L (ℓ - i)) :
    (getSumcheckRoundPolyExecutable ℓ (boolDomain L ℓ) i H).val =
      ∑ y : Fin (ℓ - (i.val + 1)) → Fin 2,
        H.val.evalExcept ⟨0, by have := i.isLt; omega⟩
          ((y : Fin (ℓ - (i.val + 1)) → L) ∘ Fin.cast (by have := i.isLt; omega)) := by
  rw [getSumcheckRoundPolyExecutable_eq]
  change (∑ x ∈ (boolDomain L (ℓ - (i.val + 1))).cube,
    H.val.evalExcept ⟨0, by have := i.isLt; omega⟩
      (x ∘ Fin.cast (by have := i.isLt; omega))) = _
  rw [sum_cube_boolDomain]

private theorem eval_projectToNext {ℓ : ℕ} {d : ℕ} (i : Fin ℓ)
    (H : L⦃≤ d⦄[X Fin (ℓ - i)]) (c : L) (x : Fin (ℓ - i.succ) → L) :
    (projectToNextSumcheckPolyExecutable ℓ i H c).val.eval x =
      H.val.eval (Fin.cons c x ∘ Fin.cast (by have := i.isLt; simp; omega)) := by
  rw [projectToNextSumcheckPolyExecutable_eq]
  change eval x (rename (finCongr _) (fixFirstVariablesOfMQP (ℓ - i)
    ⟨1, by have := i.isLt; omega⟩ H.val (fun _ => c))) = _
  rw [eval_rename, eval_fixFirstVariablesOfMQP_one (by have := i.isLt; omega)]
  congr 1

omit [DecidableEq L] in
private theorem evalExcept_mul_first {n : ℕ} (x : Fin n → L)
    (p q : MvPolynomial (Fin (n + 1)) L) :
    (p * q).evalExcept 0 x = p.evalExcept 0 x * q.evalExcept 0 x := by
  simp only [evalExcept_eq_eval₂_insertNth, eval₂_mul]

private theorem projectToNext_mul {ℓ : ℕ} (i : Fin ℓ) (c : L)
    (H : MultiquadraticPoly L (ℓ - i)) (a b : MultilinearPoly L (ℓ - i))
    (hProduct : H.val = a.val * b.val) :
    (projectToNextSumcheckPolyExecutable ℓ i H c).val =
      (projectToNextSumcheckPolyExecutable ℓ i a c).val *
        (projectToNextSumcheckPolyExecutable ℓ i b c).val := by
  simp only [projectToNextSumcheckPolyExecutable_eq, projectToNextSumcheckPoly,
    fixPrefix, hProduct]
  simp only [fixFirstVariablesOfMQP_eq_bind₁, map_mul]

private theorem projectToNext_factor {ℓ : ℕ} (i : Fin ℓ) (c : L)
    (a : MultilinearPoly L (ℓ - i)) (next : (Fin (ℓ - i.succ) → Fin 2) → L)
    (hNext : ∀ y : Fin (ℓ - i.succ) → Fin 2, a.val.eval
      (Fin.cons c (y : Fin (ℓ - i.succ) → L) ∘ Fin.cast (by have := i.isLt; simp; omega)) =
      next y) :
    (projectToNextSumcheckPolyExecutable ℓ i a c).val = MLE next := by
  apply eq_MLE_of_degreeOf_le_one_of_eval_zeroOne_eq
  · exact (mem_restrictDegree_iff_degreeOf_le _ _).mp
      (projectToNextSumcheckPolyExecutable ℓ i a c).property
  · intro y
    rw [eval_projectToNext]
    exact hNext y

omit [DecidableEq L] in
private theorem evalExcept_rename_first_succ {a b : ℕ} (h : a = b + 1)
    (p : MvPolynomial (Fin a) L) (x : Fin b → L) :
    (rename (finCongr h) p).evalExcept 0 x =
      p.evalExcept ⟨0, by omega⟩ (x ∘ Fin.cast (by omega)) := by
  subst a
  simp

omit [DecidableEq L] in
/-- The degree-two polynomial represented by the two factor tables. -/
noncomputable def residualPolynomial {n : ℕ} (s : State L n) : MvPolynomial (Fin n) L :=
  MLE (tableFunction s.left) * MLE (tableFunction s.right)

omit [DecidableEq L] in
/-- Materializing the Boolean values of both factors preserves their product polynomial. -/
theorem residualPolynomial_ofFunctions {n : ℕ} (a b : (Fin n → Fin 2) → L) :
    residualPolynomial (FactorTables.ofFunctions a b) = MLE a * MLE b := by
  simp only [residualPolynomial, FactorTables.tableFunction_left_ofFunctions,
    FactorTables.tableFunction_right_ofFunctions]

/-- Boolean evaluation tables for the multiplier and witness represent the reference prover's
initial product without any runtime multiplication of multivariate polynomials. -/
theorem initialResidualPolynomial_eq {ℓ : ℕ} (t m : MultilinearPoly L ℓ)
    (a b : (Fin ℓ → Fin 2) → L)
    (ha : ∀ y : Fin ℓ → Fin 2, a y = m.val.eval (y : Fin ℓ → L))
    (hb : ∀ y : Fin ℓ → Fin 2, b y = t.val.eval (y : Fin ℓ → L)) :
    (computeInitialSumcheckPolyExecutable ℓ t m).val =
      residualPolynomial (FactorTables.ofFunctions a b) := by
  rw [computeInitialSumcheckPolyExecutable_eq, coe_computeInitialSumcheckPoly,
    residualPolynomial_ofFunctions]
  congr 1
  · exact eq_MLE_of_degreeOf_le_one_of_eval_zeroOne_eq a m.val
      ((mem_restrictDegree_iff_degreeOf_le _ _).mp m.property) (fun y => (ha y).symm)
  · exact eq_MLE_of_degreeOf_le_one_of_eval_zeroOne_eq b t.val
      ((mem_restrictDegree_iff_degreeOf_le _ _).mp t.property) (fun y => (hb y).symm)

omit [DecidableEq L] in
private theorem residualPolynomial_cast {a b : ℕ} (h : a = b) (s : State L a) :
    residualPolynomial (cast (congrArg (State L) h) s) =
      rename (finCongr h) (residualPolynomial s) := by
  subst b
  simp

omit [DecidableEq L] in
private theorem evaluate_cast {a b : ℕ} (h : a = b) (s : State L a) (x : Fin b → L) :
    evaluate (cast (congrArg (State L) h) s) x = evaluate s (x ∘ Fin.cast h) := by
  subst b
  simp

private theorem residualSize_succ {ℓ : ℕ} (i : Fin ℓ) : ℓ - i = (ℓ - i.succ) + 1 := by
  have := i.isLt
  simp only [Fin.val_succ]
  omega

omit [DecidableEq L] in
/-- Fix the first remaining coordinate of both factor tables to the same challenge. -/
@[no_expose]
def restrict {ℓ : ℕ} (i : Fin ℓ) (s : State L (ℓ - i)) (c : L) : State L (ℓ - i.succ) :=
  FactorTables.restrict (cast (congrArg (State L) (residualSize_succ i)) s) c

/-- Emit the factorized quadratic using the existing Binary Basefold message type. -/
@[no_expose]
def roundMessage {ℓ : ℕ} (i : Fin ℓ) (s : State L (ℓ - i)) : L⦃≤ 2⦄[X] :=
  Impl.Representation.toMessage L 2
    (FactorTables.roundMessage (cast (congrArg (State L) (residualSize_succ i)) s))

/-- For Boolean sum-check, the factorized tables emit the original round polynomial. -/
theorem roundMessage_eq {ℓ : ℕ} [NeZero ℓ] (i : Fin ℓ) (s : State L (ℓ - i))
    (H : MultiquadraticPoly L (ℓ - i)) (hH : H.val = residualPolynomial s) :
    roundMessage i s = getSumcheckRoundPolyExecutable ℓ (boolDomain L ℓ) i H := by
  let hSize := residualSize_succ i
  let s' : State L ((ℓ - i.succ) + 1) := cast (congrArg (State L) hSize) s
  have hRename : rename (finCongr hSize) H.val = residualPolynomial s' := by
    rw [hH, residualPolynomial_cast]
  apply Subtype.ext
  rw [sumcheckPolynomial_eq_cubeSum, roundMessage, Impl.Representation.toMessage_val,
    FactorTables.roundMessage_toPoly_evalExcept]
  refine Finset.sum_congr rfl fun y _ => ?_
  let x : Fin (ℓ - i.succ) → L := y
  calc
    _ = (residualPolynomial s').evalExcept (0 : Fin ((ℓ - i.succ) + 1)) x :=
      (evalExcept_mul_first (n := ℓ - i.succ) x _ _).symm
    _ = _ := by
      rw [← hRename]
      exact evalExcept_rename_first_succ hSize H.val x

omit [DecidableEq L] in
private theorem evaluate_restrict_round {ℓ : ℕ} (i : Fin ℓ) (s : State L (ℓ - i)) (c : L)
    (x : Fin (ℓ - i.succ) → L) : evaluate (restrict i s c) x =
      evaluate s (Fin.cons c x ∘ Fin.cast (residualSize_succ i)) := by
  rw [restrict, FactorTables.evaluate_restrict, evaluate_cast]

/-- The product of the restricted factors is the original prover's next residual polynomial. -/
theorem restrict_residualPolynomial_eq {ℓ : ℕ} (i : Fin ℓ) (s : State L (ℓ - i))
    (H : MultiquadraticPoly L (ℓ - i)) (hH : H.val = residualPolynomial s) (c : L) :
    (projectToNextSumcheckPolyExecutable ℓ i H c).val = residualPolynomial (restrict i s c) := by
  let a : MultilinearPoly L (ℓ - i) :=
    ⟨MLE (tableFunction s.left), MLE_mem_restrictDegree _⟩
  let b : MultilinearPoly L (ℓ - i) :=
    ⟨MLE (tableFunction s.right), MLE_mem_restrictDegree _⟩
  rw [projectToNext_mul i c H a b hH]
  have hPoint (y : Fin (ℓ - i.succ) → Fin 2) :=
    evaluate_restrict_round i s c (y : Fin (ℓ - i.succ) → L)
  simp only [evaluate_eq_eval_MLE, MLE_eval_zeroOne] at hPoint
  rw [projectToNext_factor i c a (tableFunction (restrict i s c).left)
    (fun y => (congrArg Prod.fst (hPoint y)).symm)]
  rw [projectToNext_factor i c b (tableFunction (restrict i s c).right)
    (fun y => (congrArg Prod.snd (hPoint y)).symm)]
  rfl

end Binius.BinaryBasefold.FactorizedRound
