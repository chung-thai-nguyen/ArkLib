/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Data.MvPolynomial.EvalExcept
public import ArkLib.ProofSystem.Sumcheck.Impl.Representation
public import ArkLib.ToCompPoly.Multilinear.Basic
public import CompPoly.Univariate.ToPoly.Degree
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-!
# Factor tables for quadratic sum-check

Two multilinear factors are stored as Boolean evaluation vectors. Each round accumulates their
quadratic product coefficients over adjacent pairs, then interpolates each factor separately at the
challenge. Coordinate zero is the low bit of the vector index. The polynomial constructions
used to state agreement are not executed.
-/

@[expose] public section

namespace Sumcheck.Structured.FactorTables

open CompPoly MvPolynomial

variable {R : Type} {n : ℕ}

/-- Materialized values of the two multilinear factors at Boolean points. -/
structure State (R : Type) (n : ℕ) where
  left : CMlPolynomialEval R n
  right : CMlPolynomialEval R n

/-- Materialize Boolean-indexed factors in low-bit-first order. -/
def ofFunctions (a b : (Fin n → Fin 2) → R) : State R n :=
  ⟨Vector.ofFn (fun j => a (finFunctionFinEquiv.symm j)),
    Vector.ofFn (fun j => b (finFunctionFinEquiv.symm j))⟩

/-- Read an evaluation vector at a Boolean point. -/
def tableFunction (t : CMlPolynomialEval R n) (x : Fin n → Fin 2) : R :=
  t.get (finFunctionFinEquiv x)

/-- Reading the left materialized vector gives the original Boolean function. -/
@[simp]
theorem tableFunction_left_ofFunctions (a b : (Fin n → Fin 2) → R) :
    tableFunction (ofFunctions a b).left = a := by
  funext x
  simp only [tableFunction, ofFunctions, Vector.get_ofFn, Equiv.symm_apply_apply]

/-- Reading the right materialized vector gives the original Boolean function. -/
@[simp]
theorem tableFunction_right_ofFunctions (a b : (Fin n → Fin 2) → R) :
    tableFunction (ofFunctions a b).right = b := by
  funext x
  simp only [tableFunction, ofFunctions, Vector.get_ofFn, Equiv.symm_apply_apply]

variable [CommRing R]

/-- Eliminate the first coordinate of each factor by interpolation at the challenge. -/
def restrict (s : State R (n + 1)) (r : R) : State R n :=
  ⟨CMlPolynomialEval.evalMleLayer s.left r, CMlPolynomialEval.evalMleLayer s.right r⟩

/-- Evaluate the two multilinear extensions at the given point. -/
def evaluate (s : State R n) (x : Fin n → R) : R × R :=
  (CMlPolynomialEval.evalMle s.left (Vector.ofFn x),
    CMlPolynomialEval.evalMle s.right (Vector.ofFn x))

/-- Evaluating after restriction fixes coordinate zero to the challenge. -/
theorem evaluate_restrict (s : State R (n + 1)) (r : R) (x : Fin n → R) :
    evaluate (restrict s r) x = evaluate s (Fin.cons r x) := by
  have hh : (Vector.ofFn (Fin.cons r x)).head = r := by
    simp only [Vector.head, Vector.getElem_ofFn]
    exact @Fin.cons_zero n (fun _ => R) r x
  have ht : (Vector.ofFn (Fin.cons r x)).tail = Vector.ofFn x := by
    ext j hj
    simp only [Vector.tail_eq_cast_extract, Vector.getElem_cast, Vector.getElem_extract,
      Vector.getElem_ofFn, Nat.add_comm 1 j]
    exact @Fin.cons_succ n (fun _ => R) r x ⟨j, hj⟩
  simp only [evaluate, restrict, CMlPolynomialEval.evalMle_succ, hh, ht]

/-- Executable vector evaluation agrees with the extension of the vector's Boolean values. -/
private theorem evalMle_toFunction (t : CMlPolynomialEval R n) (x : Fin n → R) :
    CMlPolynomialEval.evalMle t (Vector.ofFn x) = (MLE (tableFunction t)).eval x := by
  rw [CMlPolynomialEval.eval_mle_eq_eval, ← CMlPolynomialEval.eval_eq_MvPolynomial_MLE]
  congr 1
  ext j hj
  simp only [Vector.getElem_ofFn, tableFunction, Equiv.apply_symm_apply, Vector.get_eq_getElem]

/-- Both runtime factors evaluate as their respective mathematical multilinear extensions. -/
theorem evaluate_eq_eval_MLE (s : State R n) (x : Fin n → R) :
    evaluate s x = ((MLE (tableFunction s.left)).eval x, (MLE (tableFunction s.right)).eval x) := by
  simp only [evaluate, evalMle_toFunction]

/-- Materializing Boolean functions and evaluating recovers their extensions. -/
theorem evaluate_ofFunctions (a b : (Fin n → Fin 2) → R) (x : Fin n → R) :
    evaluate (ofFunctions a b) x = ((MLE a).eval x, (MLE b).eval x) := by
  simp only [evaluate, ofFunctions, CMlPolynomialEval.eval_mle_eq_eval,
    CMlPolynomialEval.eval_eq_MvPolynomial_MLE]

/-- The first-coordinate zero entry for a suffix index. -/
private def evenEntry (t : CMlPolynomialEval R (n + 1)) (j : Fin (2 ^ n)) : R :=
  t.get ⟨2 * j.val, by omega⟩

/-- The first-coordinate one entry for a suffix index. -/
private def oddEntry (t : CMlPolynomialEval R (n + 1)) (j : Fin (2 ^ n)) : R :=
  t.get ⟨2 * j.val + 1, by omega⟩

omit [CommRing R] in
private theorem consIndex_val (b : Fin 2) (x : Fin n → Fin 2) :
    (finFunctionFinEquiv (Fin.cons b x) : ℕ) = 2 * (finFunctionFinEquiv x : ℕ) + b := by
  simp only [finFunctionFinEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.val_zero,
    pow_zero, mul_one, Fin.cons_succ, Fin.val_succ]
  simp_rw [pow_succ, ← mul_assoc]
  rw [← Finset.sum_mul]
  ring

omit [CommRing R] in
/-- An even entry reads the Boolean face with its first coordinate zero. -/
private theorem evenEntry_eq_tableFunction (t : CMlPolynomialEval R (n + 1)) (x : Fin n → Fin 2) :
    evenEntry t (finFunctionFinEquiv x) = tableFunction t (Fin.cons 0 x) := by
  unfold evenEntry tableFunction
  congr 1
  apply Fin.ext
  simpa only [Fin.val_zero, Nat.add_zero] using (consIndex_val 0 x).symm

omit [CommRing R] in
/-- An odd entry reads the Boolean face with its first coordinate one. -/
private theorem oddEntry_eq_tableFunction (t : CMlPolynomialEval R (n + 1)) (x : Fin n → Fin 2) :
    oddEntry t (finFunctionFinEquiv x) = tableFunction t (Fin.cons 1 x) := by
  unfold oddEntry tableFunction
  congr 1
  apply Fin.ext
  exact (consIndex_val 1 x).symm

/-- Mathematical affine interpolation from the values at zero and one. -/
private noncomputable def affine (a b : R) : Polynomial R :=
  Polynomial.C a + Polynomial.C (b - a) * Polynomial.X

private theorem affine_of_eval (q : Polynomial R) (hq : q.degree ≤ 1) :
    affine (q.eval 0) (q.eval 1) = q := by
  have h0 : q.eval 0 = q.coeff 0 := q.coeff_zero_eq_eval_zero.symm
  have h1 : q.eval 1 = q.coeff 1 + q.coeff 0 := by
    conv_lhs => rw [Polynomial.eq_X_add_C_of_degree_le_one hq]
    simp
  rw [affine, h0, h1, add_sub_cancel_right]
  exact (add_comm _ _).trans (Polynomial.eq_X_add_C_of_degree_le_one hq).symm

private theorem coe_cons (b : Fin 2) (x : Fin n → Fin 2) :
    ((Fin.cons b x : Fin (n + 1) → Fin 2) : Fin (n + 1) → R) =
      Fin.cons (b : R) (x : Fin n → R) := by
  funext i
  induction i using Fin.cases with
  | zero => rfl
  | succ j => simp only [Fin.cons_succ]

private theorem affine_entries_toEvalExcept (t : CMlPolynomialEval R (n + 1))
    (x : Fin n → Fin 2) :
    affine (evenEntry t (finFunctionFinEquiv x)) (oddEntry t (finFunctionFinEquiv x)) =
      (MLE (tableFunction t)).evalExcept 0 (x : Fin n → R) := by
  have heval (b : Fin 2) :
      ((MLE (tableFunction t)).evalExcept 0 (x : Fin n → R)).eval (b : R) =
        tableFunction t (Fin.cons b x) := by
    rw [eval_evalExcept, Fin.insertNth_zero', ← coe_cons, MLE_eval_zeroOne]
  rw [evenEntry_eq_tableFunction, oddEntry_eq_tableFunction, ← heval 0, ← heval 1]
  simp only [Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one]
  apply affine_of_eval
  exact Polynomial.mem_degreeLE.mp (evalExcept_mem_degreeLE 0 _ (MLE_mem_restrictDegree _))

@[inline, no_expose] private def coefficientsAt (s : State R (n + 1))
    (j : Fin (2 ^ n)) : R × R × R :=
  let a := evenEntry s.left j
  let b := evenEntry s.right j
  let da := oddEntry s.left j - a
  let db := oddEntry s.right j - b
  (a * b, a * db + da * b, da * db)

@[no_expose] private def coefficients (s : State R (n + 1)) : R × R × R :=
  Fin.foldl (2 ^ n) (fun acc j => acc + coefficientsAt s j) 0

private theorem foldl_add_eq_sum {A : Type} [AddCommMonoid A] {m : ℕ}
    (f : Fin m → A) (acc : A) :
    Fin.foldl m (fun a j => a + f j) acc = acc + ∑ j, f j := by
  induction m generalizing acc with
  | zero => simp
  | succ m ih => rw [Fin.foldl_succ, ih, Fin.sum_univ_succ, add_assoc]

private theorem coefficients_eq_sum (s : State R (n + 1)) :
    coefficients s = ∑ j, coefficientsAt s j := by
  rw [coefficients, foldl_add_eq_sum, zero_add]

section Message

variable [BEq R] [LawfulBEq R]

@[no_expose] private def pack (c : R × R × R) : CPolynomial R :=
  CPolynomial.ofFn ![c.1, c.2.1, c.2.2]

/-- Sum coefficients of the quadratic face products and pack the single resulting message. -/
@[no_expose]
def roundMessage (s : State R (n + 1)) : Impl.Representation.Message R 2 :=
  ⟨pack (coefficients s), by
    rw [CPolynomial.degree_le_iff_coeff_zero]
    intro k hk
    have h : ¬k < 3 := by
      have : 2 < k := WithBot.coe_lt_coe.mp hk
      omega
    simp [pack, CPolynomial.coeff_ofFn, h]⟩

private noncomputable def polynomialOfCoefficients : (R × R × R) →+ Polynomial R where
  toFun c := Polynomial.C c.1 + Polynomial.C c.2.1 * Polynomial.X +
    Polynomial.C c.2.2 * Polynomial.X ^ 2
  map_zero' := by simp
  map_add' x y := by simp [map_add, add_mul]; abel

private theorem pack_toPoly (c : R × R × R) :
    (pack c).toPoly = polynomialOfCoefficients c := by
  ext (_ | _ | _ | j)
  all_goals
    simp [pack, polynomialOfCoefficients, ← CPolynomial.coeff_toPoly, CPolynomial.coeff_ofFn,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]

/-- The packed message is the sum of the two affine factors' products on all suffix faces. -/
private theorem roundMessage_toPoly (s : State R (n + 1)) :
    (roundMessage s).val.toPoly = ∑ j : Fin (2 ^ n),
      affine (evenEntry s.left j) (oddEntry s.left j) *
        affine (evenEntry s.right j) (oddEntry s.right j) := by
  change (pack (coefficients s)).toPoly = _
  rw [pack_toPoly, coefficients_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [polynomialOfCoefficients, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coefficientsAt,
    affine, map_add, map_mul]
  ring

/-- The packed message sums the mathematical coordinate-line restrictions of both factors
over the Boolean suffix. -/
theorem roundMessage_toPoly_evalExcept (s : State R (n + 1)) :
    (roundMessage s).val.toPoly = ∑ y : Fin n → Fin 2,
      (MLE (tableFunction s.left)).evalExcept 0 (y : Fin n → R) *
        (MLE (tableFunction s.right)).evalExcept 0 (y : Fin n → R) := by
  rw [roundMessage_toPoly]
  symm
  apply Fintype.sum_equiv finFunctionFinEquiv
  intro y
  rw [affine_entries_toEvalExcept, affine_entries_toEvalExcept]

end Message

end Sumcheck.Structured.FactorTables
