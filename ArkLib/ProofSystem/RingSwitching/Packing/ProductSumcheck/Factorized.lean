/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.ProofSystem.RingSwitching.Packing.ProductSumcheck.Computable
public import ArkLib.ProofSystem.Sumcheck.Structured.FactorTables

/-! # Product sumcheck with retained factor tables

The prover materializes the two Boolean tables once, then restricts them after each challenge.
The verifier, message types, and public outputs are unchanged.

The cache invariant identifies evaluations of the two retained tables with evaluations of the
original multilinear factors restricted to the challenge prefix.
-/

@[expose] public section

namespace RingSwitching.Packing.ProductSumcheck.Factorized

section FactorTables

open CompPoly MvPolynomial
open Sumcheck.Impl Sumcheck.Structured

variable {C Context : Type} {m : ℕ} [CommRing C]

/-- The two factor tables after fixing the first `i` coordinates. -/
private abbrev State (C : Type) {m : ℕ} (i : Fin (m + 1)) := FactorTables.State C (m - i.val)

/-- Materialize both factors on the original Boolean cube. -/
private def initial (a p : (Fin m → Fin 2) → C) : State C (0 : Fin (m + 1)) :=
  FactorTables.ofFunctions a p

private theorem remaining_succ (i : Fin m) : m - i.val = m - (i.val + 1) + 1 := by
  have := i.isLt
  omega

@[no_expose] private def beforeRound (i : Fin m) (state : State C i.castSucc) :
    FactorTables.State C (m - (i.val + 1) + 1) :=
  cast (congrArg (FactorTables.State C) (remaining_succ i)) state

/-- Fix the next coordinate of each cached factor to the challenge. -/
@[no_expose]
private def restrict (i : Fin m) (state : State C i.castSucc) (challenge : C) : State C i.succ :=
  FactorTables.restrict (beforeRound i state) challenge

/-- Build the quadratic message from the current cached factors. -/
@[no_expose]
private def roundMessage [BEq C] [LawfulBEq C] (i : Fin m) (state : State C i.castSucc) :
    Representation.Message C 2 :=
  FactorTables.roundMessage (beforeRound i state)

private def emptySuffix (m : ℕ) : Fin (m - m) → C := Fin.elim0 ∘ Fin.cast (Nat.sub_self m)

/-- The terminal message is the constant value of the packed factor. -/
@[no_expose]
private def terminalValue (state : State C (Fin.last m)) : C :=
  (FactorTables.evaluate state (emptySuffix m)).2

@[no_expose] private def fullPoint (i : Fin (m + 1)) (challenges : Fin i → C)
    (suffix : Fin (m - i.val) → C) : Fin m → C :=
  Fin.append challenges suffix ∘ Fin.cast (by have := i.isLt; omega)

/-- The two cached tables evaluate as the original factors at every extension of the prefix. -/
@[no_expose]
private def Represents {i : Fin (m + 1)} (state : State C i) (a p : (Fin m → Fin 2) → C)
    (challenges : Fin i → C) : Prop :=
  ∀ suffix, FactorTables.evaluate state suffix =
    ((MLE a).eval (fullPoint i challenges suffix), (MLE p).eval (fullPoint i challenges suffix))

/-- At the empty prefix, evaluating the cached factors is just multilinear interpolation. -/
private theorem initial_represents (a p : (Fin m → Fin 2) → C) :
    Represents (initial a p) a p Fin.elim0 := by
  intro suffix
  change FactorTables.evaluate (FactorTables.ofFunctions a p) (show Fin m → C from suffix) = _
  rw [FactorTables.evaluate_ofFunctions]
  have hPoint : fullPoint (0 : Fin (m + 1)) Fin.elim0 suffix = (suffix : Fin m → C) := by
    change Fin.append (Fin.elim0 : Fin 0 → C) (suffix : Fin m → C) ∘
      Fin.cast (Nat.zero_add m).symm = _
    rw [Fin.elim0_append]
    rfl
  rw [hPoint]

private theorem evaluate_cast {n n' : ℕ} (h : n = n') (state : FactorTables.State C n)
    (x : Fin n' → C) :
    FactorTables.evaluate (cast (congrArg (FactorTables.State C) h) state) x =
      FactorTables.evaluate state (x ∘ Fin.cast h) := by
  subst n'
  rfl

omit [CommRing C] in
private theorem fullPoint_snoc (i : Fin m) (challenges : Fin i → C) (c : C)
    (suffix : Fin (m - (i.val + 1)) → C) :
    fullPoint i.succ (Fin.snoc challenges c) suffix =
      fullPoint i.castSucc challenges (Fin.cons c suffix ∘ Fin.cast (remaining_succ i)) := by
  simp only [fullPoint, Fin.append_left_snoc, Fin.append_cast_right, Function.comp_assoc]
  rfl

private theorem evaluate_beforeRound (i : Fin m) (state : State C i.castSucc)
    {a p : (Fin m → Fin 2) → C} {challenges : Fin i → C}
    (hRep : Represents state a p challenges) (c : C) (suffix : Fin (m - (i.val + 1)) → C) :
    FactorTables.evaluate (beforeRound i state) (Fin.cons c suffix) =
      ((MLE a).eval (fullPoint i.succ (Fin.snoc challenges c) suffix),
       (MLE p).eval (fullPoint i.succ (Fin.snoc challenges c) suffix)) := by
  rw [beforeRound, evaluate_cast (remaining_succ i), hRep, fullPoint_snoc]

/-- Interpolating at the next challenge preserves the invariant with the extended prefix. -/
private theorem restrict_represents (i : Fin m) (state : State C i.castSucc) (challenge : C)
    {a p : (Fin m → Fin 2) → C} {challenges : Fin i → C}
    (hRep : Represents state a p challenges) :
    Represents (restrict i state challenge) a p (Fin.snoc challenges challenge) := by
  intro suffix
  rw [restrict, FactorTables.evaluate_restrict, evaluate_beforeRound i state hRep]

private theorem affine_eq_of_eval {q q' : Polynomial C} (hq : q.degree ≤ 1) (hq' : q'.degree ≤ 1)
    (hEval : ∀ t, q.eval t = q'.eval t) : q = q' := by
  have h0 : q.coeff 0 = q'.coeff 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero]
    exact hEval 0
  have eval_one (g : Polynomial C) (hg : g.degree ≤ 1) :
      g.eval 1 = g.coeff 1 + g.coeff 0 := by
    conv_lhs => rw [Polynomial.eq_X_add_C_of_degree_le_one hg]
    simp
  have h1 := hEval 1
  rw [eval_one q hq, eval_one q' hq', h0] at h1
  calc
    q = Polynomial.C (q.coeff 1) * Polynomial.X + Polynomial.C (q.coeff 0) :=
      Polynomial.eq_X_add_C_of_degree_le_one hq
    _ = Polynomial.C (q'.coeff 1) * Polynomial.X + Polynomial.C (q'.coeff 0) := by
      rw [add_right_cancel h1, h0]
    _ = q' := (Polynomial.eq_X_add_C_of_degree_le_one hq').symm

private theorem evalExcept_eq_of_eval {n : ℕ} (i : Fin (n + 1))
    (challenges : Fin i → C) (suffix : Fin (n + 1 - (i.val + 1)) → Fin 2)
    {cached : (Fin (n + 1 - (i.val + 1) + 1) → Fin 2) → C}
    {original : (Fin (n + 1) → Fin 2) → C}
    (hEval : ∀ c, (MLE cached).eval (Fin.cons c (suffix : Fin (n + 1 - (i.val + 1)) → C)) =
      (MLE original).eval
        (fullPoint i.succ (Fin.snoc challenges c) (suffix : Fin (n + 1 - (i.val + 1)) → C))) :
    (MLE cached).evalExcept (0 : Fin (n + 1 - (i.val + 1) + 1))
        (suffix : Fin (n + 1 - (i.val + 1)) → C) =
      (MLE original).evalExcept i (hypercubeSuffix i challenges suffix) := by
  apply affine_eq_of_eval
  · exact Polynomial.mem_degreeLE.mp (evalExcept_mem_degreeLE _ _ (MLE_mem_restrictDegree _))
  · exact Polynomial.mem_degreeLE.mp (evalExcept_mem_degreeLE _ _ (MLE_mem_restrictDegree _))
  · intro c
    rw [eval_evalExcept, Fin.insertNth_zero', hypercubeSuffix, eval_evalExcept_append_uniform]
    exact hEval c

/-- The cached prover sends exactly the same coefficient polynomial as the original table prover. -/
private theorem roundMessage_eq [BEq C] [LawfulBEq C] (i : Fin m) (state : State C i.castSucc)
    {a p : (Fin m → Fin 2) → C} {challenges : Fin i → C}
    (hRep : Represents state a p challenges) :
    roundMessage i state = Computable.roundMessage i a p challenges := by
  apply Subtype.ext
  apply CPolynomial.toPoly_inj.mp
  let A : C⦃≤ 1⦄[X Fin m] := ⟨MLE a, MLE_mem_restrictDegree a⟩
  let Q : C⦃≤ 1⦄[X Fin m] := ⟨MLE p, MLE_mem_restrictDegree p⟩
  have hOriginal := Computable.roundMessage_toMessage (P := C) i a p challenges A Q
    (fun b => (MLE_eval_zeroOne b a).symm) (fun b => by
      change p b = aeval (b : Fin m → C) (MLE p)
      rw [aeval_eq_eval, MLE_eval_zeroOne])
  rw [← Representation.toMessage_val C 2 (Computable.roundMessage i a p challenges),
    hOriginal, roundMessage,
    FactorTables.roundMessage_toPoly_evalExcept]
  cases m with
  | zero => exact i.elim0
  | succ n =>
    simp only [ProductSumcheck.roundMessage, productPoly, A, Q, Algebra.algebraMap_self, map_id]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hMul : ((MLE a) * (MLE p)).evalExcept i (hypercubeSuffix i challenges y) =
        (MLE a).evalExcept i (hypercubeSuffix i challenges y) *
          (MLE p).evalExcept i (hypercubeSuffix i challenges y) := by
      simp only [evalExcept_eq_eval₂_insertNth, eval₂_mul]
    rw [hMul]
    have hEval (c : C) := evaluate_beforeRound i state hRep c
      (y : Fin (n + 1 - (i.val + 1)) → C)
    simp only [FactorTables.evaluate_eq_eval_MLE, Prod.mk.injEq] at hEval
    rw [evalExcept_eq_of_eval i challenges y (fun c => (hEval c).1),
      evalExcept_eq_of_eval i challenges y (fun c => (hEval c).2)]

omit [CommRing C] in
private theorem fullPoint_last (challenges : Fin m → C) :
    fullPoint (Fin.last m) challenges (emptySuffix m) = challenges := by
  rw [fullPoint, emptySuffix, Fin.append_cast_right, Fin.append_elim0]
  rfl

/-- Once every coordinate is fixed, the cached packed value gives the original terminal message. -/
private theorem terminalValue_eq (state : State C (Fin.last m))
    {a p : (Fin m → Fin 2) → C} {stmt : Statement Context C (Fin.last m)}
    (hRep : Represents state a p stmt.challenges) :
    terminalValue state = Computable.terminalMessage p stmt := by
  rw [terminalValue, hRep, fullPoint_last, Computable.terminalMessage, Computable.evalTable_eq]

end FactorTables

open OracleSpec OracleComp ProtocolSpec CoordinateWise.ScalarRound

variable {C Context ι : Type} [CommRing C] [BEq C] [LawfulBEq C] {m : ℕ}
  (OStmt : ι → Type) (a : Context → (Fin m → Fin 2) → C)

private abbrev Packed (C : Type) (m : ℕ) := (Fin m → Fin 2) → C

private abbrev Cached (C : Type) {m : ℕ} (i : Fin (m + 1)) :=
  Packed C m × State C i

/-- The round sends the polynomial for the current tables, then restricts both factors. -/
@[no_expose] private def cachedRoundProver (i : Fin m) :
    OracleProver []ₒ (Statement Context C i.castSucc) OStmt (Cached C i.castSucc)
      (Statement Context C i.succ) OStmt (Cached C i.succ) (Computable.roundPSpec C) :=
  scalarRoundOracleProver
    (prepare := fun ((stmt, oracles), (packed, factors)) =>
      let g := roundMessage i factors
      (g, (stmt, oracles, packed, factors, g)))
    (finish := fun (stmt, oracles, packed, factors, g) c =>
      ((Computable.roundNext i stmt g c, oracles), (packed, restrict i factors c)))

private instance (i : Fin m) :
    (cachedRoundProver (C := C) (Context := Context) OStmt i).OutputIsPure where
  output_is_pure := ⟨fun ((stmt, oracles, packed, factors, g), c) =>
    ((Computable.roundNext i stmt g c, oracles), (packed, restrict i factors c)), fun _ => rfl⟩

private def cachedLoop :
    OracleProver []ₒ (Statement Context C (0 : Fin (m + 1))) OStmt (Cached C (m := m) 0)
      (Statement Context C (Fin.last m)) OStmt (Cached C (Fin.last m))
      (Computable.tailLoopPSpec C m) :=
  Prover.seqCompose (fun i => Statement Context C i × (∀ j, OStmt j)) (Cached C)
    (cachedRoundProver OStmt)

private instance : (cachedLoop (C := C) (Context := Context) (m := m) OStmt).OutputIsPure :=
  Prover.OutputIsPure.seqCompose
    (fun i => Statement Context C i × (∀ j, OStmt j)) (Cached C)
    (cachedRoundProver OStmt) (fun _ => inferInstance)

/-- Send the remaining entry of the packed factor and return the original witness. -/
@[no_expose] private def cachedTerminal :
    OracleProver []ₒ (Statement Context C (Fin.last m)) OStmt (Cached C (Fin.last m))
      (Context × ((Fin m → C) × C)) OStmt (Packed C m) (Terminal.pSpec C) :=
  messageRoundOracleProver
    (prepare := fun ((stmt, oracles), (packed, factors)) =>
      let v := terminalValue factors
      (v, (stmt, oracles, packed, v)))
    (finish := fun (stmt, oracles, packed, v) => ((Terminal.nextStatement stmt v, oracles), packed))

private instance : (cachedTerminal (C := C) (Context := Context) (m := m) OStmt).OutputIsPure where
  output_is_pure := ⟨fun (stmt, oracles, packed, v) => ((Terminal.nextStatement stmt v, oracles),
    packed), fun _ => rfl⟩

/-- The relocation prover with internally restricted tables and the original public interface. -/
@[no_expose] def tailProver :
    OracleProver []ₒ (Statement Context C (0 : Fin (m + 1))) OStmt ((Fin m → Fin 2) → C)
      (Context × ((Fin m → C) × C)) OStmt ((Fin m → Fin 2) → C) (Computable.tailPSpec C m) :=
  let cached := (cachedLoop OStmt).append (cachedTerminal OStmt)
  { PrvState := cached.PrvState
    input := fun ((stmt, oracles), packed) =>
      cached.input ((stmt, oracles), (packed, initial (a stmt.ctx) packed))
    sendMessage := cached.sendMessage
    receiveChallenge := cached.receiveChallenge
    output := cached.output }

instance : (tailProver OStmt a).OutputIsPure := by
  have hPure : ((cachedLoop (C := C) (Context := Context) (m := m) OStmt).append
    (cachedTerminal OStmt)).OutputIsPure := inferInstance
  exact ⟨hPure.output_is_pure⟩

/-- Use the original verifier with the prover that retains the restricted tables. -/
def tailReduction [∀ j, OracleInterface (OStmt j)]
    (evaluateMultiplier : Context → (Fin m → C) → C) :
    OracleReduction []ₒ (Statement Context C (0 : Fin (m + 1))) OStmt ((Fin m → Fin 2) → C)
      (Context × ((Fin m → C) × C)) OStmt ((Fin m → Fin 2) → C) (Computable.tailPSpec C m) :=
  ⟨tailProver OStmt a, Computable.tailVerifier OStmt evaluateMultiplier⟩

section Correspondence

set_option backward.isDefEq.respectTransparency false in
/-- Erase private acceleration state from a sequence of prover steps. -/
private theorem seqCompose_run_erase {k : ℕ} (S V W : Fin (k + 1) → Type)
    {ns : Fin k → ℕ} {ps : ∀ i, ProtocolSpec (ns i)}
    (fast : ∀ i : Fin k, Prover []ₒ (S i.castSucc) (V i.castSucc) (S i.succ) (V i.succ) (ps i))
    (spec : ∀ i : Fin k, Prover []ₒ (S i.castSucc) (W i.castSucc) (S i.succ) (W i.succ) (ps i))
    (erase : ∀ i, V i → W i) (valid : ∀ i, S i → V i → Prop)
    (hFastPure : ∀ i, (fast i).OutputIsPure) (hSpecPure : ∀ i, (spec i).OutputIsPure)
    (hStep : ∀ i stmt state, valid i.castSucc stmt state →
      (fun (tr, out, next) => (tr, out, erase i.succ next)) <$> (fast i).run stmt state =
        (spec i).run stmt (erase i.castSucc state))
    (hValid : ∀ i stmt state, valid i.castSucc stmt state →
      ∀ result ∈ support ((fast i).run stmt state), valid i.succ result.2.1 result.2.2)
    (stmt : S 0) (state : V 0) (h : valid 0 stmt state) :
    (fun (tr, out, next) => (tr, out, erase (Fin.last k) next)) <$>
      (Prover.seqCompose S V fast).run stmt state =
      (Prover.seqCompose S W spec).run stmt (erase 0 state) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Prover.seqCompose_succ]
    erw [Prover.append_run (hPure := hFastPure 0), Prover.append_run (hPure := hSpecPure 0)]
    have hFirst := hStep 0 stmt state (by simpa only [Fin.castSucc_zero] using h)
    erw [← hFirst]
    simp only [map_bind, map_pure]
    simp only [liftAppendLeft, liftM_map, bind_map_left]
    apply bind_congr_of_forall_mem_support
    intro left hleft
    have hn := hValid 0 stmt state (by simpa only [Fin.castSucc_zero] using h) left
      (mem_support_of_mem_support_liftComp _ _ _ hleft)
    have ht := ih (S ∘ Fin.succ) (V ∘ Fin.succ) (W ∘ Fin.succ)
      (fun i => fast i.succ) (fun i => spec i.succ) (fun i => erase i.succ)
      (fun i => valid i.succ) (fun i => hFastPure i.succ) (fun i => hSpecPure i.succ)
      (fun i => hStep i.succ) (fun i => hValid i.succ) left.2.1 left.2.2 hn
    rw [← ht]
    simp only [liftAppendRight, liftM_map, bind_map_left, Function.comp_apply, Fin.succ_last]

private def CacheValid (i : Fin (m + 1)) :
    Statement Context C i × (∀ j, OStmt j) → Cached C i → Prop
  | (stmt, _), (packed, factors) => Represents factors (a stmt.ctx) packed stmt.challenges

omit [BEq C] [LawfulBEq C] in
private theorem cacheValid_initial (stmt : Statement Context C (0 : Fin (m + 1)))
    (oracles : ∀ j, OStmt j) (packed : Packed C m) :
    CacheValid OStmt a 0 (stmt, oracles) (packed, initial (a stmt.ctx) packed) := by
  have hEmpty : stmt.challenges = Fin.elim0 := funext fun j => j.elim0
  change Represents _ _ _ stmt.challenges
  rw [hEmpty]
  exact initial_represents (a stmt.ctx) packed

private theorem cachedRound_run (i : Fin m) (stmt : Statement Context C i.castSucc)
    (oracles : ∀ j, OStmt j) (packed : Packed C m) (factors : State C i.castSucc) :
    (cachedRoundProver OStmt i).run (stmt, oracles) (packed, factors) = (do
      let challenge ← liftComp ((Computable.roundPSpec C).getChallenge ⟨1, rfl⟩)
        ([]ₒ + [(Computable.roundPSpec C).Challenge]ₒ'challengeOracleInterface)
      let message := roundMessage i factors
      pure (FullTranscript.mk2 message challenge, (Computable.roundNext i stmt message challenge,
        oracles), (packed, restrict i factors challenge))) := by
  rw [cachedRoundProver, scalarRoundOracleProver_run]

private theorem cachedRound_run_erase (i : Fin m)
    (input : Statement Context C i.castSucc × (∀ j, OStmt j)) (state : Cached C i.castSucc)
    (h : CacheValid OStmt a i.castSucc input state) :
    (fun (tr, out, next) => (tr, out, next.1)) <$> (cachedRoundProver OStmt i).run input state =
      (Computable.roundProver OStmt i a).run input state.1 := by
  rcases input with ⟨stmt, oracles⟩
  rcases state with ⟨packed, factors⟩
  rw [cachedRound_run, Computable.roundProver, scalarRoundOracleProver_run]
  simp only [map_bind, map_pure]
  rw [roundMessage_eq i factors h]

private theorem cachedRound_run_valid (i : Fin m)
    (input : Statement Context C i.castSucc × (∀ j, OStmt j)) (state : Cached C i.castSucc)
    (h : CacheValid OStmt a i.castSucc input state)
    (result : (Computable.roundPSpec C).FullTranscript ×
      (Statement Context C i.succ × (∀ j, OStmt j)) × Cached C i.succ)
    (hr : result ∈ support ((cachedRoundProver OStmt i).run input state)) :
    CacheValid OStmt a i.succ result.2.1 result.2.2 := by
  rcases input with ⟨stmt, oracles⟩
  rcases state with ⟨packed, factors⟩
  rw [cachedRound_run] at hr
  obtain ⟨challenge, _, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
  have hresult := (mem_support_pure_iff _ _).mp hr
  subst result
  exact restrict_represents i factors challenge h

private theorem cachedLoop_run_erase [∀ j, OracleInterface (OStmt j)]
    (stmt : Statement Context C (0 : Fin (m + 1))) (oracles : ∀ j, OStmt j) (packed : Packed C m) :
    (fun (tr, out, next) => (tr, out, next.1)) <$>
      (cachedLoop OStmt).run (stmt, oracles) (packed, initial (a stmt.ctx) packed) =
      (Computable.tailLoopReduction OStmt a).prover.run (stmt, oracles) packed := by
  apply seqCompose_run_erase
    (fun i => Statement Context C i × (∀ j, OStmt j)) (Cached C) (fun _ => Packed C m)
    (cachedRoundProver OStmt) (fun i => Computable.roundProver OStmt i a) (fun _ next => next.1)
    (CacheValid OStmt a) (fun _ => inferInstance) (fun _ => inferInstance)
    (cachedRound_run_erase OStmt a) (cachedRound_run_valid OStmt a)
  exact cacheValid_initial OStmt a stmt oracles packed

omit [BEq C] [LawfulBEq C] in
private theorem cachedTerminal_run_eq (stmt : Statement Context C (Fin.last m))
    (oracles : ∀ j, OStmt j) (packed : Packed C m) (factors : State C (Fin.last m))
    (h : CacheValid OStmt a (Fin.last m) (stmt, oracles) (packed, factors)) :
    (cachedTerminal OStmt).run (stmt, oracles) (packed, factors) =
      (Computable.terminalProver OStmt).run (stmt, oracles) packed := by
  erw [cachedTerminal, Computable.terminalProver, messageRoundOracleProver_run,
    messageRoundOracleProver_run]
  change (pure (Terminal.transcript (terminalValue factors),
    (Terminal.nextStatement stmt (terminalValue factors), oracles), packed) : OracleComp _ _) = _
  rw [terminalValue_eq factors h]
  rfl

/-- The cached prover produces the same transcript, output statement, oracle values and packed
witness as the reference prover, as an oracle computation over the same challenge slots. -/
theorem tailProver_run_eq [∀ j, OracleInterface (OStmt j)]
    (evaluateMultiplier : Context → (Fin m → C) → C)
    (stmt : Statement Context C (0 : Fin (m + 1))) (oracles : ∀ j, OStmt j)
    (packed : (Fin m → Fin 2) → C) :
    (tailProver OStmt a).run (stmt, oracles) packed =
      (Computable.tailReduction OStmt a evaluateMultiplier).prover.run (stmt, oracles) packed := by
  change ((cachedLoop OStmt).append (cachedTerminal OStmt)).run (stmt, oracles)
    (packed, initial (a stmt.ctx) packed) =
      ((Computable.tailLoopReduction OStmt a).prover.append (Computable.terminalProver OStmt)).run
        (stmt, oracles) packed
  rw [Prover.append_run, Prover.append_run, ← cachedLoop_run_erase OStmt a stmt oracles packed]
  simp only [liftAppendLeft, liftM_map, bind_map_left]
  apply bind_congr_of_forall_mem_support
  rintro ⟨tr, ⟨stmtOut, oraclesOut⟩, packedOut, factorsOut⟩ hleft
  have hValid := Prover.seqCompose_support_closed
    (fun i => Statement Context C i × (∀ j, OStmt j)) (Cached C) (cachedRoundProver OStmt)
    (CacheValid OStmt a) (fun _ => inferInstance) (cachedRound_run_valid OStmt a)
    (stmt, oracles) (packed, initial (a stmt.ctx) packed)
    (cacheValid_initial OStmt a stmt oracles packed)
    (tr, (stmtOut, oraclesOut), packedOut, factorsOut)
    (mem_support_of_mem_support_liftComp _ _ _ hleft)
  rw [cachedTerminal_run_eq OStmt a stmtOut oraclesOut packedOut factorsOut hValid]

/-- The cached relocation and reference reductions run identically, including verifier rejection. -/
theorem tailReduction_run_eq [∀ j, OracleInterface (OStmt j)]
    (evaluateMultiplier : Context → (Fin m → C) → C)
    (stmt : Statement Context C (0 : Fin (m + 1))) (oracles : ∀ j, OStmt j)
    (packed : (Fin m → Fin 2) → C) :
    (tailReduction OStmt a evaluateMultiplier).run stmt oracles packed =
      (Computable.tailReduction OStmt a evaluateMultiplier).run stmt oracles packed := by
  simp only [OracleReduction.run, tailReduction, tailProver_run_eq OStmt a evaluateMultiplier,
    Computable.tailReduction_verifier]

end Correspondence

end RingSwitching.Packing.ProductSumcheck.Factorized
