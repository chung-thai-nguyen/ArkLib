/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.ProofSystem.Binius.FRIBinius.Executable
import ArkLib.ProofSystem.RingSwitching.Packing.ProductSumcheck.Factorized
import ArkLib.OracleReduction.Composition.Sequential.NoAmbient
import CompPoly.Fields.Binary.Tower.Concrete.Algebra
import VCVio.OracleComp.QueryTracking.LoggingOracle.Core

/-!
# Compiled FRI-Binius checks

The fixtures use GF(16) over GF(2) with the low-bit-first tower basis. A scripted oracle supplies
fixed inputs to the uniform samplers, so the challenge schedule and output values are reproducible.
-/

open ConcreteBinaryTower Module OracleSpec OracleComp ProtocolSpec

namespace BiniusRuntime

open Binius.BinaryBasefold AdditiveNTT
open RingSwitching.Packing.TensorPrefix.Computable

private abbrev noOutputOracle (i : Empty) : OracleInterface Unit := nomatch i

abbrev K := ConcreteBTField 0
abbrev L := ConcreteBTField 2

def wordEquiv (k : ℕ) : Fin (2 ^ (2 ^ k)) ≃ ConcreteBTField k where
  toFun i := ConcreteBinaryTower.fromNat i.val
  invFun x := ⟨x.toNat, x.toNat_lt⟩
  left_inv i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  right_inv := ConcreteBTField.fromNat_toNat

local instance fintypeK : Fintype K := Fintype.ofEquiv (Fin 2) (wordEquiv 0)
local instance fintypeL : Fintype L := Fintype.ofEquiv (Fin 16) (wordEquiv 2)
local instance : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
local instance : Fact (Nat.Prime (ringChar (ZMod 2))) := ⟨CharP.prime_ringChar _⟩

local instance : Algebra (ZMod 2) K := ZMod.algebra K 2
local instance : Algebra (ZMod 2) L := ZMod.algebra L 2
local instance : SampleableType L := SampleableType.ofEquiv (wordEquiv 2)
local instance algebra : Algebra K L := ConcreteBTFieldAlgebra (h_le := by decide)

def coords (x : L) (i : Fin 4) : K :=
  ConcreteBTField.ofBitVec (x.toBitVec.extractLsb' i.val 1)

def fromCoords (f : Fin 4 → K) : L :=
  ConcreteBTField.ofBitVec <| (f 3).toBitVec ++ (f 2).toBitVec ++ (f 1).toBitVec ++ (f 0).toBitVec

def asFinsupp (f : Fin 4 → K) : Fin 4 →₀ K where
  support := Finset.univ.filter (fun i => f i ≠ 0)
  toFun := f
  mem_support_toFun i := by simp

theorem coords_fromCoords (f : Fin 4 → K) (i : Fin 4) : coords (fromCoords f) i = f i := by
  apply ConcreteBTField.ext
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hj0 : j = 0 := by omega
  subst j
  fin_cases i <;>
    simp only [coords, fromCoords, ConcreteBTField.toBitVec_ofBitVec, Nat.pow_zero, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Order.lt_one_iff, BitVec.getLsbD_eq_getElem,
      BitVec.getElem_extractLsb', Nat.add_zero]
  all_goals
    rw [BitVec.getLsbD_eq_getElem] <;> norm_num
    repeat' (rw [BitVec.getElem_append]; norm_num)

theorem fromCoords_coords (x : L) : fromCoords (coords x) = x := by
  apply ConcreteBTField.ext
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  change j < 4 at hj
  interval_cases j <;>
    simp only [coords, fromCoords, ConcreteBTField.toBitVec_ofBitVec, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append] <;> norm_num

theorem coords_add (x y : L) (i : Fin 4) : coords (x + y) i = coords x i + coords y i := by
  apply ConcreteBTField.ext
  change (x.toBitVec ^^^ y.toBitVec).extractLsb' i.val 1 =
    x.toBitVec.extractLsb' i.val 1 ^^^ y.toBitVec.extractLsb' i.val 1
  exact BitVec.extractLsb'_xor

theorem coords_smul (a : K) (x : L) (i : Fin 4) : coords (a • x) i = a • coords x i := by
  rcases concrete_eq_zero_or_eq_one (a := a) (h_k_zero := rfl) with rfl | rfl
  · change coords ((0 : K) • x) i = (0 : K) • coords x i
    rw [zero_smul, zero_smul]
    change ConcreteBTField.ofBitVec (k := 0) ((0#4).extractLsb' i.val 1) = _
    rw [BitVec.extractLsb'_zero]
    rfl
  · change coords ((1 : K) • x) i = (1 : K) • coords x i
    simp

def basis : Basis (Fin 4) K L := .ofRepr {
  toFun := fun x => asFinsupp (coords x)
  invFun := fun f => fromCoords f
  left_inv := fromCoords_coords
  right_inv := fun f => Finsupp.ext fun i => coords_fromCoords f i
  map_add' := fun x y => Finsupp.ext fun i => by
    change coords (x + y) i = (asFinsupp (coords x) + asFinsupp (coords y)) i
    rw [Finsupp.add_apply]
    exact coords_add x y i
  map_smul' := fun a x => Finsupp.ext fun i => by
    change coords (a • x) i = (a • asFinsupp (coords x)) i
    rw [Finsupp.smul_apply]
    exact coords_smul a x i
}

theorem basis_zero : basis 0 = 1 := by
  change fromCoords (Finsupp.single 0 1) = 1
  apply ConcreteBTField.ext
  simp only [fromCoords, ConcreteBTField.toBitVec_ofBitVec, Finsupp.single_apply]
  decide

def basisWord (i : Fin 4) : L := fromNat (2 ^ i.val)

theorem basis_eq_word (i : Fin 4) : basis i = basisWord i := by
  change fromCoords (Finsupp.single i 1) = fromNat (2 ^ i.val)
  apply ConcreteBTField.ext
  fin_cases i <;>
    simp only [fromCoords, ConcreteBTField.toBitVec_ofBitVec, Finsupp.single_apply] <;> decide

theorem coords_eq_repr (x : L) (i : Fin 4) : coords x i = basis.repr x i := rfl

local instance independentBasis : Fact (LinearIndependent K basisWord) :=
  ⟨(funext basis_eq_word) ▸ basis.linearIndependent⟩

local instance : Fact (LinearIndependent (ZMod 2) basisWord) :=
  ⟨independentBasis.out.restrict_scalars' (ZMod 2)⟩

local instance : Fact (basisWord 0 = 1) := ⟨(basis_eq_word 0).symm.trans basis_zero⟩

def cubeBasis (u : Cube 2) : L := basisWord (finFunctionFinEquiv u)
def cubeCoords (x : L) (u : Cube 2) : K := coords x (finFunctionFinEquiv u)

theorem cubeCoords_spec : ∃ b : Basis (Fin 4) K L,
    (⇑b) = basisWord ∧ cubeCoords = fun x u => b.repr x (finFunctionFinEquiv u) :=
  ⟨basis, funext basis_eq_word, rfl⟩

/-- Interpret a Boolean cube coordinate as an element of the small field. -/
def bit (i : Fin 2) : K := if i.val = 0 then 0 else 1

/-- The source polynomial is `X₀ + X₂`. -/
def sourceOne (y : Fin 3 → Fin 2) : K := bit (y 0) + bit (y 2)

/-- The source polynomial is `X₀ + X₂X₃`. -/
def sourceTwo (y : Fin 4 → Fin 2) : K := bit (y 0) + bit (y 2) * bit (y 3)

def pointOne : Fin 3 → L := ![1, 0, 0]
def pointTwo : Fin 4 → L := ![1, 0, 0, 0]

def packedOne (i : Fin 2) : L := fromNat (![10, 5] i)
def packedTwo (i : Fin 4) : L := fromNat (![10, 10, 10, 5] i)

private theorem rateOne : 1 + 1 < 4 := by decide
private theorem rateTwo : 2 + 1 < 4 := by decide

local instance (m : ℕ) : Fact ((1 : ℕ) ∣ m) := ⟨one_dvd m⟩

/-- With `R = 1`, one folding block starts from four coded symbols. -/
def firstOne : Fin 4 → L :=
  firstOracleEncodingTable (ℓ := 1) (𝓡 := 1) basisWord rateOne packedOne

/-- With `R = 1`, two folding blocks start from eight coded symbols. -/
def firstTwo : Fin 8 → L :=
  firstOracleEncodingTable (ℓ := 2) (𝓡 := 1) basisWord rateTwo packedTwo

/-- At round zero, the domain index is the low-bit-first tower word. -/
abbrev InitialOracles {m : ℕ} [NeZero m] (hRate : m + 1 < 4)
    (ϑ : ℕ := 1) [NeZero ϑ] :=
  ∀ j, OracleStatement (ZMod 2) basisWord (h_ℓ_add_R_rate := hRate) ϑ (0 : Fin (m + 1)) j

/-- Read the coded word, optionally changing the value queried at zero. -/
def firstFamily {m : ℕ} [NeZero m] (hRate : m + 1 < 4)
    (encoded : Fin (2 ^ (m + 1)) → L) (tamper : Bool)
    (ϑ : ℕ := 1) [NeZero ϑ] : InitialOracles hRate ϑ :=
  fun _ x =>
    let result := encoded (Fin.ofNat (2 ^ (m + 1)) x.val.toNat)
    if tamper && x.val.toNat == 0 then result + 1 else result

def foldedPoint (j : Fin 4) :
    sDomain (ZMod 2) basisWord (ℓ := 2) (R_rate := 1) rateTwo (1 : Fin 4) :=
  finToSDomainExecutable (h_ℓ_add_R_rate := rateTwo) basisWord (1 : Fin 4) (by decide) j

def firstPoint (j : Fin 4) :
    sDomain (ZMod 2) basisWord (ℓ := 1) (R_rate := 1) rateOne (0 : Fin 4) :=
  finToSDomainExecutable (h_ℓ_add_R_rate := rateOne) basisWord (0 : Fin 4) (by decide) j

/-- Two batching coordinates precede the optional separate sum-check, folding, and one query. -/
def challenges (prefixRounds : ℕ) (folding : List ℕ) (queryBound : ℕ) : List (ℕ × ℕ) :=
  List.replicate (2 + prefixRounds) (15, 0) ++ folding.map (15, ·) ++ [(queryBound, 0)]

structure SampleScript where
  remaining : List (ℕ × ℕ)
  valid : Bool := true

/-- Interpret each scripted answer and record a mismatch in its expected sampling bound. -/
def fixedUniform : QueryImpl unifSpec (StateM SampleScript) where
  toFun n := do
    let state ← get
    match state.remaining with
    | [] =>
        set { state with valid := false }
        pure 0
    | (bound, a) :: rest =>
        set (SampleScript.mk rest (state.valid && n == bound && decide (a ≤ n)))
        pure (Fin.ofNat (n + 1) a)

def SampleScript.finished (s : SampleScript) : Bool :=
  s.valid && s.remaining.isEmpty

def challengeScript {n : ℕ} {wire : ProtocolSpec n}
    [∀ j, SampleableType (wire.Challenge j)] :
    QueryImpl ([]ₒ + [wire.Challenge]ₒ'challengeOracleInterface) (StateM SampleScript) where
  toFun
    | .inl i => nomatch i
    | .inr q => simulateQ fixedUniform (challengeQueryImpl (pSpec := wire) q)

structure OpeningObservation where
  samplesMatched : Bool
  proverAccepted : Bool
  honest : Option Bool
  wrongClaim : Option Bool
  wrongFirstWord : Option Bool
  tamperedTranscriptVerdict : Option (Option Bool)
  wireValues : List ℕ
  deriving Repr

/-- Replay the honest transcript against the honest statement and each changed input. -/
def observe {n : ℕ} {wire : ProtocolSpec n} {Stmt Witness Out WitOut : Type}
    [∀ j, SampleableType (wire.Challenge j)]
    (R : Reduction []ₒ Stmt Witness Out WitOut wire) (readVerdict : Out → Bool)
    (stmts : Stmt × Stmt × Stmt) (witness : Witness) (samples : List (ℕ × ℕ))
    (readWire : wire.FullTranscript → List ℕ)
    (tamperTranscript : Option (wire.FullTranscript → wire.FullTranscript) := none) :
    OpeningObservation :=
  let ((tr, st, _), script) :=
    (simulateQ challengeScript (R.prover.run stmts.1 witness)).run (SampleScript.mk samples true)
  let verify s transcript := (R.verifier.run s transcript).run.runEmpty.map readVerdict
  ⟨script.finished, readVerdict st, verify stmts.1 tr, verify stmts.2.1 tr,
    verify stmts.2.2 tr, tamperTranscript.map (fun tamper => verify stmts.1 (tamper tr)),
    readWire tr⟩

def OpeningObservation.passes (o : OpeningObservation) (expectedWire : List ℕ)
    (expectTamper : Bool) : Bool :=
  o.samplesMatched && o.proverAccepted && o.honest == some true && o.wrongClaim == none &&
    o.wrongFirstWord == none &&
    o.tamperedTranscriptVerdict == (if expectTamper then some none else none) &&
    o.wireValues == expectedWire

def observeOne {n : ℕ} {wire : ProtocolSpec n} {Out WitOut : Type}
    [∀ j, SampleableType (wire.Challenge j)]
    (R : Reduction []ₒ (((Fin 3 → L) × L) × InitialOracles rateOne) (Cube 3 → K)
        Out WitOut wire)
    (verdict : Out → Bool) (prefixRounds : ℕ) (readFinal : wire.FullTranscript → L) :
    OpeningObservation :=
  let oracle := firstFamily rateOne firstOne false
  let badOracle := firstFamily rateOne firstOne true
  observe R verdict (((pointOne, 1), oracle), ((pointOne, 0), oracle), ((pointOne, 1), badOracle))
    sourceOne (challenges prefixRounds [0] 3) (fun tr => [(readFinal tr).toNat])

def observeTwo {n : ℕ} {wire : ProtocolSpec n} {Out WitOut : Type}
    [∀ j, SampleableType (wire.Challenge j)]
    (R : Reduction []ₒ (((Fin 4 → L) × L) × InitialOracles rateTwo) (Cube 4 → K)
        Out WitOut wire)
    (verdict : Out → Bool) (prefixRounds : ℕ) (readFinal : wire.FullTranscript → L)
    (readCommit : wire.FullTranscript → (sDomain (ZMod 2) basisWord (ℓ := 2) (R_rate := 1)
      rateTwo (1 : Fin 4) → L)) :
    OpeningObservation :=
  let oracle := firstFamily rateTwo firstTwo false
  let badOracle := firstFamily rateTwo firstTwo true
  observe R verdict (((pointTwo, 1), oracle), ((pointTwo, 0), oracle), ((pointTwo, 1), badOracle))
    sourceTwo (challenges prefixRounds [2, 4] 7) fun tr =>
      let committed := readCommit tr
      [(committed (foldedPoint 0)).toNat, (committed (foldedPoint 1)).toNat, (readFinal tr).toNat]

def check (label : String) (ok : Unit → Bool) : IO Unit := do
  unless ok () do throw (IO.userError s!"Binius runtime check failed: {label}")
  IO.println s!"ok: {label}"

def checkOpening (label : String) (expectedWire : List ℕ)
    (run : Unit → OpeningObservation) (expectTamper : Bool := false) : IO Unit := do
  let result := run ()
  unless result.passes expectedWire expectTamper do
    throw (IO.userError s!"Binius runtime check failed: {label}: {repr result}")
  IO.println s!"ok: {label}"

def fieldChecks : IO Unit := do
  check "tower basis and exact finite sampling" fun _ =>
    let (word, script) := (simulateQ fixedUniform ($ᵗ L)).run (SampleScript.mk [(15, 7)] true)
    let words := (List.ofFn basisWord).map ConcreteBTField.toNat
    words == [1, 2, 4, 8] && word.toNat == 7 && script.finished &&
      Fintype.card K == 2 && Fintype.card L == 16

def packingChecks : IO Unit := do
  check "both source evaluations at the opening points are one" fun _ =>
    pointOne 0 + pointOne 2 == 1 && pointTwo 0 + pointTwo 2 * pointTwo 3 == 1
  check "packing to one and two retained variables" fun _ =>
    let one := pack cubeBasis (ℓ := 3) (m := 1) rfl sourceOne
    let two := pack cubeBasis (ℓ := 4) (m := 2) rfl sourceTwo
    List.ofFn (one ∘ finFunctionFinEquiv.symm) == List.ofFn packedOne &&
      List.ofFn (two ∘ finFunctionFinEquiv.symm) == List.ofFn packedTwo
  check "carrier columns, reconstruction, and nonzero batching coordinates" fun _ =>
    let r : Fin 3 → L := ![fromNat 2, fromNat 4, fromNat 4]
    let c : Fin 2 → L := ![fromNat 2, fromNat 4]
    let α := honestMessage (ℓ := 3) (m := 1) (κ := 2) rfl r sourceOne
    (List.ofFn (α ∘ finFunctionFinEquiv.symm)).map ConcreteBTField.toNat == [4, 5, 4, 5] &&
      ((headVerify cubeBasis cubeCoords (ℓ := 3) (m := 1) rfl (r, fromNat 6) α c).map
        (fun result => result.target.toNat)) == some 14

/-- As univariate polynomials in the tower, the initial novel-coordinate tables give
`10 + 5x` and `10 + 15x² + 5x³`, with coefficients written as stored words. -/
def encodingChecks : IO Unit := do
  check "one-block initial encoding" fun _ =>
    (List.ofFn firstOne).map ConcreteBTField.toNat == [10, 15, 0, 5]
  check "two-block initial encoding" fun _ =>
    (List.ofFn firstTwo).map ConcreteBTField.toNat == [10, 0, 5, 10, 4, 0, 1, 0]
  check "round-one normalized domain order" fun _ =>
    (List.ofFn fun j : Fin 4 => (foldedPoint j).val.toNat) == [0, 1, 13, 12]

def packedWitnessOne : Cube 1 → L := packedOne ∘ finFunctionFinEquiv

@[macro_inline] def honestInitialOne (_ : Unit) : InitialOracles rateOne :=
  honestInitialOracleStatementExecutable (ZMod 2) basisWord 1 (h_ℓ_add_R_rate := rateOne)
    (Binius.FRIBinius.tableWitnessEquiv packedWitnessOne)

open RingSwitching in
/-- Open the packed polynomial `10 + 15Y₀` at tower word `2`. Its value is `15`, and folding
at the scripted challenge zero exposes the independent constant `10`. -/
def basefoldChecks : IO Unit := do
  check "standalone Binary Basefold honest commitment" fun _ =>
    let oracle := honestInitialOne ()
    let words := List.ofFn fun j : Fin 4 =>
      (oracle ⟨0, by decide⟩ (firstPoint j)).toNat
    words == [10, 15, 0, 5]
  checkOpening "standalone Binary Basefold opening and rejection" [10] fun _ =>
    let evalStmt : MLPEvalStatement L 1 → MLPEvalStatement L 1 := id
    let R := Opening.openingReduction (ZMod 2) basisWord evalStmt
      Binius.FRIBinius.tableWitnessEquiv 1 (ϑ := 1) (h_rate := rateOne)
    let honest : MLPEvalStatement L 1 := ⟨![fromNat 2], fromNat 15⟩
    let wrong : MLPEvalStatement L 1 := ⟨![fromNat 2], fromNat 14⟩
    let oracle := honestInitialOne ()
    let badOracle := firstFamily rateOne firstOne true
    observe (R.toReduction (Oₛₒ := noOutputOracle)) Prod.fst
      ((honest, oracle), (wrong, oracle), (honest, badOracle))
      packedWitnessOne [(15, 0), (3, 0)] fun tr =>
        [(show L from tr.messages ⟨2, by decide⟩).toNat]

/-- Run the query verifier with two width-one blocks and log its reads even on rejection.
With zero words the first repetition carries zero into the second block. Changing that block's
word to one forces a carry mismatch before the second repetition can read any oracles. -/
private def queryObservation (corruptSecondBlock : Bool) (finalConstant : L) :
    Option Bool × Option (List (ℕ × ℕ)) :=
  let querySpec := pSpecQuery (ZMod 2) basisWord 2 (h_ℓ_add_R_rate := rateTwo)
  let queryPoint (index : Fin 8) :=
    finToSDomainExecutable (𝔽q := ZMod 2) (h_ℓ_add_R_rate := rateTwo)
      basisWord (0 : Fin 4) (by decide) index
  let transcript := FullTranscript.mk1 (pSpec := querySpec) ![queryPoint 0, queryPoint 2]
  let stmt : FinalSumcheckStatementOut (L := L) (ℓ := 2) :=
    { sumcheck_target := 0, challenges := ![fromNat 2, fromNat 4], finalConstant }
  let oracles : ∀ j,
      OracleStatement (ZMod 2) basisWord (h_ℓ_add_R_rate := rateTwo) 1 (Fin.last 2) j :=
    fun j _ => if corruptSecondBlock && j.val == 1 then 1 else 0
  let verifier := QueryPhase.queryOracleVerifierExecutable (ZMod 2) basisWord 2 (ϑ := 1)
    (h_ℓ_add_R_rate := rateTwo)
  let program := (verifier.verify (Oₛₒ := noOutputOracle) stmt transcript.challenges).run
  let (verdict, log) := (simulateQ (OracleInterface.simOracle2 []ₒ oracles transcript.messages)
    program.withQueryLog).runEmpty
  let reads := log.mapM fun entry => match entry.1 with
    | .inr (.inl ⟨block, point⟩) => some (block.val, point.val.toNat)
    | _ => none
  (verdict, reads)

/-- Check the expected order in field words, independently of the fiber helpers under test. -/
private def queryChecks : IO Unit := do
  let firstRepetition : List (ℕ × ℕ) := [(0, 0), (0, 1), (1, 0), (1, 1)]
  let secondRepetition : List (ℕ × ℕ) := [(0, 2), (0, 3), (1, 0), (1, 1)]
  check "query verifier: both repetitions read their fibers in order" fun _ =>
    queryObservation false 0 == (some true, some (firstRepetition ++ secondRepetition))
  check "query verifier: carry mismatch prevents the next repetition" fun _ =>
    queryObservation true 0 == (none, some firstRepetition)
  check "query verifier: final constant mismatch prevents the next repetition" fun _ =>
    queryObservation false 1 == (none, some firstRepetition)

open Binius.FRIBinius.Executable in
/-- The two-block packed polynomial is `10 + 15Y₀Y₁`, with field words for the coefficients.
The first fold at word `2` yields the Boolean table `[10, 15]`, whose coded values at indices
`0, 1` are `10, 5`. The second fold at word `4` leaves constant `7`. -/
def openingChecks : IO Unit := do
  checkOpening "modular, one block: accept honest and reject both mutations" [10] fun _ =>
    let R := modularReduction (K := K) (κ := 2) (ℓ' := 1) (R := 1) (ϑ := 1)
      basisWord basisWord cubeCoords rfl rateOne 1 cubeCoords_spec
    observeOne (R.toReduction (Oₛₒ := noOutputOracle)) Prod.fst 1
      (fun tr => tr.messages ⟨7, by decide⟩)
  checkOpening "modular, two blocks: accept honest and reject both mutations" [10, 5, 7] fun _ =>
    let R := modularReduction (K := K) (κ := 2) (ℓ' := 2) (R := 1) (ϑ := 1)
      basisWord basisWord cubeCoords rfl rateTwo 1 cubeCoords_spec
    observeTwo (R.toReduction (Oₛₒ := noOutputOracle)) Prod.fst 2
      (fun tr => tr.messages ⟨12, by decide⟩) (fun tr => tr.messages ⟨9, by decide⟩)
  checkOpening "unrolled, one block: accept honest and reject both mutations" [10] fun _ =>
    let R := unrolledReduction (K := K) (κ := 2) (ℓ' := 1) (R := 1) (ϑ := 1)
      basisWord basisWord cubeCoords rfl rateOne 1 cubeCoords_spec
    observeOne (R.toReduction (Oₛₒ := noOutputOracle)) Prod.fst 0
      (fun tr => tr.messages ⟨4, by decide⟩)
  checkOpening "unrolled, two blocks: accept honest and reject both mutations" [10, 5, 7] fun _ =>
    let R := unrolledReduction (K := K) (κ := 2) (ℓ' := 2) (R := 1) (ϑ := 1)
      basisWord basisWord cubeCoords rfl rateTwo 1 cubeCoords_spec
    observeTwo (R.toReduction (Oₛₒ := noOutputOracle)) Prod.fst 0
      (fun tr => tr.messages ⟨7, by decide⟩) (fun tr => tr.messages ⟨4, by decide⟩)

local instance : Fact ((2 : ℕ) ∣ 2) := ⟨dvd_rfl⟩

private abbrev wideOpeningPSpec :=
  Binius.FRIBinius.Executable.openingPSpec (ℓ' := 2) (R := 1) (ϑ := 2)
    basisWord rateTwo 2

private abbrev wideInputOracle :=
  OracleStatement (ZMod 2) basisWord (h_ℓ_add_R_rate := rateTwo) 2 (0 : Fin 3)

private abbrev wideModularWire := ringSwitchPSpec L 2 2 ++ₚ wideOpeningPSpec
private abbrev wideUnrolledWire := headPSpec L 2 ++ₚ wideOpeningPSpec

open Binius.FRIBinius.Executable in
private def wideModular : OracleProof []ₒ ((Fin 4 → L) × L) wideInputOracle
    (Cube 4 → K) wideModularWire :=
  modularReduction (K := K) (κ := 2) (ℓ' := 2) (R := 1) (ϑ := 2)
    basisWord basisWord cubeCoords rfl rateTwo 2 cubeCoords_spec

/-- Assemble the same opening with either relocation prover for the runtime comparison. -/
private def assembleWideModular (useCache : Bool) :
    OracleProof []ₒ ((Fin 4 → L) × L) wideInputOracle (Cube 4 → K) wideModularWire :=
  let basis : Cube 2 → L := basisWord ∘ finFunctionFinEquiv
  let head := headReduction wideInputOracle basis cubeCoords (m := 2) rfl
  let multiplier := prefixMultiplierTable cubeCoords (m := 2) rfl
  let evaluateMultiplier := prefixEvaluateMultiplier basis cubeCoords (m := 2) rfl
  let tail := if useCache then
      RingSwitching.Packing.ProductSumcheck.Factorized.tailReduction wideInputOracle
        multiplier evaluateMultiplier
    else RingSwitching.Packing.ProductSumcheck.Computable.tailReduction wideInputOracle
      multiplier evaluateMultiplier
  Binius.FRIBinius.appendOpeningReduction (ZMod 2) basisWord (ϑ := 2) rateTwo (head.append tail)
    evalMultiplier (Opening.toProductClaim ∘ Opening.contextualQuery (L := L) (ℓ := 2)
      (Context L 4 2)) Binius.FRIBinius.tableWitnessEquiv 2

open Binius.FRIBinius.Executable in
private def wideUnrolled : OracleProof []ₒ ((Fin 4 → L) × L) wideInputOracle
    (Cube 4 → K) wideUnrolledWire :=
  unrolledReduction (K := K) (κ := 2) (ℓ' := 2) (R := 1) (ϑ := 2)
    basisWord basisWord cubeCoords rfl rateTwo 2 cubeCoords_spec

/-- Two polynomial/challenge pairs precede the final scalar in the width-two suffix. -/
private def wideFinalPos : Fin 6 := ⟨4, by decide⟩

private def wideFinalScalar (tr : wideOpeningPSpec.FullTranscript) : L :=
  tr wideFinalPos

/-- Replace only the final scalar in the common Binary BaseFold suffix. -/
private def changeWideFinalScalar (tr : wideOpeningPSpec.FullTranscript) :
    wideOpeningPSpec.FullTranscript :=
  Function.update tr wideFinalPos (wideFinalScalar tr + 1)

private def wideClaim : (Fin 4 → L) × L :=
  let point : Fin 4 → L := ![fromNat 2, fromNat 4, fromNat 4, fromNat 2]
  (point, point 0 + point 2 * point 3)

private def wideSamples (relocation : List ℕ) : List (ℕ × ℕ) :=
  ([2, 4] ++ relocation ++ [2, 4]).map (15, ·) ++ [(7, 0), (7, 7)]

/-- Open the same packed polynomial as in the two-block cases, but fold at words 2 and 4
within a single block. The source point is off the Boolean cube. The batching challenges
are words 2 and 4; the modular relocation challenges are words 3 and 5. The two query
repetitions use domain indices 0 and 7. -/
private def observeWide {n : ℕ} {prefixSpec : ProtocolSpec n} {Out WitOut : Type}
    [∀ j, SampleableType ((prefixSpec ++ₚ wideOpeningPSpec).Challenge j)]
    (R : Reduction []ₒ (((Fin 4 → L) × L) × InitialOracles rateTwo 2) (Cube 4 → K)
      Out WitOut (prefixSpec ++ₚ wideOpeningPSpec))
    (verdict : Out → Bool) (relocation : List ℕ) : OpeningObservation :=
  let oracle := firstFamily rateTwo firstTwo false 2
  let badOracle := firstFamily rateTwo firstTwo true 2
  observe (wire := prefixSpec ++ₚ wideOpeningPSpec) R verdict
    ((wideClaim, oracle), ((wideClaim.1, wideClaim.2 + 1), oracle), (wideClaim, badOracle))
    sourceTwo (wideSamples relocation)
    (fun tr => [(wideFinalScalar tr.snd).toNat])
    (some fun tr => tr.fst ++ₜ changeWideFinalScalar tr.snd)

def wideChecks : IO Unit := do
  checkOpening "modular, two folds in one block: reject a changed final scalar" [7]
      (expectTamper := true) fun _ =>
    observeWide (prefixSpec := ringSwitchPSpec L 2 2)
      (wideModular.toReduction (Oₛₒ := noOutputOracle)) Prod.fst [3, 5]
  checkOpening "unrolled, two folds in one block: reject a changed final scalar" [7]
      (expectTamper := true) fun _ =>
    observeWide (prefixSpec := headPSpec L 2)
      (wideUnrolled.toReduction (Oₛₒ := noOutputOracle)) Prod.fst []

private inductive VerifierRead where
  | inputWord
  | message (position : ℕ)
  deriving BEq, Repr

/-- The all-zero column has nonzero weight at the fixture's opening point. -/
private def changeBatchingMessage (tr : (headPSpec L 2).FullTranscript) :
    (headPSpec L 2).FullTranscript :=
  Function.update tr 0 fun column => if column = (fun _ => 0) then tr 0 column + 1 else tr 0 column

/-- Adding `X` changes `g(0) + g(1)` by one without exceeding degree two. -/
private def changeRelocationMessage (g : Sumcheck.Impl.Representation.Message L 2) :
    Sumcheck.Impl.Representation.Message L 2 :=
  ⟨g.val + CompPoly.CPolynomial.X, by
    exact (CompPoly.CPolynomial.degree_add_le _ _).trans (max_le g.property (by
      rw [CompPoly.CPolynomial.degree_X]
      decide))⟩

/-- Log the raw verifier's oracle reads, before interpreting them against the transcript. -/
private def checkWideGuard {n : ℕ} {wire : ProtocolSpec n}
    [∀ j, OracleInterface (wire.Message j)] [∀ j, SampleableType (wire.Challenge j)]
    (label : String)
    (R : OracleProof []ₒ ((Fin 4 → L) × L) wideInputOracle (Cube 4 → K) wire)
    (relocation : List ℕ) (tamper : wire.FullTranscript → wire.FullTranscript)
    (expectedReads : List VerifierRead) : IO Unit := do
  let oracle := firstFamily rateTwo firstTwo false 2
  let ((tr, _, _), script) :=
    (simulateQ challengeScript ((R.prover (Oₛₒ := noOutputOracle)).run
      (wideClaim, oracle) sourceTwo)).run
      (SampleScript.mk (wideSamples relocation) true)
  let verify (transcript : wire.FullTranscript) : Option Bool × List VerifierRead :=
    let program := (R.verifier (Oₛₒ := noOutputOracle)).verify (Oₛₒ := noOutputOracle)
      wideClaim transcript.challenges
    let (verdict, reads) := (simulateQ (OracleInterface.simOracle2 []ₒ oracle transcript.messages)
      program.run.withQueryLog).runEmpty
    (verdict, reads.map fun entry => match entry.1 with
      | .inl i => nomatch i
      | .inr (.inl _) => VerifierRead.inputWord
      | .inr (.inr ⟨slot, _⟩) => VerifierRead.message slot.val.val)
  let (honest, honestReads) := verify tr
  let tampered := verify (tamper tr)
  unless script.finished && honest == some true &&
      honestReads.take expectedReads.length == expectedReads &&
      honestReads.contains VerifierRead.inputWord && tampered == (none, expectedReads) do
    throw (IO.userError (s!"Binius runtime check failed: {label}; " ++
      s!"samples matched: {script.finished}; honest: {repr (honest, honestReads)}; " ++
      s!"tampered: {repr tampered}"))
  IO.println s!"ok: {label}"

private def earlyGuardChecks : IO Unit := do
  checkWideGuard (wire := wideModularWire)
    "modular: a changed batching message stops verification before relocation"
    wideModular [3, 5] (fun tr => (changeBatchingMessage tr.fst.fst ++ₜ tr.fst.snd) ++ₜ tr.snd)
    [.message 0]
  checkWideGuard (wire := wideUnrolledWire)
    "unrolled: a changed batching message stops verification before the opening"
    wideUnrolled [] (fun tr => changeBatchingMessage tr.fst ++ₜ tr.snd) [.message 0]
  checkWideGuard (wire := wideModularWire)
    "modular: a changed first relocation message stops verification before the next round"
    wideModular [3, 5] (fun tr =>
      let tail := tr.fst.snd
      let changedTail := Function.update tail 0 (changeRelocationMessage (tail 0))
      (tr.fst.fst ++ₜ changedTail) ++ₜ tr.snd) [.message 0, .message 2]

section FactorizedTail

open RingSwitching.Packing.ProductSumcheck

local instance : OracleInterface L := OracleInterface.instDefault

private abbrev TailOracle (_ : Unit) := L

private abbrev RelocationProver (n : ℕ) :=
  OracleProver []ₒ (Statement Unit L (0 : Fin (n + 1))) TailOracle (Cube n → L)
    (Unit × ((Fin n → L) × L)) TailOracle (Cube n → L) (Computable.tailPSpec L n)

private def relocationProver (useCache : Bool) {n : ℕ} (a : Unit → Cube n → L) :
    RelocationProver n :=
  if useCache then Factorized.tailProver TailOracle a
  else (Computable.tailReduction TailOracle a (fun _ _ => 0)).prover

/-- Read each round as `[c₀, c₁, c₂, challenge]`, with coefficients in increasing degree. -/
private def tailRoundWords {n : ℕ} (tr : (Computable.tailPSpec L n).FullTranscript) :
    List (List ℕ) :=
  (List.finRange n).map fun i =>
    let round := FullTranscript.component (pSpec := fun _ : Fin n => Computable.roundPSpec L)
      tr.fst i
    let g : Sumcheck.Impl.Representation.Message L 2 := round 0
    let challenge : L := round 1
    [(g.val.coeff 0).toNat, (g.val.coeff 1).toNat, (g.val.coeff 2).toNat, challenge.toNat]

private structure TailTrace where
  samplesMatched : Bool
  rounds : List (List ℕ)
  terminal : ℕ
  returnedChallenges : List ℕ
  returnedValue : ℕ
  returnedOracleValue : ℕ
  returnedTable : List ℕ
  deriving BEq

/-- Compare every coefficient, challenge, and terminal value, not just acceptance. -/
private def tailTrace {n : ℕ} (samples : List (ℕ × ℕ)) (target : L) (p : Cube n → L)
    (prover : RelocationProver n) : TailTrace :=
  let ((transcript, ((_, (challenges, value)), oracles), table), script) :=
    (simulateQ challengeScript (prover.run (⟨(), Fin.elim0, target⟩, fun _ => fromNat 6) p)).run
      (SampleScript.mk samples true)
  let terminal : L := transcript.snd 0
  { samplesMatched := script.finished
    rounds := tailRoundWords transcript
    terminal := terminal.toNat
    returnedChallenges := (List.finRange n).map fun i => (challenges i).toNat
    returnedValue := value.toNat
    returnedOracleValue := (oracles ()).toNat
    returnedTable := (List.finRange (2 ^ n)).map fun i =>
      (table (finFunctionFinEquiv.symm i)).toNat }

private def checkTailTrace {n : ℕ} (samples : List (ℕ × ℕ)) (target : L)
    (a p : Cube n → L) (expectedRounds : List (List ℕ)) (expectedTerminal : ℕ) : Bool :=
  let cached := tailTrace samples target p (relocationProver true (fun _ => a))
  let reference := tailTrace samples target p (relocationProver false (fun _ => a))
  cached.samplesMatched && cached.rounds == expectedRounds &&
    cached.terminal == expectedTerminal && cached == reference

/-- Both tables have a nonzero mixed coefficient on the first two coordinates. The expected
transcript follows by adding the pairwise affine products over each suffix and then restricting
at words `3, 4, 7, 11`. Every resulting round polynomial has degree two. -/
private def mixedTail : Bool :=
  let aWords : Fin 16 → ℕ := ![9, 8, 7, 2, 2, 7, 11, 1, 8, 14, 2, 4, 7, 3, 10, 13]
  let pWords : Fin 16 → ℕ := ![5, 12, 8, 4, 6, 15, 7, 11, 12, 5, 9, 0, 11, 3, 15, 14]
  let read (words : Fin 16 → ℕ) (b : Cube 4) : L := fromNat (words (finFunctionFinEquiv b))
  let mixedCoefficient (words : Fin 16 → ℕ) : L :=
    fromNat (words 0) + fromNat (words 1) + fromNat (words 2) + fromNat (words 3)
  mixedCoefficient aWords == fromNat 4 && mixedCoefficient pWords == fromNat 5 &&
    checkTailTrace [(15, 3), (15, 4), (15, 7), (15, 11)] 1 (read aWords) (read pWords)
      [[13, 4, 5, 3], [12, 7, 12, 4], [2, 15, 3, 7], [6, 14, 11, 11]] 10

def factorizedChecks : IO Unit := do
  check "cached relocation: identical messages and outputs at non-Boolean challenges" fun _ =>
    mixedTail
  check "cached relocation: zero rounds return the same packed opening without a draw" fun _ =>
    checkTailTrace (n := 0) [] (fromNat 12) (fun _ => fromNat 3) (fun _ => fromNat 4) [] 4
  checkOpening "modular opening with cached relocation: accept and reject the same checks" [7]
      (expectTamper := true) fun _ =>
    observeWide (prefixSpec := ringSwitchPSpec L 2 2)
      ((assembleWideModular true).toReduction (Oₛₒ := noOutputOracle)) Prod.fst [3, 5]

end FactorizedTail

/-! ## Opt-in runtime comparisons -/

private def mixChecksum (acc word : UInt64) : UInt64 := (acc ^^^ word) * 0x100000001b3

private def hashWords (words : List ℕ) : UInt64 :=
  words.foldl (fun acc word => mixChecksum acc (UInt64.ofNat word)) 0xcbf29ce484222325

/-- Derive the same dense Boolean factors from each index in both benchmark runs. -/
private def benchmarkTable {n : ℕ} (salt : UInt64) (b : Cube n) : L :=
  let x := UInt64.ofNat (finFunctionFinEquiv b).val * 2654435761 + salt
  let mixed := (x ^^^ (x >>> 15)) * 1597334677
  fromNat (((mixed ^^^ (mixed >>> 13)) % 16).toNat)

private def benchmarkChallenge (round : ℕ) : ℕ :=
  (![3, 4, 7, 11] : Fin 4 → ℕ) (Fin.ofNat 4 round)

open RingSwitching.Packing.ProductSumcheck in
private def relocationDigest {n : ℕ} (prover : RelocationProver n) (target : L)
    (packed : Cube n → L) (trial : ℕ) : Option UInt64 :=
  let samples := (List.range n).map fun i => (15, benchmarkChallenge (trial + i))
  let ((tr, (output, oracles), returned), script) :=
    (simulateQ challengeScript
      (prover.run (⟨(), Fin.elim0, target⟩, fun _ => fromNat 6) packed)).run
        (SampleScript.mk samples true)
  let terminal : L := tr.snd 0
  if script.finished then
    some (hashWords ((tailRoundWords tr).flatten ++
      [terminal.toNat, output.2.2.toNat, (oracles ()).toNat, (returned fun _ => 0).toNat]))
  else none

open RingSwitching.Packing.ProductSumcheck in
private def modularDigest (R : OracleProof []ₒ ((Fin 4 → L) × L) wideInputOracle
    (Cube 4 → K) wideModularWire) (trial : ℕ) : Option UInt64 :=
  let oracle := firstFamily rateTwo firstTwo false 2
  let samples := wideSamples [benchmarkChallenge trial, benchmarkChallenge (trial + 1)]
  let program := ((R.toReduction (Oₛₒ := noOutputOracle)).run (wideClaim, oracle) sourceTwo).run
  let (result, script) := (simulateQ challengeScript program).run (SampleScript.mk samples true)
  match result with
  | some ((tr, proverOutput, _), verifierOutput) =>
    let head := tr.fst.fst
    let tail := tr.fst.snd
    let columns : Cube 2 → L := head 0
    let terminal : L := tail.snd 0
    if script.finished && proverOutput.1 && verifierOutput.1 then
      some (hashWords ((List.finRange 4).map (fun j => (columns (finFunctionFinEquiv.symm j)).toNat)
        ++ (tailRoundWords tail).flatten ++ [terminal.toNat, (wideFinalScalar tr.snd).toNat]))
    else none
  | none => none

private def runBenchmark (scope backend : String) (arity trials : ℕ)
    (runTrial : ℕ → Option UInt64) : IO Unit := do
  let start ← IO.monoMsNow
  let mut checksum : UInt64 := 0
  for trial in [0:trials] do
    -- Run the pure computation inside the timed IO region.
    let some result ← IO.lazyPure (fun _ => runTrial trial)
      | throw (IO.userError s!"{scope} benchmark failed in trial {trial}")
    checksum := mixChecksum checksum result
  let stop ← IO.monoMsNow
  IO.println (s!"scope={scope} backend={backend} variables={arity} trials={trials} " ++
    s!"elapsed_ms={stop - start} checksum={checksum}")

private def parseBackend (backend : String) : IO Bool :=
  match backend with
  | "reference" => pure false
  | "cached" => pure true
  | _ => throw (IO.userError "expected backend: reference or cached")

private def parsePositive (label value : String) : IO ℕ := do
  let some n := value.toNat?
    | throw (IO.userError s!"expected positive integer for {label}")
  if n = 0 then throw (IO.userError s!"expected positive integer for {label}") else pure n

def benchRelocation (backend arityArg trials : String) : IO Unit := do
  let useCache ← parseBackend backend
  let n ← parsePositive "variables" arityArg
  let count ← parsePositive "trials" trials
  unless n ≤ 16 do throw (IO.userError "relocation benchmark supports at most 16 variables")
  let multiplier := benchmarkTable (n := n) 23
  let packed := benchmarkTable (n := n) 87
  let target ← IO.lazyPure fun _ => Fin.foldl (2 ^ n) (fun acc j =>
    let b := finFunctionFinEquiv.symm j
    acc + multiplier b * packed b) 0
  runBenchmark "relocation" backend n count
    (relocationDigest (relocationProver useCache (fun _ => multiplier)) target packed)

def benchModular (backend trials : String) : IO Unit := do
  let useCache ← parseBackend backend
  let count ← parsePositive "trials" trials
  runBenchmark "modular" backend 2 count (modularDigest (assembleWideModular useCache))

private def publicModularChecks : IO Unit := do
  check "public, reference, and cached modular openings agree" fun _ =>
    let reference := modularDigest (assembleWideModular false) 0
    reference.isSome && modularDigest (assembleWideModular true) 0 == reference &&
      modularDigest wideModular 0 == reference

end BiniusRuntime

def main : List String → IO Unit
  | [] => do
      BiniusRuntime.fieldChecks
      BiniusRuntime.packingChecks
      BiniusRuntime.encodingChecks
      BiniusRuntime.basefoldChecks
      BiniusRuntime.queryChecks
      BiniusRuntime.openingChecks
      BiniusRuntime.wideChecks
      BiniusRuntime.earlyGuardChecks
      BiniusRuntime.factorizedChecks
      BiniusRuntime.publicModularChecks
  | ["--bench-relocation", backend, arityArg, trials] =>
      BiniusRuntime.benchRelocation backend arityArg trials
  | ["--bench-modular", backend, trials] => BiniusRuntime.benchModular backend trials
  | _ => throw (IO.userError ("usage: binius-runtime " ++
      "[--bench-relocation <reference|cached> <variables> <trials> | " ++
      "--bench-modular <reference|cached> <trials>]"))
