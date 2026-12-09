/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Legacy.OracleKnowledge
public import ArkLib.Interactive.Legacy.OracleSecurity

/-!
# FRI-Binius in the Interactive framework

The Binius protocols use no ambient oracles. Their Interactive reductions retain the original
messages, challenge sampler, oracle query interfaces, and input and output relations. The
framework's legacy bridges transfer the security bounds without re-proving the algebra or
changing the set of accepted transcripts.
-/

@[expose] public section

namespace Binius.Interaction

open Interactive Interactive.Legacy Interaction.TwoParty.Lens OracleComp OracleSpec ProtocolSpec
open scoped ENNReal NNReal

variable {n : ℕ} {pSpec : ProtocolSpec n} [∀ i, OracleInterface (pSpec.Message i)]
  {StmtIn WitIn StmtOut WitOut : Type}
  {ιIn ιOut : Type} {OStmtIn : ιIn → Type} {OStmtOut : ιOut → Type}
  [inputInterface : ∀ i, OracleInterface (OStmtIn i)]
  [outputInterface : ∀ i, OracleInterface (OStmtOut i)]

/-- The empty ambient oracle used on the legacy side of the transfer. -/
abbrev ambient : StatefulOracle unifSpec emptySpec0 := .empty

/-- The Interactive reduction, with the legacy output claim and witness unchanged. -/
def reduction
    (R : _root_.OracleReduction emptySpec0 StmtIn OStmtIn WitIn StmtOut OStmtOut WitOut pSpec) :
    Interactive.OracleReduction (oracleProtocol pSpec)
      StmtIn (family OStmtIn) WitIn StmtOut (family OStmtOut) WitOut where
  prover stmt data wit :=
    Generic.ProverStrategy.simulate (QueryImpl.empty (m := OracleComp unifSpec))
      (embedOracleProver R.prover stmt data wit)
  verifier := embedOracleVerifier R.verifier

variable [∀ i, SampleableType (pSpec.Challenge i)]

/-- Draw the original challenge at its corresponding node of the oracle protocol. -/
abbrev draw : QueryImpl (challengeSpec oracleRoles (oracleProtocol pSpec)) ProbComp :=
  oracleChallengeImpl (ProtocolSpec.challengeQueryImpl (pSpec := pSpec))

/-- The challenge oracle used in the Interactive execution and extraction games. -/
abbrev challengeOracle :
    StatefulOracle unifSpec (challengeSpec oracleRoles (oracleProtocol pSpec)) :=
  .ofStateless (draw (pSpec := pSpec))

/-- Assign each challenge node the error of its original message position. -/
abbrev nodeError (ε : pSpec.ChallengeIdx → ℝ≥0)
    (c : ChallengeNode oracleRoles (oracleProtocol pSpec)) : ℝ≥0∞ :=
  ε (oracleChallengeRound 0 n (Nat.zero_add n) c)

/-- Transfer completeness with the same input relation, output relation, and error. -/
theorem completeness
    (R : _root_.OracleReduction emptySpec0 StmtIn OStmtIn WitIn StmtOut OStmtOut WitOut pSpec)
    {relIn : Set ((StmtIn × (∀ i, OStmtIn i)) × WitIn)}
    {relOut : Set ((StmtOut × (∀ i, OStmtOut i)) × WitOut)} {ε : ℝ≥0}
    (h : R.completeness ambient.init ambient.impl relIn relOut ε) :
    (reduction R).completeness challengeOracle relIn relOut ε :=
  (oracleCompleteness_iff ambient R relIn relOut ε).mpr h

private theorem mem_support_ambient_init (s : ambient.State) : s ∈ support ambient.init := by
  cases s
  simp [ambient]

/-- Transfer round-by-round knowledge soundness with the original extraction maps. -/
theorem rbrKnowledgeSoundness
    (V : _root_.OracleVerifier emptySpec0 StmtIn OStmtIn StmtOut OStmtOut pSpec)
    {relIn : Set ((StmtIn × (∀ i, OStmtIn i)) × WitIn)}
    {relOut : Set ((StmtOut × (∀ i, OStmtOut i)) × WitOut)} {ε : pSpec.ChallengeIdx → ℝ≥0}
    (h : V.rbrKnowledgeSoundness ambient.init ambient.impl relIn relOut ε) :
    (embedOracleVerifier V).rbrKnowledgeSoundnessOfNodes
      (fun stmt w => (stmt, w) ∈ relIn) (fun _ _ out w => (out, w) ∈ relOut) draw (nodeError ε) :=
  embedOracleVerifier_rbrKnowledgeSoundness ambient.init ambient.impl V relIn relOut ε
    (fun _ _ => KnowledgeTerminalCertificate.of_support_init mem_support_ambient_init) h

/-- Transfer ordinary soundness to the Interactive game against provers with private coins. -/
theorem soundness
    (V : _root_.OracleVerifier emptySpec0 StmtIn OStmtIn StmtOut OStmtOut pSpec)
    {langIn : Set (StmtIn × (∀ i, OStmtIn i))} {langOut : Set (StmtOut × (∀ i, OStmtOut i))}
    {ε : ℝ≥0} (h : V.soundness ambient.init ambient.impl langIn langOut ε) :
    (embedOracleVerifier V).soundness challengeOracle langIn langOut ε :=
  oracleSoundness_of_legacy ambient V h

/-- Transfer ordinary knowledge soundness with the legacy output-witness decoder. -/
theorem knowledgeSoundness
    (V : _root_.OracleVerifier emptySpec0 StmtIn OStmtIn StmtOut OStmtOut pSpec)
    {relIn : Set ((StmtIn × (∀ i, OStmtIn i)) × WitIn)}
    {relOut : Set ((StmtOut × (∀ i, OStmtOut i)) × WitOut)} {ε : ℝ≥0}
    (h : V.knowledgeSoundness ambient.init ambient.impl relIn relOut ε) :
    (embedOracleVerifier V).classicalKnowledgeSoundness challengeOracle relIn relOut
      (knowledgeOutputDecoderOn (oracleProtocol pSpec)) ε :=
  oracleKnowledgeSoundness_of_legacy ambient V relIn relOut ε h

end Binius.Interaction
