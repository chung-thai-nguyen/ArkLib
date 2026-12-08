/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
import ArkLib.ProofSystem.RingSwitching.RoundVerifiers

/-! # Scalar challenge trees through the ring-switching verifier interface -/

open CoordinateWise.ScalarRound

example (msg : Nat) (c : Fin 2 → Nat) :
    readPre (tree2 (C := Nat) (arity := fun _ => 2) msg c) = msg := rfl
