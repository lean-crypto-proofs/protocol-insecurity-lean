/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
import RusinowitchTuruani2003
import Lean

/-! Fails if a declaration of the library depends on an axiom other than Lean's three standard
ones, for example through `sorry` or `native_decide`. -/

open Lean

#print axioms RusinowitchTuruani2003.Counterexample.not_theorem1
#print axioms RusinowitchTuruani2003.Counterexample.exists_normalAttack_lt_dagSize
#print axioms RusinowitchTuruani2003.Counterexample.isNormalAttack
#print axioms RusinowitchTuruani2003.forge_eq
#print axioms RusinowitchTuruani2003.Protocol.lemma4
#print axioms RusinowitchTuruani2003.Protocol.theorem1_corrected
#print axioms RusinowitchTuruani2003.Protocol.theorem1_of_sendsReceived
#print axioms RusinowitchTuruani2003.SecretCounterexample.not_theorem1
#print axioms RusinowitchTuruani2003.Protocol.exists_isAttack_dagSize_le
#print axioms RusinowitchTuruani2003.Reduction2.exists_isAttack_iff
#print axioms RusinowitchTuruani2003.EveryStepRuns.not_isAttack
#print axioms RusinowitchTuruani2003.EveryStepRuns.satisfiable
#print axioms RusinowitchTuruani2003.EveryStepRuns.exists_isPartialAttack


run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for i in [0:env.header.moduleNames.size] do
    if (`RusinowitchTuruani2003).isPrefixOf env.header.moduleNames[i]! then
      for c in env.header.moduleData[i]!.constNames do
        n := n + 1
        let axs ← Elab.Command.liftCoreM (collectAxioms c)
        if axs.any (!allowed.contains ·) then bad := bad.push (c, axs)
  if n == 0 then throwError "no declaration was checked"
  unless bad.isEmpty do throwError "declarations with other axioms: {bad}"
  logInfo m!"{n} declarations checked"
