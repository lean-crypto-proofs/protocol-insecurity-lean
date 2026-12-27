/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import RusinowitchTuruani2003.Protocol
public import Mathlib.Data.Fintype.EquivFin

/-!
# Theorem 1 fails as printed

Theorem 1 bounds the DAG size of every `σ(x)` in a normal attack by `|P|_DAG`. Its proof rests on
Lemma 4, which takes for granted that `σ(x)` first appears inside a received message `R_{N_x}σ`. A
variable that occurs only in replies breaks this: the measure of an attack, `{|R_1σ|, …, |R_kσ|}`,
does not see it, so nothing in Definition 3 keeps `σ(x)` small.

The protocol here has one step, `Init ⇒ x`, run by a principal `A`; the intruder knows `Charlie`
and `Init`. For every message `m`, the substitution `x ↦ ⟨Secret, m⟩` gives an attack, and every
attack has the same measure `{|Init|}`, so every attack is normal. Taking `m` large contradicts
Theorem 1.

The paper's informal description says that a principal builds its reply "from the previously
received messages (and initial knowledge)", but its definition of a protocol does not require it,
and the protocol below meets that definition.

## Main results

* `isNormalAttack`: for every message `m`, `x ↦ ⟨Secret, m⟩` is a normal attack.
* `exists_normalAttack_lt_dagSize`: normal attacks with `|σ(x)|_DAG` as large as wanted.
* `not_theorem1`: Theorem 1 does not hold for this protocol.
-/

@[expose] public section

namespace RusinowitchTuruani2003.Counterexample

open Term Protocol

/-- The names: the principal `A`, the intruder `Charlie`, and the messages `Init` and `Secret`. -/
inductive Name where
  | a
  | charlie
  | init
  | secret
  deriving DecidableEq

/-- There are no atomic keys. -/
abbrev Key := Empty

/-- The single variable `x`. -/
abbrev Var := Unit

/-- The protocol has a single step `(A, 1)`. -/
abbrev Step := Unit

/-- No key has an inverse to give: there are no keys. -/
def inv : Key → Key := id

/-- The protocol `{((A, 1), Init ⇒ x)}`. -/
def protocol : Protocol Name Key Var Step where
  principal _ := .a
  lt _ _ := False
  isStrictOrder := { irrefl := fun _ h => h, trans := fun _ _ _ h _ => h }
  principal_eq_of_lt h := h.elim
  recv _ := name .init
  send _ := var ()

/-- The intruder's initial knowledge `S₀ = {Charlie, Init}`. -/
def S₀ : Finset (Msg Name Key) := {name .charlie, name .init}

/-- The secret. -/
def secret : Msg Name Key := name .secret

/-- The variable `x` occurs in the protocol. -/
theorem mem_vars_send : () ∈ (protocol.send ()).vars := by
  simp [protocol, vars]

/-- The substitution `x ↦ ⟨Secret, m⟩`. -/
def σ (m : Msg Name Key) : Var → Msg Name Key := fun _ => pair secret m

/-- For every message `m` and every execution order, `x ↦ ⟨Secret, m⟩` is a normal attack. -/
theorem isNormalAttack (m : Msg Name Key) (π : protocol.ExecOrder) :
    protocol.IsNormalAttack inv .charlie S₀ secret (σ m) π := by
  refine ⟨⟨fun i => ?_, ?_⟩, fun σ' π' _ h => h.1 rfl⟩
  · exact subset_forge _ (Or.inl (by simp [S₀, ExecOrder.recv, protocol, subst]))
  · refine fst_mem_forge (b := m) (Or.inr ⟨π.toEquiv (), (π.toEquiv ()).isLt, ?_⟩)
    simp [ExecOrder.send, protocol, subst, σ]

/-- `⟨…⟨⟨Init, Init⟩, Init⟩, …, Init⟩`, a message of height `n`. -/
def tower : ℕ → Msg Name Key
  | 0 => name .init
  | n + 1 => pair (tower n) (name .init)

theorem depth_tower (n : ℕ) : (tower n).depth = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tower, depth, ih]

/-- There are normal attacks in which `σ(x)` has as many distinct subterms as wanted. -/
theorem exists_normalAttack_lt_dagSize (n : ℕ) :
    ∃ (σ : Var → Msg Name Key) (π : protocol.ExecOrder),
      protocol.IsNormalAttack inv .charlie S₀ secret σ π ∧ n < dagSize {σ ()} := by
  refine ⟨σ (tower n), ⟨Fintype.equivFin Step, fun h => h.elim⟩, isNormalAttack _ _, ?_⟩
  have := depth_lt_card_subterms (σ (tower n) ())
  simp only [σ, depth, depth_tower] at this
  rw [dagSize_singleton, σ]
  omega

/-- Theorem 1 fails: no bound on `|σ(x)|_DAG` holds for all normal attacks on `protocol`. -/
theorem not_theorem1 : ¬ protocol.Theorem1 inv .charlie S₀ secret := fun h => by
  obtain ⟨σ, π, hσ, hn⟩ := exists_normalAttack_lt_dagSize (dagSize (protocol.terms S₀))
  exact absurd (h σ π hσ ()) (Nat.not_le.2 hn)

end RusinowitchTuruani2003.Counterexample
