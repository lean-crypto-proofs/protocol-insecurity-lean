/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import RusinowitchTuruani2003.Intruder
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Multiset.Basic

/-!
# Protocols, attacks and normal attacks

Section 1 (protocol specification) and Section 2 (Definitions 2 and 3) of the paper, and the
statement of Theorem 1 (Section 3.3).

A protocol has a finite set `I` of steps `(A, i)`. Each step belongs to a principal `A` and is a
pair `R ⇒ S` of terms: the message that `A` expects and its reply. The steps of each principal are
partially ordered, and a correct execution order is a numbering `π : I → {1, …, |I|}` of all the
steps that respects these orders. Variables are global: one variable may occur in several steps.

## Main definitions

* `Protocol N K V I`: a protocol specification with steps `I`.
* `Protocol.ExecOrder`: a correct execution order.
* `Protocol.IsAttack`: Definition 2.
* `MultisetGT`: the paper's ordering `>>` on finite multisets of natural numbers.
* `Protocol.IsNormalAttack`: Definition 3.
* `Protocol.terms`: the set `P` of Section 3.1, whose DAG size bounds the substitution.
* `Protocol.Theorem1`: the statement of Theorem 1 for one protocol.
-/

@[expose] public section

namespace RusinowitchTuruani2003

open Term

/-- A protocol specification `{(ι, R_ι ⇒ S_ι) | ι ∈ I}` (Section 1). -/
structure Protocol (N K V I : Type*) where
  /-- The principal `A` of the step `ι = (A, i)`. Principal names are atoms. -/
  principal : I → N
  /-- `lt ι ι'`: `ι = (A, i)` and `ι' = (A, j)` with `i <_{W_A} j`. -/
  lt : I → I → Prop
  /-- The order of the steps of each principal is a strict partial order. -/
  isStrictOrder : IsStrictOrder I lt
  /-- Only steps of the same principal are ordered. -/
  principal_eq_of_lt : ∀ {ι ι'}, lt ι ι' → principal ι = principal ι'
  /-- `R_ι`, the message the principal expects. -/
  recv : I → Term N K V
  /-- `S_ι`, the principal's reply. -/
  send : I → Term N K V

namespace Protocol

variable {N K V I : Type*} [Fintype I] (P : Protocol N K V I)

/-- A correct execution order: a one-to-one map `π : I → {1, …, |I|}` such that
`π(A, i) < π(A, j)` whenever `i <_{W_A} j`. Here the numbering starts at 0. -/
structure ExecOrder where
  /-- The numbering `π` of the steps. -/
  toEquiv : I ≃ Fin (Fintype.card I)
  lt_of_lt : ∀ {ι ι'}, P.lt ι ι' → toEquiv ι < toEquiv ι'

variable {P}

/-- `R_i = R_{π⁻¹(i)}`, the message expected at the `i`-th step of the execution. -/
def ExecOrder.recv (π : P.ExecOrder) (i : Fin (Fintype.card I)) : Term N K V :=
  P.recv (π.toEquiv.symm i)

/-- `S_i = S_{π⁻¹(i)}`, the reply sent at the `i`-th step of the execution. -/
def ExecOrder.send (π : P.ExecOrder) (i : Fin (Fintype.card I)) : Term N K V :=
  P.send (π.toEquiv.symm i)

/-- `S₀, S_1σ, …, S_{i-1}σ` (numbering the steps from 0, the replies of the steps before `i`):
what the intruder knows before the `i`-th step of the execution. -/
def knows (S₀ : Finset (Msg N K)) (σ : V → Msg N K) (π : P.ExecOrder) (i : ℕ) :
    Set (Msg N K) :=
  ↑S₀ ∪ {m | ∃ j : Fin (Fintype.card I), j.val < i ∧ (π.send j).subst σ = m}

variable (inv : K → K) (S₀ : Finset (Msg N K)) (secret : Msg N K)

/-- Definition 2: the ground substitution `σ` and the execution order `π` describe an attack when
every expected message `R_iσ` can be forged from `S₀, S_1σ, …, S_{i-1}σ` and `Secret` can be forged
from `S₀, S_1σ, …, S_kσ`. -/
structure IsAttack (σ : V → Msg N K) (π : P.ExecOrder) : Prop where
  recv_mem_forge : ∀ i : Fin (Fintype.card I),
    (π.recv i).subst σ ∈ forge inv (knows S₀ σ π i.val)
  secret_mem_forge : secret ∈ forge inv (knows S₀ σ π (Fintype.card I))

/-- The measure of an attack (Definition 3): the multiset `{|R_1σ|, …, |R_kσ|}`. -/
def measure [DecidableEq N] (charlie : N) (σ : V → Msg N K) (π : P.ExecOrder) : Multiset ℕ :=
  (Finset.univ : Finset (Fin (Fintype.card I))).val.map fun i => ((π.recv i).subst σ).size charlie

end Protocol

/-- The paper's ordering on finite multisets of natural numbers (Section 2): `M >> M'` when
`M ≠ M'` and, whenever `M'(x) > M(x)`, `M(y) > M'(y)` for some `y > x`. -/
def MultisetGT (M M' : Multiset ℕ) : Prop :=
  M ≠ M' ∧ ∀ x, M.count x < M'.count x → ∃ y, x < y ∧ M'.count y < M.count y

namespace Protocol

variable {N K V I : Type*} [Fintype I] {P : Protocol N K V I} [DecidableEq N]
  (inv : K → K) (charlie : N) (S₀ : Finset (Msg N K)) (secret : Msg N K)

variable (P) in
/-- Definition 3: an attack is normal when its measure is minimal, that is, no attack has a
measure that is smaller for `>>`. -/
def IsNormalAttack (σ : V → Msg N K) (π : P.ExecOrder) : Prop :=
  P.IsAttack inv S₀ secret σ π ∧
    ∀ σ' (π' : P.ExecOrder), P.IsAttack inv S₀ secret σ' π' →
      ¬ MultisetGT (measure charlie σ π) (measure charlie σ' π')

variable [DecidableEq K] [DecidableEq V]

variable (P) in
/-- The set `P = {R_j | j = 1, …, k} ∪ {S_j | j = 0, …, k}` of Section 3.3, where `S₀` stands for
the messages of the intruder's initial knowledge. -/
def terms : Finset (Term N K V) :=
  Finset.univ.image P.recv ∪ Finset.univ.image P.send ∪ S₀.image lift

variable (P) in
/-- Theorem 1 for the protocol `P`, as printed: "If `σ` is the substitution in a normal attack then
we have for all `x ∈ Var`, `|σ(x)|_DAG ≤ |P|_DAG`." -/
def Theorem1 : Prop :=
  ∀ (σ : V → Msg N K) (π : P.ExecOrder), P.IsNormalAttack inv charlie S₀ secret σ π →
    ∀ x, dagSize {σ x} ≤ dagSize (P.terms S₀)

end Protocol

end RusinowitchTuruani2003
