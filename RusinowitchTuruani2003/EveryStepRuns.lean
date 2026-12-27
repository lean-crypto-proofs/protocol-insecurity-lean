/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import RusinowitchTuruani2003.Reduction2
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Tactic.DeriveFintype

/-!
# Definition 2 makes every step run, which breaks the first reduction

In Definition 2 the execution order numbers *all* the steps of the protocol, so an attack must
forge every expected message. The first reduction from 3-SAT of Section 4 needs steps that stay
unused. For a formula with one clause `ℓ_1 ∨ ℓ_2 ∨ ℓ_3` its protocol is, with
`g(x) = x` for a positive literal and `g(x) = {x}_K` for a negative one,

* `(A, 1) : ⟨x_1, ⟨x_2, x_3⟩⟩ ⇒ {⟨⟨g(x_1), ⟨g(x_2), g(x_3)⟩⟩, end⟩}_P`;
* `(B, 1) : {⟨⟨⊤, ⟨x, y⟩⟩, z⟩}_P ⇒ {z}_P` and `(B', 1) : {⟨⟨{⊥}_K, ⟨x, y⟩⟩, z⟩}_P ⇒ {z}_P`;
* `(C, 1)`, `(C', 1)`, `(D, 1)` and `(D', 1)`, the same for the second and the third component;
* `(E, 1) : {end}_P ⇒ Secret`,

and the intruder starts with `⊤` and `⊥`. The only message that `B` and `B'` can receive is the
reply of `A`, whose first component cannot be both `⊤` and `{⊥}_K`. So one of them never runs, and
Definition 2 gives no attack, although a formula with one clause is always satisfiable.

When steps may be left out, the attack that the paper describes exists.

## Main definitions

* `Protocol.IsPartialAttack`: Definition 2 for an execution of some of the steps.
* `EveryStepRuns.protocol`: the first reduction's protocol for one clause of three literals.

## Main results

* `EveryStepRuns.not_isAttack`: under Definition 2 the protocol has no attack.
* `EveryStepRuns.satisfiable`: the formula is satisfiable.
* `EveryStepRuns.exists_isPartialAttack`: an attack exists if steps can be left out.
-/

@[expose] public section

namespace RusinowitchTuruani2003

open Term

namespace Protocol

variable {N K V I : Type*}

/-- An attack that runs only the steps `e 0, …, e (n - 1)`, in this order. A step can run only
after all the smaller steps of its principal. This is not in the paper. -/
structure IsPartialAttack (P : Protocol N K V I) (inv : K → K) (S₀ : Finset (Msg N K))
    (secret : Msg N K) (σ : V → Msg N K) {n : ℕ} (e : Fin n ↪ I) : Prop where
  exists_of_lt : ∀ ι i, P.lt ι (e i) → ∃ j < i, e j = ι
  recv_mem_forge : ∀ i, (P.recv (e i)).subst σ ∈
    forge inv (↑S₀ ∪ {m | ∃ j < i, (P.send (e j)).subst σ = m})
  secret_mem_forge : secret ∈ forge inv (↑S₀ ∪ {m | ∃ j, (P.send (e j)).subst σ = m})

/-- An attack in the sense of Definition 2 is a partial attack that runs all the steps. -/
theorem IsAttack.isPartialAttack [Fintype I] {P : Protocol N K V I} {inv : K → K}
    {S₀ : Finset (Msg N K)} {secret : Msg N K} {σ : V → Msg N K} {π : P.ExecOrder}
    (h : P.IsAttack inv S₀ secret σ π) :
    P.IsPartialAttack inv S₀ secret σ π.toEquiv.symm.toEmbedding where
  exists_of_lt ι i hι := ⟨π.toEquiv ι, by simpa using π.lt_of_lt hι, by simp⟩
  recv_mem_forge i := h.recv_mem_forge i
  secret_mem_forge := by
    have := h.secret_mem_forge
    simpa [knows, ExecOrder.send] using this

end Protocol

namespace EveryStepRuns

open Protocol

/-- The steps `(B, 1)`, `(B', 1)`, `(C, 1)`, `(C', 1)`, `(D, 1)` and `(D', 1)`: the component of
the clause that the step checks, and whether the step is a primed one. -/
abbrev Reader := Fin 3 × Bool

/-- The steps `(A, 1)`, those of the readers, and `(E, 1)`. -/
inductive Step where
  | A
  | reader (u : Reader)
  | E
  deriving DecidableEq, Fintype

/-- The atoms: a principal for each step, `⊤`, `⊥`, `P`, `K`, `end` and `Secret`. -/
inductive Name where
  | principal (ι : Step)
  | top
  | bot
  | P
  | K
  | fin
  | secret
  deriving DecidableEq

/-- Every encryption is symmetric, so there are no atomic public keys. -/
abbrev Key := Empty

/-- There are no keys to invert. -/
def inv : Key → Key := id

/-- The propositional variables, and the variables `x`, `y` and `z` of each reader. -/
inductive Var where
  | prop (i : ℕ)
  | x (u : Reader)
  | y (u : Reader)
  | z (u : Reader)

/-- The intruder starts with `⊤` and `⊥`. -/
def S₀ : Finset (Msg Name Key) := {name .top, name .bot}

/-- `g(x) = x` for a positive literal and `g(x) = {x}_K` for a negative one. -/
def g {V : Type*} (s : Bool) (t : Term Name Key V) : Term Name Key V :=
  if s then t else senc t (name .K)

/-- `⟨t, ⟨x, y⟩⟩`, `⟨x, ⟨t, y⟩⟩` or `⟨x, ⟨y, t⟩⟩`: a clause with `t` as its `i`-th component. -/
def clause {V : Type*} (i : Fin 3) (t x y : Term Name Key V) : Term Name Key V :=
  match i with
  | 0 => pair t (pair x y)
  | 1 => pair x (pair t y)
  | 2 => pair x (pair y t)

/-- What a reader checks: `⊤`, or `{⊥}_K` for a primed one. -/
def checked {V : Type*} : Bool → Term Name Key V
  | false => name .top
  | true => senc (name .bot) (name .K)

/-- The clause's literals: the propositional variable and the sign of each, `true` when it is
positive. -/
abbrev Clause := Fin 3 → ℕ × Bool

/-- The clause applied to the values `x_i`. -/
def value {V : Type*} (c : Clause) (x : ℕ → Term Name Key V) : Term Name Key V :=
  pair (g (c 0).2 (x (c 0).1)) (pair (g (c 1).2 (x (c 1).1)) (g (c 2).2 (x (c 2).1)))

/-- The first reduction's protocol for the formula with the single clause `c`. Each step has its
own principal, so no steps are ordered. -/
def protocol (c : Clause) : Protocol Name Key Var Step where
  principal := .principal
  lt _ _ := False
  isStrictOrder := { irrefl := fun _ h => h, trans := fun _ _ _ h _ => h }
  principal_eq_of_lt h := h.elim
  recv
    | .A => pair (var (.prop (c 0).1)) (pair (var (.prop (c 1).1)) (var (.prop (c 2).1)))
    | .reader u =>
      senc (pair (clause u.1 (checked u.2) (var (.x u)) (var (.y u))) (var (.z u))) (name .P)
    | .E => senc (name .fin) (name .P)
  send
    | .A => senc (pair (value c fun i => var (.prop i)) (name .fin)) (name .P)
    | .reader u => senc (var (.z u)) (name .P)
    | .E => name .secret

/-- The formula with the single clause `c`. -/
def formula (c : Clause) : Reduction2.CNF where
  nvars := max (c 0).1 (max (c 1).1 (c 2).1) + 1
  nclauses := 1
  lits := [(0, c 0), (0, c 1), (0, c 2)]

/-- A formula with one clause is satisfiable. -/
theorem satisfiable (c : Clause) : (formula c).Satisfiable :=
  ⟨fun _ => (c 0).2, fun j hj => ⟨(0, c 0), by simp [formula], by simp [formula] at hj; simp [hj]⟩⟩

variable {c : Clause}

section NoAttack

variable {σ : Var → Msg Name Key} {π : (protocol c).ExecOrder}

/-- What the intruder knows after the last step: `S₀` and the replies of all steps. -/
theorem mem_final {m : Msg Name Key} (h : m ∈ knows S₀ σ π (Fintype.card Step)) :
    m = name .top ∨ m = name .bot ∨ m = name .secret ∨
      m = senc (pair ((value c fun i => var (.prop i)).subst σ) (name .fin)) (name .P) ∨
        ∃ u, m = senc (σ (.z u)) (name .P) := by
  rcases mem_knows_card.1 h with h | ⟨ι, rfl⟩
  · simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at h
    tauto
  · rcases ι with _ | u | _
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨u, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inl rfl))

/-- The intruder never learns `P`. -/
theorem not_synth_P : ¬ Synth (· ∈ knows S₀ σ π (Fintype.card Step)) (name .P) := fun h => by
  rcases mem_final h.name_mem with h | h | h | h | ⟨u, h⟩ <;> simp at h

/-- The intruder can only compose messages from what it knows: it can open nothing. -/
theorem synth_of_forge {t : Msg Name Key}
    (h : Forge inv (knows S₀ σ π (Fintype.card Step)) t) :
    Synth (· ∈ knows S₀ σ π (Fintype.card Step)) t := by
  refine h.synth_of_closed subset_rfl (fun hab => ?_) (fun {_ k} => k.elim) fun hab hb => ?_
  · rcases mem_final hab with h | h | h | h | ⟨u, h⟩ <;> simp at h
  · rcases mem_final hab with h | h | h | h | ⟨u, h⟩
    · simp at h
    · simp at h
    · simp at h
    · rw [(senc.inj h).2] at hb
      exact absurd hb not_synth_P
    · rw [(senc.inj h).2] at hb
      exact absurd hb not_synth_P

/-- What a reader receives is the reply of `A` or contains less than the reply of a reader. -/
theorem recv_reader (h : (protocol c).IsAttack inv S₀ (name .secret) σ π) (u : Reader) :
    ((clause u.1 (checked u.2) (var (.x u)) (var (.y u))).subst σ =
        (value c fun i => var (.prop i)).subst σ ∧ σ (.z u) = name .fin) ∨
      ∃ u' t, σ (.z u') = pair t (σ (.z u)) := by
  rcases (synth_of_forge (h.forge_recv (.reader u))).senc_mem_or with hm | ⟨-, hP⟩
  · rcases mem_final hm with h | h | h | h | ⟨u', h⟩
    · simp at h
    · simp at h
    · simp at h
    · exact Or.inl (pair.inj (senc.inj h).1)
    · exact Or.inr ⟨u', _, (senc.inj h).1.symm⟩
  · exact absurd hP not_synth_P

/-- Under Definition 2, which makes every step run, the first reduction's protocol for a formula
with one clause has no attack. -/
theorem not_isAttack (c : Clause) (σ : Var → Msg Name Key) (π : (protocol c).ExecOrder) :
    ¬ (protocol c).IsAttack inv S₀ (name .secret) σ π := fun h => by
  -- A reader whose `z` is deepest received the reply of `A`, so its `z` is `end`.
  obtain ⟨u₀, hu₀⟩ := Finite.exists_max fun u : Reader => (σ (.z u)).depth
  have hz : (σ (.z u₀)).depth = 0 := by
    rcases recv_reader h u₀ with ⟨-, hz⟩ | ⟨u', t, hz⟩
    · rw [hz]; rfl
    · have := hu₀ u'
      rw [hz, depth] at this
      omega
  -- So every reader received the reply of `A`.
  have hall (u : Reader) : (clause u.1 (checked u.2) (var (.x u)) (var (.y u))).subst σ =
      (value c fun i => var (.prop i)).subst σ := by
    rcases recv_reader h u with ⟨hu, -⟩ | ⟨u', t, hu⟩
    · exact hu
    · have := hu₀ u'
      rw [hz, hu, depth] at this
      omega
  -- But `B` and `B'` expect different first components.
  have hB := (hall (0, false)).trans (hall (0, true)).symm
  simp [clause, checked, subst] at hB

end NoAttack

/-- The attack that the paper describes: the intruder makes the first literal true, and only `A`,
the reader that checks this literal, and `E` run. -/
theorem exists_isPartialAttack (c : Clause) :
    ∃ (σ : Var → Msg Name Key) (e : Fin 3 ↪ Step),
      (protocol c).IsPartialAttack inv S₀ (name .secret) σ e := by
  let b : Msg Name Key := if (c 0).2 then name .top else name .bot
  let σ : Var → Msg Name Key
    | .prop _ => b
    | .x _ => g (c 1).2 b
    | .y _ => g (c 2).2 b
    | .z _ => name .fin
  let u : Reader := (0, !(c 0).2)
  have he : ∀ u : Reader, Function.Injective ![Step.A, .reader u, .E] := by decide
  let e : Fin 3 ↪ Step := ⟨![.A, .reader u, .E], he u⟩
  have hb (E : Set (Msg Name Key)) : Forge inv (↑S₀ ∪ E) b :=
    .mem (Or.inl (by cases hs : (c 0).2 <;> simp [S₀, b, hs]))
  have hg (s : Bool) (i : ℕ) : (g s (var (.prop i))).subst σ = g s b := by
    cases s <;> rfl
  have hA : ((protocol c).send .A).subst σ = ((protocol c).recv (.reader u)).subst σ := by
    have h0 : g (c 0).2 b = checked (!(c 0).2) := by
      cases hs : (c 0).2 <;> simp [g, checked, b, hs]
    have h1 : (checked (!(c 0).2) : Term Name Key Var).subst σ = checked (!(c 0).2) := by
      cases (c 0).2 <;> rfl
    simp only [protocol, value, clause, subst, hg, h0, h1, u, σ]
  refine ⟨σ, e, ⟨fun _ _ h => h.elim, fun i => ?_, ?_⟩⟩
  · rw [forge_eq]
    match i with
    | 0 => exact .pair (hb _) (.pair (hb _) (hb _))
    | 1 => exact .mem (Or.inr ⟨0, by decide, hA⟩)
    | 2 => exact .mem (Or.inr ⟨1, by decide, rfl⟩)
  · rw [forge_eq]
    exact .mem (Or.inr ⟨2, rfl⟩)

end EveryStepRuns

end RusinowitchTuruani2003
