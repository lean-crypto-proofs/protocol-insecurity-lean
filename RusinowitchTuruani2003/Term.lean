/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union

/-!
# Messages and terms

Section 1 of the paper. Messages are built from atoms by pairing `⟨a, b⟩`, public-key encryption
`{a}ᵖ_K`, whose key `K` is an atomic key, and symmetric encryption `{a}ˢ_b`, whose key `b` is any
message. Terms may also contain variables.

The atoms are split into the names `N` and the keys `K`: the paper's `Atoms` is `N ⊕ K` and its
`Keys` is `K`. A message is a term over the empty type of variables, so that applying a ground
substitution `σ : V → Msg N K` to a term gives a message.

## Main definitions

* `Term N K V`: terms over names `N`, keys `K` and variables `V`, and `Msg N K`, messages.
* `Term.subst`: applying a substitution, written `tσ` in the paper.
* `Term.vars`: `Var(t)`, the variables of a term.
* `Term.subterms`: `Sub(t)`, the subterms of a term, the term itself included.
* `dagSize`: `|E|_DAG`, the number of distinct subterms of a finite set of terms.
* `Term.size`: `|t|`, the tree size, in which the intruder's name has size 0.
-/

@[expose] public section

namespace RusinowitchTuruani2003

/-- Terms over names `N`, keys `K` and variables `V` (the grammar of `term`, Section 1). -/
inductive Term (N K V : Type*) where
  /-- A variable. -/
  | var : V → Term N K V
  /-- An atom that is not a key, such as the name of a principal or a nonce. -/
  | name : N → Term N K V
  /-- An atomic key. -/
  | key : K → Term N K V
  /-- The pair `⟨a, b⟩`. -/
  | pair : Term N K V → Term N K V → Term N K V
  /-- Public-key encryption `{a}ᵖ_K` of `a` with the atomic key `K`. -/
  | penc : Term N K V → K → Term N K V
  /-- Symmetric encryption `{a}ˢ_b` of `a` with the key `b`, which can be any term. -/
  | senc : Term N K V → Term N K V → Term N K V
  deriving DecidableEq

/-- Messages: terms without variables (the grammar of `msg`, Section 1). -/
abbrev Msg (N K : Type*) := Term N K Empty

namespace Term

variable {N K V W : Type*}

/-- Applying the substitution `σ` to a term, `tσ` in the paper. -/
def subst (σ : V → Term N K W) : Term N K V → Term N K W
  | var x => σ x
  | name a => name a
  | key k => key k
  | pair a b => pair (a.subst σ) (b.subst σ)
  | penc a k => penc (a.subst σ) k
  | senc a b => senc (a.subst σ) (b.subst σ)

/-- A message seen as a term with variables in `V`. -/
def lift (m : Msg N K) : Term N K V := m.subst Empty.elim

section Finite

variable [DecidableEq N] [DecidableEq K] [DecidableEq V]

/-- `Var(t)`, the variables that occur in `t`. -/
def vars : Term N K V → Finset V
  | var x => {x}
  | name _ => ∅
  | key _ => ∅
  | pair a b => a.vars ∪ b.vars
  | penc a _ => a.vars
  | senc a b => a.vars ∪ b.vars

/-- `Sub(t)`, the subterms of `t`, `t` itself included. The key of `{a}ᵖ_K` is a subterm of it, as
in the paper's DAG representation, which has an edge from `{a}ᵖ_K` to `K`. -/
def subterms : Term N K V → Finset (Term N K V)
  | var x => {var x}
  | name a => {name a}
  | key k => {key k}
  | pair a b => insert (pair a b) (a.subterms ∪ b.subterms)
  | penc a k => insert (penc a k) (a.subterms ∪ {key k})
  | senc a b => insert (senc a b) (a.subterms ∪ b.subterms)

@[simp] theorem mem_subterms_self (t : Term N K V) : t ∈ t.subterms := by
  cases t <;> simp [subterms]

theorem subterms_subset {s t : Term N K V} (h : s ∈ t.subterms) : s.subterms ⊆ t.subterms := by
  induction t with
  | var => simp_all [subterms]
  | name => simp_all [subterms]
  | key => simp_all [subterms]
  | pair a b iha ihb =>
    simp only [subterms, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · rfl
    · exact (iha h).trans fun x hx => by simp [subterms, hx]
    · exact (ihb h).trans fun x hx => by simp [subterms, hx]
  | penc a k iha =>
    simp only [subterms, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at h
    rcases h with rfl | h | rfl
    · rfl
    · exact (iha h).trans fun x hx => by simp [subterms, hx]
    · simp [subterms]
  | senc a b iha ihb =>
    simp only [subterms, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · rfl
    · exact (iha h).trans fun x hx => by simp [subterms, hx]
    · exact (ihb h).trans fun x hx => by simp [subterms, hx]

end Finite

/-- The immediate arguments of a composed term; an atom or a variable has none. -/
def args : Term N K V → List (Term N K V)
  | pair a b => [a, b]
  | penc a k => [a, key k]
  | senc a b => [a, b]
  | _ => []

/-- The height of a term, used here only to count distinct subterms. -/
def depth : Term N K V → ℕ
  | pair a b => max a.depth b.depth + 1
  | penc a _ => a.depth + 1
  | senc a b => max a.depth b.depth + 1
  | _ => 0

section Finite

variable [DecidableEq N] [DecidableEq K] [DecidableEq V]

theorem depth_le_of_mem_subterms {s t : Term N K V} (h : s ∈ t.subterms) : s.depth ≤ t.depth := by
  induction t with
  | var => simp_all [subterms]
  | name => simp_all [subterms]
  | key => simp_all [subterms]
  | pair a b iha ihb =>
    simp only [subterms, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · rfl
    · exact (iha h).trans (by simp [depth]; omega)
    · exact (ihb h).trans (by simp [depth]; omega)
  | penc a k iha =>
    simp only [subterms, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at h
    rcases h with rfl | h | rfl
    · rfl
    · exact (iha h).trans (by simp [depth])
    · simp [depth]
  | senc a b iha ihb =>
    simp only [subterms, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · rfl
    · exact (iha h).trans (by simp [depth]; omega)
    · exact (ihb h).trans (by simp [depth]; omega)

/-- A term of height `d` has at least `d + 1` distinct subterms: those along a longest branch. -/
theorem depth_lt_card_subterms (t : Term N K V) : t.depth < t.subterms.card := by
  induction t with
  | var => simp [depth, subterms]
  | name => simp [depth, subterms]
  | key => simp [depth, subterms]
  | pair a b iha ihb =>
    have hn : pair a b ∉ a.subterms ∪ b.subterms := fun h => by
      rcases Finset.mem_union.1 h with h | h <;>
        · have := depth_le_of_mem_subterms h; simp [depth] at this; omega
    have ha := Finset.card_le_card (Finset.subset_union_left (s₂ := b.subterms) (s₁ := a.subterms))
    have hb := Finset.card_le_card (Finset.subset_union_right (s₂ := b.subterms) (s₁ := a.subterms))
    simp only [subterms, Finset.card_insert_of_notMem hn, depth]
    omega
  | penc a k iha =>
    have hn : penc a k ∉ a.subterms ∪ {key k} := fun h => by
      rcases Finset.mem_union.1 h with h | h
      · have := depth_le_of_mem_subterms h; simp [depth] at this; omega
      · simp at h
    have ha := Finset.card_le_card (Finset.subset_union_left (s₂ := {key k}) (s₁ := a.subterms))
    simp only [subterms, Finset.card_insert_of_notMem hn, depth]
    omega
  | senc a b iha ihb =>
    have hn : senc a b ∉ a.subterms ∪ b.subterms := fun h => by
      rcases Finset.mem_union.1 h with h | h <;>
        · have := depth_le_of_mem_subterms h; simp [depth] at this; omega
    have ha := Finset.card_le_card (Finset.subset_union_left (s₂ := b.subterms) (s₁ := a.subterms))
    have hb := Finset.card_le_card (Finset.subset_union_right (s₂ := b.subterms) (s₁ := a.subterms))
    simp only [subterms, Finset.card_insert_of_notMem hn, depth]
    omega

end Finite

/-- `|t|`, the size of a message (Section 2): every atom has size 1, except the intruder's name
`charlie`, which has size 0, and `|⟨a, b⟩| = |{a}_b| = |a| + |b| + 1`. -/
def size [DecidableEq N] (charlie : N) : Msg N K → ℕ
  | var x => nomatch x
  | name a => if a = charlie then 0 else 1
  | key _ => 1
  | pair a b => a.size charlie + b.size charlie + 1
  | penc a _ => a.size charlie + 1 + 1
  | senc a b => a.size charlie + b.size charlie + 1

end Term

/-- `|E|_DAG`, the DAG size of a finite set of terms: the number of its distinct subterms
(Section 3.1). -/
def dagSize {N K V : Type*} [DecidableEq N] [DecidableEq K] [DecidableEq V]
    (E : Finset (Term N K V)) : ℕ :=
  (E.biUnion Term.subterms).card

theorem dagSize_singleton {N K V : Type*} [DecidableEq N] [DecidableEq K] [DecidableEq V]
    (t : Term N K V) : dagSize {t} = t.subterms.card := by
  simp [dagSize]

end RusinowitchTuruani2003
