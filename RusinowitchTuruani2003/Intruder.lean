/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import RusinowitchTuruani2003.Term
public import Mathlib.Logic.Relation

/-!
# The intruder

Section 1 of the paper, Table 1, and Definition 1. The intruder rewrites sets of messages: a rule
`l → r` applies to `M` when `l ⊆ M`, and gives `M` with `l` replaced by `r`. Every right-hand side
of Table 1 contains its left-hand side, so the result is `M ∪ r`.

`inv : K → K` gives the inverse `K⁻¹` of each atomic key; a symmetric key is its own inverse, which
is why the decomposition of `{a}ˢ_b` asks for `b` itself.

## Main definitions

* `Rule`: the rules `L_c(t)` and `L_d(t)`, which compose and decompose `t`.
* `Step inv E L E'`: `E →_L E'`, one application of a rule of Table 1.
* `forge inv E`: Definition 1, the messages in some `E'` with `E →* E'`.
-/

@[expose] public section

namespace RusinowitchTuruani2003

open Term

variable {N K : Type*}

/-- The label of a rule of Table 1: `comp t` is `L_c(t)` and `decomp t` is `L_d(t)`. The message
`t` is the principal term of the rule. -/
inductive Rule (N K : Type*) where
  | comp : Msg N K → Rule N K
  | decomp : Msg N K → Rule N K

variable (inv : K → K)

/-- `Step inv E L E'`: `E →_L E'`, the rule `L` of Table 1 applied to `E` gives `E'`. -/
inductive Step : Set (Msg N K) → Rule N K → Set (Msg N K) → Prop
  /-- `L_c(⟨a, b⟩) : a, b → a, b, ⟨a, b⟩`. -/
  | compPair {E : Set (Msg N K)} {a b : Msg N K} :
      a ∈ E → b ∈ E → Step E (.comp (pair a b)) (insert (pair a b) E)
  /-- `L_c({a}ᵖ_K) : a, K → a, K, {a}ᵖ_K`. -/
  | compPenc {E : Set (Msg N K)} {a : Msg N K} {k : K} :
      a ∈ E → key k ∈ E → Step E (.comp (penc a k)) (insert (penc a k) E)
  /-- `L_c({a}ˢ_b) : a, b → a, b, {a}ˢ_b`. -/
  | compSenc {E : Set (Msg N K)} {a b : Msg N K} :
      a ∈ E → b ∈ E → Step E (.comp (senc a b)) (insert (senc a b) E)
  /-- `L_d(⟨a, b⟩) : ⟨a, b⟩ → a, b, ⟨a, b⟩`. -/
  | decompPair {E : Set (Msg N K)} {a b : Msg N K} :
      pair a b ∈ E → Step E (.decomp (pair a b)) (insert a (insert b E))
  /-- `L_d({a}ᵖ_K) : {a}ᵖ_K, K⁻¹ → {a}ᵖ_K, K⁻¹, a`. -/
  | decompPenc {E : Set (Msg N K)} {a : Msg N K} {k : K} :
      penc a k ∈ E → key (inv k) ∈ E → Step E (.decomp (penc a k)) (insert a E)
  /-- `L_d({a}ˢ_b) : {a}ˢ_b, b → {a}ˢ_b, b, a`. -/
  | decompSenc {E : Set (Msg N K)} {a b : Msg N K} :
      senc a b ∈ E → b ∈ E → Step E (.decomp (senc a b)) (insert a E)

/-- `E → E'`: some rule of Table 1 rewrites `E` into `E'`. -/
def Rewrites (E E' : Set (Msg N K)) : Prop :=
  ∃ L, Step inv E L E'

/-- Definition 1: `t ∈ forge(E)` when `E →* E'` for some `E'` that contains `t`. -/
def forge (E : Set (Msg N K)) : Set (Msg N K) :=
  {t | ∃ E', Relation.ReflTransGen (Rewrites inv) E E' ∧ t ∈ E'}

variable {inv}

theorem subset_forge (E : Set (Msg N K)) : E ⊆ forge inv E :=
  fun _ ht => ⟨E, .refl, ht⟩

/-- The intruder can take the first component of a pair it knows. -/
theorem fst_mem_forge {E : Set (Msg N K)} {a b : Msg N K} (h : pair a b ∈ E) : a ∈ forge inv E :=
  ⟨_, .single ⟨_, .decompPair h⟩, Set.mem_insert _ _⟩

/-- The intruder can take the second component of a pair it knows. -/
theorem snd_mem_forge {E : Set (Msg N K)} {a b : Msg N K} (h : pair a b ∈ E) : b ∈ forge inv E :=
  ⟨_, .single ⟨_, .decompPair h⟩, Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩

end RusinowitchTuruani2003
