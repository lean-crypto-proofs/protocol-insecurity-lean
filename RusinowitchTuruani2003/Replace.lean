/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import RusinowitchTuruani2003.Closure

/-!
# Subterms of instances, and replacing a subterm

Tools for the proof of Lemma 4. `replace u c m` replaces every occurrence of the composed message
`u` in `m` by `c`; the paper writes `mδ` for it, with `c = Charlie`.

## Main results

* `mem_subterms_subst`: a subterm of `tσ` comes from a non-variable subterm of `t`, or lies inside
  some `σ(y)` with `y ∈ Var(t)`.
* `replace_subst`: `(tσ)δ = t(σδ)` when no non-variable subterm of `t` is mapped to `u`.
* `Forge.replace`: if the arguments of `u` and `c` can be forged after the replacement, then so can
  the replacement of anything forged before it. This is the core of the proof of Lemma 4.
-/

@[expose] public section

namespace RusinowitchTuruani2003

open Term

namespace Term

variable {N K V : Type*}

/-- `t` is a variable. -/
def IsVar : Term N K V → Prop
  | var _ => True
  | _ => False

section Subst

variable [DecidableEq N] [DecidableEq K] [DecidableEq V] {W : Type*} [DecidableEq W]

theorem mem_subterms_subst {σ : V → Term N K W} {s : Term N K W} {t : Term N K V}
    (h : s ∈ (t.subst σ).subterms) :
    (∃ t' ∈ t.subterms, ¬ t'.IsVar ∧ t'.subst σ = s) ∨ ∃ y ∈ t.vars, s ∈ (σ y).subterms := by
  induction t with
  | var y => exact Or.inr ⟨y, by simp [vars], h⟩
  | name a =>
    simp only [subst, subterms, Finset.mem_singleton] at h
    exact Or.inl ⟨name a, by simp [subterms], id, by simp [subst, h]⟩
  | key k =>
    simp only [subst, subterms, Finset.mem_singleton] at h
    exact Or.inl ⟨key k, by simp [subterms], id, by simp [subst, h]⟩
  | pair a b iha ihb =>
    simp only [subst, subterms, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Or.inl ⟨pair a b, by simp, id, rfl⟩
    · rcases iha h with ⟨t', ht', hv, he⟩ | ⟨y, hy, hs⟩
      · exact Or.inl ⟨t', by simp [subterms, ht'], hv, he⟩
      · exact Or.inr ⟨y, by simp [vars, hy], hs⟩
    · rcases ihb h with ⟨t', ht', hv, he⟩ | ⟨y, hy, hs⟩
      · exact Or.inl ⟨t', by simp [subterms, ht'], hv, he⟩
      · exact Or.inr ⟨y, by simp [vars, hy], hs⟩
  | penc a k iha =>
    simp only [subst, subterms, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at h
    rcases h with rfl | h | rfl
    · exact Or.inl ⟨penc a k, by simp, id, rfl⟩
    · rcases iha h with ⟨t', ht', hv, he⟩ | ⟨y, hy, hs⟩
      · exact Or.inl ⟨t', by simp [subterms, ht'], hv, he⟩
      · exact Or.inr ⟨y, by simp [vars, hy], hs⟩
    · exact Or.inl ⟨key k, by simp [subterms], id, rfl⟩
  | senc a b iha ihb =>
    simp only [subst, subterms, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Or.inl ⟨senc a b, by simp, id, rfl⟩
    · rcases iha h with ⟨t', ht', hv, he⟩ | ⟨y, hy, hs⟩
      · exact Or.inl ⟨t', by simp [subterms, ht'], hv, he⟩
      · exact Or.inr ⟨y, by simp [vars, hy], hs⟩
    · rcases ihb h with ⟨t', ht', hv, he⟩ | ⟨y, hy, hs⟩
      · exact Or.inl ⟨t', by simp [subterms, ht'], hv, he⟩
      · exact Or.inr ⟨y, by simp [vars, hy], hs⟩

theorem subst_mem_subterms_subst {σ : V → Term N K W} {s t : Term N K V} (h : s ∈ t.subterms) :
    s.subst σ ∈ (t.subst σ).subterms := by
  induction t with
  | var => simp_all [subterms]
  | name => simp_all [subterms]
  | key => simp_all [subterms]
  | pair a b iha ihb =>
    simp only [subterms, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · simp
    · simp [subst, subterms, iha h]
    · simp [subst, subterms, ihb h]
  | penc a k iha =>
    simp only [subterms, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at h
    rcases h with rfl | h | rfl
    · simp
    · simp [subst, subterms, iha h]
    · simp [subst, subterms]
  | senc a b iha ihb =>
    simp only [subterms, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · simp
    · simp [subst, subterms, iha h]
    · simp [subst, subterms, ihb h]

theorem mem_subterms_subst_of_mem_vars {σ : V → Term N K W} {y : V} {t : Term N K V}
    (h : y ∈ t.vars) : σ y ∈ (t.subst σ).subterms := by
  have : var y ∈ t.subterms := by
    induction t with
    | var => simp_all [vars, subterms]
    | name => simp [vars] at h
    | key => simp [vars] at h
    | pair a b iha ihb =>
      simp only [vars, Finset.mem_union] at h
      rcases h with h | h <;> simp [subterms, iha, ihb, h]
    | penc a k iha => simp only [vars] at h; simp [subterms, iha h]
    | senc a b iha ihb =>
      simp only [vars, Finset.mem_union] at h
      rcases h with h | h <;> simp [subterms, iha, ihb, h]
  exact subst_mem_subterms_subst (σ := σ) this

theorem vars_subset_of_mem_subterms {s t : Term N K V} (h : s ∈ t.subterms) :
    s.vars ⊆ t.vars := by
  induction t with
  | var => simp_all [subterms]
  | name => simp_all [subterms]
  | key => simp_all [subterms]
  | pair a b iha ihb =>
    simp only [subterms, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · rfl
    · exact (iha h).trans (by simp [vars])
    · exact (ihb h).trans (by simp [vars])
  | penc a k iha =>
    simp only [subterms, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at h
    rcases h with rfl | h | rfl
    · rfl
    · exact iha h
    · simp [vars]
  | senc a b iha ihb =>
    simp only [subterms, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · rfl
    · exact (iha h).trans (by simp [vars])
    · exact (ihb h).trans (by simp [vars])

end Subst

theorem depth_lt_of_mem_args {s t : Term N K V} (h : s ∈ t.args) : s.depth < t.depth := by
  cases t with
  | pair a b =>
    simp only [args, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp only [depth] <;> omega
  | penc a k =>
    simp only [args, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [depth]
  | senc a b =>
    simp only [args, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp only [depth] <;> omega
  | _ => simp [args] at h

theorem not_mem_subterms_of_mem_args [DecidableEq N] [DecidableEq K] [DecidableEq V]
    {s t : Term N K V} (h : s ∈ t.args) : t ∉ s.subterms := fun h' =>
  absurd (depth_le_of_mem_subterms h') (Nat.not_le.2 (depth_lt_of_mem_args h))

variable [DecidableEq N] [DecidableEq K]

/-- `replace u c m`, written `mδ` in the proof of Lemma 4: every occurrence of `u` in `m` is
replaced by `c`. The key of a public-key encryption is left alone, which makes no difference when
`u` is composed, the only case used. -/
def replace (u c : Msg N K) : Msg N K → Msg N K
  | name a => if name a = u then c else name a
  | key k => if key k = u then c else key k
  | pair a b => if pair a b = u then c else pair (replace u c a) (replace u c b)
  | penc a k => if penc a k = u then c else penc (replace u c a) k
  | senc a b => if senc a b = u then c else senc (replace u c a) (replace u c b)

variable {u c : Msg N K}

theorem replace_self : replace u c u = c := by
  cases u with
  | var x => exact nomatch x
  | _ => simp [replace]

theorem replace_of_not_mem_subterms {m : Msg N K} (h : u ∉ m.subterms) : replace u c m = m := by
  induction m with
  | var x => exact nomatch x
  | name a =>
    have : name a ≠ u := fun e => h (by simp [subterms, e])
    simp [replace, this]
  | key k =>
    have : key k ≠ u := fun e => h (by simp [subterms, e])
    simp [replace, this]
  | pair a b iha ihb =>
    simp only [subterms, Finset.mem_insert, Finset.mem_union, not_or] at h
    simp [replace, Ne.symm h.1, iha h.2.1, ihb h.2.2]
  | penc a k iha =>
    simp only [subterms, Finset.mem_insert, Finset.mem_union, not_or] at h
    simp [replace, Ne.symm h.1, iha h.2.1]
  | senc a b iha ihb =>
    simp only [subterms, Finset.mem_insert, Finset.mem_union, not_or] at h
    simp [replace, Ne.symm h.1, iha h.2.1, ihb h.2.2]

theorem replace_key (hu : u.args ≠ []) (k : K) : replace u c (key k) = key k := by
  have : key k ≠ u := by rintro rfl; simp [args] at hu
  simp [replace, this]

theorem replace_name (hu : u.args ≠ []) (a : N) : replace u c (name a) = name a := by
  have : name a ≠ u := by rintro rfl; simp [args] at hu
  simp [replace, this]

/-- `(tσ)δ = t(σδ)` when no non-variable subterm of `t` is mapped to `u` by `σ`. -/
theorem replace_subst {V : Type*} [DecidableEq V] {σ : V → Msg N K} {t : Term N K V}
    (h : ∀ t' ∈ t.subterms, ¬ t'.IsVar → t'.subst σ ≠ u) :
    replace u c (t.subst σ) = t.subst (fun y => replace u c (σ y)) := by
  induction t with
  | var y => rfl
  | name a =>
    have : name a ≠ u := h (name a) (by simp) id
    simp [subst, replace, this]
  | key k =>
    have : key k ≠ u := h (key k) (by simp) id
    simp [subst, replace, this]
  | pair a b iha ihb =>
    have := h (pair a b) (by simp) id
    simp only [subst] at this
    simp only [subst, replace, this, ite_false]
    rw [iha fun t' ht' => h t' (by simp [subterms, ht']),
      ihb fun t' ht' => h t' (by simp [subterms, ht'])]
  | penc a k iha =>
    have := h (penc a k) (by simp) id
    simp only [subst] at this
    simp only [subst, replace, this, ite_false]
    rw [iha fun t' ht' => h t' (by simp [subterms, ht'])]
  | senc a b iha ihb =>
    have := h (senc a b) (by simp) id
    simp only [subst] at this
    simp only [subst, replace, this, ite_false]
    rw [iha fun t' ht' => h t' (by simp [subterms, ht']),
      ihb fun t' ht' => h t' (by simp [subterms, ht'])]

variable (charlie : N)

theorem size_replace_le (hc : c.size charlie ≤ u.size charlie) (m : Msg N K) :
    (replace u c m).size charlie ≤ m.size charlie := by
  induction m with
  | var x => exact nomatch x
  | name a =>
    by_cases h : name a = u
    · simpa [replace, h] using hc
    · simp [replace, h]
  | key k =>
    by_cases h : key k = u
    · simpa [replace, h] using hc
    · simp [replace, h]
  | pair a b iha ihb =>
    by_cases h : pair a b = u
    · simpa [replace, h] using hc
    · simp only [replace, h, ite_false, size]; omega
  | penc a k iha =>
    by_cases h : penc a k = u
    · simpa [replace, h] using hc
    · simp only [replace, h, ite_false, size]; omega
  | senc a b iha ihb =>
    by_cases h : senc a b = u
    · simpa [replace, h] using hc
    · simp only [replace, h, ite_false, size]; omega

theorem size_replace_lt (hu : u.args ≠ []) (hc : c.size charlie < u.size charlie) {m : Msg N K}
    (hm : u ∈ m.subterms) : (replace u c m).size charlie < m.size charlie := by
  have hle := size_replace_le charlie hc.le
  induction m with
  | var x => exact nomatch x
  | name a =>
    simp only [subterms, Finset.mem_singleton] at hm
    subst hm; simp [args] at hu
  | key k =>
    simp only [subterms, Finset.mem_singleton] at hm
    subst hm; simp [args] at hu
  | pair a b iha ihb =>
    by_cases h : pair a b = u
    · simpa [replace, h] using hc
    simp only [subterms, Finset.mem_insert, Finset.mem_union] at hm
    have := hle a; have := hle b
    simp only [replace, h, ite_false, size]
    rcases hm with hm | hm | hm
    · exact absurd hm.symm h
    · have := iha hm; omega
    · have := ihb hm; omega
  | penc a k iha =>
    by_cases h : penc a k = u
    · simpa [replace, h] using hc
    simp only [subterms, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hm
    simp only [replace, h, ite_false, size]
    rcases hm with hm | hm | hm
    · exact absurd hm.symm h
    · have := iha hm; omega
    · subst hm; simp [args] at hu
  | senc a b iha ihb =>
    by_cases h : senc a b = u
    · simpa [replace, h] using hc
    simp only [subterms, Finset.mem_insert, Finset.mem_union] at hm
    have := hle a; have := hle b
    simp only [replace, h, ite_false, size]
    rcases hm with hm | hm | hm
    · exact absurd hm.symm h
    · have := iha hm; omega
    · have := ihb hm; omega

end Term

open Term

variable {N K : Type*} [DecidableEq N] [DecidableEq K] {inv : K → K}

/-- If the arguments of the composed message `u`, and `c`, can be forged from `E` after replacing
`u` by `c`, then replacing `u` by `c` in anything forged from `E` gives something forged from the
replaced set. The derivation never needs to decompose `u` itself, because its arguments are at
hand. -/
theorem Forge.replace {E : Set (Msg N K)} {u c : Msg N K} (hu : u.args ≠ [])
    (hc : Forge inv (Term.replace u c '' E) c)
    (hargs : ∀ s ∈ u.args, Forge inv (Term.replace u c '' E) s)
    {t : Msg N K} (h : Forge inv E t) : Forge inv (Term.replace u c '' E) (Term.replace u c t) := by
  have hpart {s : Msg N K} (hs : s ∈ u.args) :
      Forge inv (Term.replace u c '' E) (Term.replace u c s) := by
    rw [replace_of_not_mem_subterms (not_mem_subterms_of_mem_args hs)]
    exact hargs s hs
  induction h with
  | mem h => exact .mem ⟨_, h, rfl⟩
  | @pair a b _ _ iha ihb =>
    by_cases hp : Term.pair a b = u
    · simpa [Term.replace, hp] using hc
    · simpa [Term.replace, hp] using Forge.pair iha ihb
  | @penc a k _ _ iha ihb =>
    by_cases hp : Term.penc a k = u
    · simpa [Term.replace, hp] using hc
    · rw [replace_key hu] at ihb
      simpa [Term.replace, hp] using Forge.penc iha ihb
  | @senc a b _ _ iha ihb =>
    by_cases hp : Term.senc a b = u
    · simpa [Term.replace, hp] using hc
    · simpa [Term.replace, hp] using Forge.senc iha ihb
  | @fst a b _ ih =>
    by_cases hp : Term.pair a b = u
    · exact hpart (by simp [← hp, args])
    · simp only [Term.replace, hp, ite_false] at ih
      exact .fst ih
  | @snd a b _ ih =>
    by_cases hp : Term.pair a b = u
    · exact hpart (by simp [← hp, args])
    · simp only [Term.replace, hp, ite_false] at ih
      exact .snd ih
  | @pdec a k _ _ iha ihb =>
    by_cases hp : Term.penc a k = u
    · exact hpart (by simp [← hp, args])
    · simp only [Term.replace, hp, ite_false] at iha
      rw [replace_key hu] at ihb
      exact .pdec iha ihb
  | @sdec a b _ _ iha ihb =>
    by_cases hp : Term.senc a b = u
    · exact hpart (by simp [← hp, args])
    · simp only [Term.replace, hp, ite_false] at iha
      exact .sdec iha ihb

end RusinowitchTuruani2003
