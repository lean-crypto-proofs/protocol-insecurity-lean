/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import RusinowitchTuruani2003.Protocol
public import RusinowitchTuruani2003.Replace
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Lemma 4 and Theorem 1, corrected

Lemma 4 and Theorem 1 of Section 3.3, with the two hypotheses their proofs need:

* every variable of a reply `S_i` occurs in some received message `R_j` with `j ≤ i`
  (`ExecOrder.SendsReceived`), and
* the secret is counted among the terms of the protocol (`termsSecret`).

The proof of Lemma 4 follows the paper, except that the smaller attack replaces `σ(x)` by `Charlie`
inside every `σ(y)` (`y ↦ σ(y)δ`), not only at `x`. The paper's proof of Theorem 1 then builds a
sequence of sets `E_p`; here the same bound comes from showing that every subterm of `σ(x)` is an
instance `tσ` of a non-variable subterm `t` of the protocol.

## Main results

* `multisetGT_map_of_le`: lowering some entries of a multiset makes it smaller for `>>`.
* `lemma4`: Lemma 4, corrected.
* `theorem1_corrected`: Theorem 1, corrected: `|σ(x)|_DAG ≤ |P, Secret|_DAG`.
* `theorem1_of_sendsReceived`: the same for protocols whose principals reply only with variables
  they have received.
-/

@[expose] public section

namespace RusinowitchTuruani2003

open Term

/-- If `g ≤ f` everywhere and `g < f` somewhere, then `{f(i)} >> {g(i)}`. -/
theorem multisetGT_map_of_le {ι : Type*} [Fintype ι] {f g : ι → ℕ} (hle : ∀ i, g i ≤ f i)
    (hlt : ∃ i, g i < f i) :
    MultisetGT (Finset.univ.val.map f) (Finset.univ.val.map g) := by
  classical
  have count_eq (h : ι → ℕ) (x : ℕ) :
      (Finset.univ.val.map h).count x = (Finset.univ.filter fun i => x = h i).card := by
    rw [Multiset.count_map]; rfl
  have split (h : ι → ℕ) (m : ℕ) : (Finset.univ.filter fun i => m ≤ h i).card =
      (Finset.univ.filter fun i => m + 1 ≤ h i).card +
        (Finset.univ.filter fun i => m = h i).card := by
    simp only [Finset.card_filter]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> omega
  refine ⟨fun heq => ?_, fun x hx => ?_⟩
  · obtain ⟨i, hi⟩ := hlt
    have hsum : ∑ i, g i < ∑ i, f i := Finset.sum_lt_sum (fun i _ => hle i) ⟨i, by simp, hi⟩
    have : ∑ i, f i = ∑ i, g i := congrArg Multiset.sum heq
    omega
  · by_contra hcon
    push Not at hcon
    simp only [count_eq] at hx hcon
    set B := ∑ i, f i + 1
    have hB (i : ι) : f i < B := Nat.lt_succ_of_le (Finset.single_le_sum (fun _ _ => by omega)
      (Finset.mem_univ i))
    have key : ∀ n m, x < m → B ≤ m + n → (Finset.univ.filter fun i => m ≤ f i).card ≤
        (Finset.univ.filter fun i => m ≤ g i).card := by
      intro n
      induction n with
      | zero =>
        intro m _ hm
        have : (Finset.univ.filter fun i => m ≤ f i) = ∅ :=
          Finset.filter_eq_empty_iff.2 fun i _ => by have := hB i; omega
        simp [this]
      | succ n ih =>
        intro m hxm hm
        rw [split f m, split g m]
        have := ih (m + 1) (by omega) (by omega)
        have := hcon m hxm
        omega
    have hgf : (Finset.univ.filter fun i => x ≤ g i).card ≤
        (Finset.univ.filter fun i => x ≤ f i).card :=
      Finset.card_le_card fun i hi => by
        simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.trans (hle i)⟩
    rw [split f x, split g x] at hgf
    have := key B (x + 1) (by omega) (by omega)
    omega

namespace Term

variable {N K V : Type*}

theorem subst_lift (m : Msg N K) (σ : V → Msg N K) : (lift m : Term N K V).subst σ = m := by
  induction m with
  | var x => exact nomatch x
  | name => rfl
  | key => rfl
  | pair a b iha ihb =>
    change pair ((lift a : Term N K V).subst σ) ((lift b : Term N K V).subst σ) = _
    rw [iha, ihb]
  | penc a k iha =>
    change penc ((lift a : Term N K V).subst σ) k = _
    rw [iha]
  | senc a b iha ihb =>
    change senc ((lift a : Term N K V).subst σ) ((lift b : Term N K V).subst σ) = _
    rw [iha, ihb]

theorem not_isVar_lift (m : Msg N K) : ¬ (lift m : Term N K V).IsVar := by
  cases m with
  | var x => exact nomatch x
  | _ => exact id

theorem vars_lift [DecidableEq V] (m : Msg N K) : (lift m : Term N K V).vars = ∅ := by
  induction m with
  | var x => exact nomatch x
  | name => rfl
  | key => rfl
  | pair a b iha ihb =>
    change (lift a : Term N K V).vars ∪ (lift b : Term N K V).vars = ∅
    rw [iha, ihb, Finset.empty_union]
  | penc a k iha => exact iha
  | senc a b iha ihb =>
    change (lift a : Term N K V).vars ∪ (lift b : Term N K V).vars = ∅
    rw [iha, ihb, Finset.empty_union]

theorem size_pos_of_args_ne_nil [DecidableEq N] {K : Type*} (charlie : N) {u : Msg N K}
    (hu : u.args ≠ []) : 0 < u.size charlie := by
  cases u with
  | var x => exact nomatch x
  | name => simp [args] at hu
  | key => simp [args] at hu
  | pair => simp [size]
  | penc => simp [size]
  | senc => simp [size]

theorem depth_lt_of_mem_vars [DecidableEq V] {W : Type*} {σ : V → Term N K W} {t : Term N K V}
    (ht : ¬ t.IsVar) {y : V} (hy : y ∈ t.vars) : (σ y).depth < (t.subst σ).depth := by
  classical
  have hle {s : Term N K V} (h : y ∈ s.vars) : (σ y).depth ≤ (s.subst σ).depth :=
    depth_le_of_mem_subterms (mem_subterms_subst_of_mem_vars h)
  cases t with
  | var => exact absurd trivial ht
  | name => simp [vars] at hy
  | key => simp [vars] at hy
  | pair a b =>
    simp only [vars, Finset.mem_union] at hy
    simp only [subst, depth]
    rcases hy with hy | hy <;> have := hle hy <;> omega
  | penc a k =>
    have := hle (s := a) hy
    simp only [subst, depth]; omega
  | senc a b =>
    simp only [vars, Finset.mem_union] at hy
    simp only [subst, depth]
    rcases hy with hy | hy <;> have := hle hy <;> omega

end Term

namespace Protocol

variable {N K V I : Type*} [Fintype I] [DecidableEq N] [DecidableEq K] [DecidableEq V]
  {P : Protocol N K V I} {inv : K → K} {charlie : N} {S₀ : Finset (Msg N K)}
  {secret : Msg N K}

variable (P) in
/-- The variables that occur in the protocol. -/
def vars : Finset V :=
  Finset.univ.biUnion fun ι => (P.recv ι).vars ∪ (P.send ι).vars

variable (P) in
/-- The set `P` of Section 3.3 with the secret added: `{R_j} ∪ {S_j | j = 0, …, k} ∪ {Secret}`. -/
def termsSecret (S₀ : Finset (Msg N K)) (secret : Msg N K) : Finset (Term N K V) :=
  insert (lift secret) (P.terms S₀)

/-- In the execution order `π`, every variable of a reply occurs in a message received at the same
step or before. -/
def ExecOrder.SendsReceived (π : P.ExecOrder) : Prop :=
  ∀ i, ∀ y ∈ (π.send i).vars, ∃ j ≤ i, y ∈ (π.recv j).vars

variable (P) in
/-- Every variable of a reply `S_ι` occurs in a message that the protocol receives at the same step
or at an earlier step of the same principal. -/
def SendsReceived : Prop :=
  ∀ ι, ∀ y ∈ (P.send ι).vars, ∃ ι', y ∈ (P.recv ι').vars ∧ (ι' = ι ∨ P.lt ι' ι)

omit [DecidableEq N] [DecidableEq K] in
theorem ExecOrder.sendsReceived (h : P.SendsReceived) (π : P.ExecOrder) : π.SendsReceived := by
  intro i y hy
  obtain ⟨ι', hy', h'⟩ := h _ y hy
  refine ⟨π.toEquiv ι', ?_, by simpa [ExecOrder.recv] using hy'⟩
  rcases h' with rfl | h'
  · simp
  · simpa using (π.lt_of_lt h').le

omit [DecidableEq N] [DecidableEq K] [DecidableEq V] in
theorem knows_mono {σ : V → Msg N K} {π : P.ExecOrder} {i i' : ℕ} (h : i ≤ i') :
    knows S₀ σ π i ⊆ knows S₀ σ π i' := by
  rintro m (hm | ⟨j, hj, rfl⟩)
  · exact Or.inl hm
  · exact Or.inr ⟨j, by omega, rfl⟩

/-- Lemma 4, corrected: in a normal attack, every `σ(x)` is an instance `tσ` of a non-variable
subterm `t` of the protocol or the secret. The hypotheses that `Charlie ∈ S₀` is made in the paper
too. -/
theorem lemma4 (hcharlie : name charlie ∈ S₀) {σ : V → Msg N K} {π : P.ExecOrder}
    (hπ : π.SendsReceived) (hσ : P.IsNormalAttack inv charlie S₀ secret σ π) {x : V}
    (hx : x ∈ P.vars) :
    ∃ t ∈ (P.termsSecret S₀ secret).biUnion subterms, ¬ t.IsVar ∧ t.subst σ = σ x := by
  classical
  by_contra hno
  push Not at hno
  set u := σ x
  have hR (ι : I) : ∀ t' ∈ (P.recv ι).subterms, ¬ t'.IsVar → t'.subst σ ≠ u := fun t' ht' =>
    hno t' (Finset.mem_biUnion.2 ⟨P.recv ι, by simp [termsSecret, terms], ht'⟩)
  have hS (ι : I) : ∀ t' ∈ (P.send ι).subterms, ¬ t'.IsVar → t'.subst σ ≠ u := fun t' ht' =>
    hno t' (Finset.mem_biUnion.2 ⟨P.send ι, by simp [termsSecret, terms], ht'⟩)
  have hS₀ : ∀ m ∈ S₀, u ∉ m.subterms := fun m hm hu =>
    hno (lift u) (Finset.mem_biUnion.2 ⟨lift m,
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm)),
      subst_mem_subterms_subst hu⟩) (not_isVar_lift u) (subst_lift u σ)
  have hsec : u ∉ secret.subterms := fun hu =>
    hno (lift u) (Finset.mem_biUnion.2 ⟨lift secret, by simp [termsSecret],
      subst_mem_subterms_subst hu⟩) (not_isVar_lift u) (subst_lift u σ)
  -- `n₀`, the first step whose received message contains `σ(x)`.
  have hex : ∃ n, ∃ h : n < Fintype.card I, u ∈ ((π.recv ⟨n, h⟩).subst σ).subterms := by
    simp only [vars, Finset.mem_biUnion, Finset.mem_union] at hx
    obtain ⟨ι, -, hι | hι⟩ := hx
    · refine ⟨π.toEquiv ι, (π.toEquiv ι).isLt, ?_⟩
      simpa [ExecOrder.recv] using mem_subterms_subst_of_mem_vars (σ := σ) hι
    · obtain ⟨j, -, hj⟩ := hπ (π.toEquiv ι) x (by simpa [ExecOrder.send] using hι)
      exact ⟨j, j.isLt, mem_subterms_subst_of_mem_vars hj⟩
  obtain ⟨n₀, ⟨hNlt, hNu⟩, hmin₀⟩ : ∃ n₀, (∃ h : n₀ < Fintype.card I,
      u ∈ ((π.recv ⟨n₀, h⟩).subst σ).subterms) ∧ ∀ m < n₀, ¬ ∃ h : m < Fintype.card I,
      u ∈ ((π.recv ⟨m, h⟩).subst σ).subterms :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hmin (j : Fin (Fintype.card I)) (hj : j.val < n₀) :
      u ∉ ((π.recv j).subst σ).subterms := fun hu => hmin₀ j hj ⟨j.isLt, hu⟩
  -- Before step `n₀`, the intruder has seen no message containing `σ(x)`.
  have hknowsN : ∀ m ∈ knows S₀ σ π n₀, u ∉ m.subterms := by
    rintro m (hm | ⟨j, hj, rfl⟩) hu
    · exact hS₀ m hm hu
    · rcases mem_subterms_subst hu with ⟨t', ht', hv, he⟩ | ⟨y, hy, hyu⟩
      · exact hS (π.toEquiv.symm j) t' ht' hv he
      · obtain ⟨j', hj', hy'⟩ := hπ j y hy
        exact hmin j' (lt_of_le_of_lt (Fin.le_iff_val_le_val.1 hj') hj)
          (subterms_subset (mem_subterms_subst_of_mem_vars hy') hyu)
  -- So `σ(x)` is forged at step `n₀`, by composing its arguments.
  have hforgeN : Forge inv (knows S₀ σ π n₀) u := by
    have h := hσ.1.recv_mem_forge ⟨n₀, hNlt⟩
    rw [forge_eq] at h
    rcases Forge.subterm h hNu with h | ⟨e, he, hue⟩
    · exact h
    · exact absurd hue (hknowsN e he)
  obtain ⟨hu, hargs⟩ := (Forge.mem_subterms_or hforgeN).resolve_left
    fun ⟨e, he, hue⟩ => hknowsN e he hue
  -- The smaller attack: `σ(x)` replaced by `Charlie` everywhere.
  set δ := replace u (name charlie)
  let σ' : V → Msg N K := fun y => δ (σ y)
  have hRσ' (ι : I) : (P.recv ι).subst σ' = δ ((P.recv ι).subst σ) := (replace_subst (hR ι)).symm
  have hSσ' (ι : I) : (P.send ι).subst σ' = δ ((P.send ι).subst σ) := (replace_subst (hS ι)).symm
  have hδS₀ : ∀ m ∈ S₀, δ m = m := fun m hm => replace_of_not_mem_subterms (hS₀ m hm)
  have hknows' (i : ℕ) : knows S₀ σ' π i = δ '' knows S₀ σ π i := by
    ext m
    constructor
    · rintro (hm | ⟨j, hj, rfl⟩)
      · exact ⟨m, Or.inl hm, hδS₀ m hm⟩
      · exact ⟨_, Or.inr ⟨j, hj, rfl⟩, (hSσ' (π.toEquiv.symm j)).symm⟩
    · rintro ⟨m', (hm | ⟨j, hj, rfl⟩), rfl⟩
      · rw [hδS₀ m' hm]; exact Or.inl hm
      · exact Or.inr ⟨j, hj, hSσ' (π.toEquiv.symm j)⟩
  have hfor (i : ℕ) (t : Msg N K) (h : Forge inv (knows S₀ σ π i) t)
      (hi : n₀ ≤ i ∨ (u ∉ t.subterms ∧ i ≤ n₀)) : Forge inv (δ '' knows S₀ σ π i) (δ t) := by
    rcases hi with hNi | ⟨ht, hiN⟩
    · refine Forge.replace hu (.mem ⟨_, Or.inl hcharlie, replace_name hu charlie⟩)
        (fun s hs => (hargs s hs).mono fun m hm => ?_) h
      exact ⟨m, knows_mono hNi hm, replace_of_not_mem_subterms (hknowsN m hm)⟩
    · have : ∀ m ∈ knows S₀ σ π i, δ m = m := fun m hm =>
        replace_of_not_mem_subterms (hknowsN m (knows_mono hiN hm))
      have hδt : δ t = t := replace_of_not_mem_subterms ht
      rw [Set.image_congr this, Set.image_id', hδt]
      exact h
  have hatt : P.IsAttack inv S₀ secret σ' π := by
    constructor
    · intro i
      rw [forge_eq, Set.mem_ofPred_eq, hknows',
        show (π.recv i).subst σ' = δ ((π.recv i).subst σ) from hRσ' _]
      have h := hσ.1.recv_mem_forge i
      rw [forge_eq] at h
      refine hfor i _ h ?_
      by_cases hNi : n₀ ≤ i.val
      · exact Or.inl hNi
      · exact Or.inr ⟨hmin i (by omega), by omega⟩
    · rw [forge_eq, Set.mem_ofPred_eq, hknows']
      have h := hσ.1.secret_mem_forge
      rw [forge_eq] at h
      have := hfor _ _ h (Or.inl hNlt.le)
      have hδsec : δ secret = secret := replace_of_not_mem_subterms hsec
      rwa [hδsec] at this
  have hc : (name charlie : Msg N K).size charlie = 0 := by simp [size]
  refine hσ.2 σ' π hatt (multisetGT_map_of_le (fun i => ?_) ⟨⟨n₀, hNlt⟩, ?_⟩)
  · rw [show (π.recv i).subst σ' = δ ((π.recv i).subst σ) from hRσ' _]
    exact size_replace_le charlie (by omega) _
  · rw [show (π.recv ⟨n₀, hNlt⟩).subst σ' = δ ((π.recv ⟨n₀, hNlt⟩).subst σ) from hRσ' _]
    exact size_replace_lt charlie hu (by rw [hc]; exact size_pos_of_args_ne_nil charlie hu) hNu

/-- Theorem 1, corrected: in a normal attack, for every variable `x` of the protocol,
`|σ(x)|_DAG ≤ |P, Secret|_DAG`, provided that every variable of a reply has been received at the
same step or before. -/
theorem theorem1_corrected (hcharlie : name charlie ∈ S₀) {σ : V → Msg N K} {π : P.ExecOrder}
    (hπ : π.SendsReceived) (hσ : P.IsNormalAttack inv charlie S₀ secret σ π) {x : V}
    (hx : x ∈ P.vars) : dagSize {σ x} ≤ dagSize (P.termsSecret S₀ secret) := by
  set SP := (P.termsSecret S₀ secret).biUnion subterms
  have hclosed {t t' : Term N K V} (ht : t ∈ SP) (ht' : t' ∈ t.subterms) : t' ∈ SP := by
    obtain ⟨e, he, hte⟩ := Finset.mem_biUnion.1 ht
    exact Finset.mem_biUnion.2 ⟨e, he, subterms_subset hte ht'⟩
  have hvars {t : Term N K V} (ht : t ∈ SP) {y : V} (hy : y ∈ t.vars) : y ∈ P.vars := by
    obtain ⟨e, he, hte⟩ := Finset.mem_biUnion.1 ht
    have hy := vars_subset_of_mem_subterms hte hy
    simp only [termsSecret, terms, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at he
    rcases he with rfl | (⟨ι, rfl⟩ | ⟨ι, rfl⟩) | ⟨m, -, rfl⟩
    · simp [vars_lift] at hy
    · exact Finset.mem_biUnion.2 ⟨ι, Finset.mem_univ _, Finset.mem_union_left _ hy⟩
    · exact Finset.mem_biUnion.2 ⟨ι, Finset.mem_univ _, Finset.mem_union_right _ hy⟩
    · simp [vars_lift] at hy
  have key : ∀ n, ∀ x ∈ P.vars, (σ x).depth ≤ n → ∀ s ∈ (σ x).subterms,
      ∃ t ∈ SP, t.subst σ = s := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx hn s hs
      obtain ⟨t, ht, hv, htx⟩ := lemma4 hcharlie hπ hσ hx
      rw [← htx] at hs
      rcases mem_subterms_subst hs with ⟨t', ht', -, he⟩ | ⟨y, hy, hys⟩
      · exact ⟨t', hclosed ht ht', he⟩
      · have hlt : (σ y).depth < (σ x).depth := htx ▸ depth_lt_of_mem_vars hv hy
        exact ih _ (by omega) y (hvars ht hy) le_rfl s hys
  have hsub : (σ x).subterms ⊆ SP.image (subst σ) := fun s hs => by
    obtain ⟨t, ht, he⟩ := key _ x hx le_rfl s hs
    exact Finset.mem_image.2 ⟨t, ht, he⟩
  rw [dagSize_singleton]
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Theorem 1, corrected, for protocols in which every principal replies only with variables it has
received: then the condition holds in every correct execution order. -/
theorem theorem1_of_sendsReceived (hcharlie : name charlie ∈ S₀) (hP : P.SendsReceived)
    {σ : V → Msg N K} {π : P.ExecOrder} (hσ : P.IsNormalAttack inv charlie S₀ secret σ π) {x : V}
    (hx : x ∈ P.vars) : dagSize {σ x} ≤ dagSize (P.termsSecret S₀ secret) :=
  theorem1_corrected hcharlie (ExecOrder.sendsReceived hP π) hσ hx

end Protocol

end RusinowitchTuruani2003
