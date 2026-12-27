/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import RusinowitchTuruani2003.Invariant
public import RusinowitchTuruani2003.Theorem1
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.Sum

/-!
# NP-hardness: the second reduction from 3-SAT

The second reduction of Section 4, which uses a single honest principal `A` whose steps on the
variables are linearly ordered, no pairs, atomic keys only, and variables as keys.

For propositional variables `x_1, …, x_n` the intruder knows `{{P}_⊥}_K`, `{{P}_⊤}_K` and `P`, and,
for every `i`, the fake values `{{K}_⊥}_{V_i}` and `{{K}_⊤}_{V_i}`. The steps of `A` are

* `(A, i) : {x_i}_K ⇒ {x_i}_{V_i}`, in the order of `i`: the intruder chooses `x_i`;
* `(A, j, i) : {{y}_⊤}_{V_i} ⇒ {Secret_j}_y` if `x_i` occurs positively in the clause `D_j`, and
  `{{y}_⊥}_{V_i} ⇒ {Secret_j}_y` if it occurs negatively;
* `(A, end) : P ⇒ {…{BigSecret}_{Secret_1}…}_{Secret_m}`.

The protocol has an attack on `BigSecret` exactly when the formula is satisfiable. Every step of
`A` can be run, the steps of satisfied literals with real values and the others with fake ones,
so this reduction is correct for Definition 2 as printed, which makes every step run.

The formula is any formula in conjunctive normal form, given by its literal occurrences tagged with
their clause; 3-SAT is the case of three literals per clause. The reduction's running time is not
formalized.

## Main results

* `satisfiable_of_isAttack`: an attack gives a satisfying assignment.
* `exists_isAttack_of_satisfiable`: a satisfying assignment gives an attack.
* `exists_isAttack_iff`: the protocol has an attack if and only if the formula is satisfiable.
-/

@[expose] public section

namespace RusinowitchTuruani2003.Reduction2

open Term Protocol

/-- A formula in conjunctive normal form with variables `x_i`, `i < nvars`, and clauses `D_j`,
`j < nclauses`. Each literal occurrence `(j, i, s)` says that `x_i` occurs in `D_j`, positively
when `s = true`. -/
structure CNF where
  nvars : ℕ
  nclauses : ℕ
  lits : List (ℕ × ℕ × Bool)

/-- Every clause has a literal made true by some assignment. -/
def CNF.Satisfiable (f : CNF) : Prop :=
  ∃ v : ℕ → Bool, ∀ j < f.nclauses, ∃ ℓ ∈ f.lits, ℓ.1 = j ∧ v ℓ.2.1 = ℓ.2.2

/-- Every literal occurrence is on one of the variables. -/
def CNF.WF (f : CNF) : Prop :=
  ∀ ℓ ∈ f.lits, ℓ.2.1 < f.nvars

/-- The atoms: the principal `A`, the intruder `Charlie`, `⊤`, `⊥`, `P`, `K`, the `V_i`, the
`Secret_j` and `BigSecret`. -/
inductive Name where
  | A
  | charlie
  | top
  | bot
  | p
  | k
  | v (i : ℕ)
  | sec (j : ℕ)
  | big
  deriving DecidableEq

/-- Every encryption is symmetric, so there are no atomic public keys. -/
abbrev Key := Empty

/-- No key has an inverse to give: there are no keys. -/
def inv : Key → Key := id

variable (f : CNF)

/-- The steps `(A, i)`, `(A, j, i)` (one for each literal occurrence) and `(A, end)`. -/
abbrev Step := Fin f.nvars ⊕ (Fin f.lits.length ⊕ Unit)

/-- The variables `x_i` and, for each literal occurrence, its own `y`. -/
abbrev Var := Fin f.nvars ⊕ Fin f.lits.length

/-- `⊤` for `true` and `⊥` for `false`. -/
def bit {V : Type*} : Bool → Term Name Key V
  | true => name .top
  | false => name .bot

/-- `peel q = {…{BigSecret}_{Secret_0}…}_{Secret_{q-1}}`, with clauses numbered from 0. -/
def peel : ℕ → Msg Name Key
  | 0 => name .big
  | q + 1 => senc (peel q) (name (.sec q))

/-- Only the steps `(A, i)` are ordered, by `i`. -/
def stepLt : Step f → Step f → Prop
  | .inl i, .inl i' => i < i'
  | _, _ => False

/-- The reduction's protocol. -/
def protocol : Protocol Name Key (Var f) (Step f) where
  principal _ := .A
  lt := stepLt f
  isStrictOrder :=
    { irrefl := fun ι h => by cases ι <;> simp [stepLt] at h
      trans := fun a b c hab hbc => by
        rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
          simp only [stepLt] at hab hbc ⊢
        exact hab.trans hbc }
  principal_eq_of_lt _ := rfl
  recv
    | .inl i => senc (var (.inl i)) (name .k)
    | .inr (.inl ℓ) =>
      senc (senc (var (.inr ℓ)) (bit f.lits[ℓ].2.2)) (name (.v f.lits[ℓ].2.1))
    | .inr (.inr ()) => name .p
  send
    | .inl i => senc (var (.inl i)) (name (.v i))
    | .inr (.inl ℓ) => senc (name (.sec f.lits[ℓ].1)) (var (.inr ℓ))
    | .inr (.inr ()) => lift (peel f.nclauses)

/-- The intruder's initial knowledge. -/
def S₀ : Finset (Msg Name Key) :=
  {senc (senc (name .p) (bit false)) (name .k), senc (senc (name .p) (bit true)) (name .k),
    name .p} ∪
  (Finset.range f.nvars).biUnion fun i =>
    {senc (senc (name .k) (bit false)) (name (.v i)),
      senc (senc (name .k) (bit true)) (name (.v i))}

variable {f}

theorem bit_ne_name {V : Type*} (b : Bool) : (bit b : Term Name Key V) ≠ name .p ∧
    (bit b : Term Name Key V) ≠ name .k := by
  cases b <;> simp [bit]

theorem bit_inj {V : Type*} {b b' : Bool} (h : (bit b : Term Name Key V) = bit b') : b = b' := by
  cases b <;> cases b' <;> simp_all [bit]

theorem mem_S₀ {m : Msg Name Key} (h : m ∈ S₀ f) :
    (∃ b, m = senc (senc (name .p) (bit b)) (name .k)) ∨ m = name .p ∨
      ∃ i b, m = senc (senc (name .k) (bit b)) (name (.v i)) := by
  simp only [S₀, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion,
    Finset.mem_range] at h
  rcases h with (h | h | h) | ⟨i, -, h | h⟩
  · exact Or.inl ⟨false, h⟩
  · exact Or.inl ⟨true, h⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨i, false, h⟩)
  · exact Or.inr (Or.inr ⟨i, true, h⟩)

theorem peel_eq_senc {q : ℕ} {a b : Msg Name Key} (h : peel q = senc a b) :
    ∃ q', q = q' + 1 ∧ a = peel q' ∧ b = name (.sec q') := by
  cases q with
  | zero => simp [peel] at h
  | succ q =>
    simp only [peel, senc.injEq] at h
    exact ⟨q, rfl, h.1.symm, h.2.symm⟩

theorem peel_ne_pair {q : ℕ} {a b : Msg Name Key} : peel q ≠ pair a b := by
  cases q <;> simp [peel]

@[simp] theorem subst_bit {V W : Type*} (σ : V → Term Name Key W) (b : Bool) :
    (bit b : Term Name Key V).subst σ = bit b := by
  cases b <;> rfl

theorem peel_ne_name {q : ℕ} {a : Name} (h : peel q = name a) : q = 0 ∧ a = .big := by
  cases q with
  | zero => simp_all [peel]
  | succ q => simp [peel] at h

section Attack

variable {σ : Var f → Msg Name Key} {π : (protocol f).ExecOrder}

/-- What the intruder knows after the last step: `S₀` and the replies of all steps. -/
theorem mem_final {m : Msg Name Key} (h : m ∈ knows (S₀ f) σ π (Fintype.card (Step f))) :
    m ∈ S₀ f ∨ (∃ i : Fin f.nvars, m = senc (σ (.inl i)) (name (.v i))) ∨
      (∃ ℓ : Fin f.lits.length, m = senc (name (.sec f.lits[ℓ].1)) (σ (.inr ℓ))) ∨
        m = peel f.nclauses := by
  rcases mem_knows_card.1 h with h | ⟨ι, rfl⟩
  · exact Or.inl h
  · rcases ι with i | ℓ | ⟨⟩
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨ℓ, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (subst_lift _ σ)))

/-- An attack gives a satisfying assignment. -/
theorem satisfiable_of_isAttack (h : (protocol f).IsAttack inv (S₀ f) (name .big) σ π) :
    f.Satisfiable := by
  set E := knows (S₀ f) σ π (Fintype.card (Step f))
  -- Stage 1: the intruder never learns `K` or any `V_i`.
  let G₁ : Set (Msg Name Key) := {m | m ∈ E ∨ m = name .p ∨ (∃ j, m = name (.sec j)) ∨
    ∃ q, m = peel q}
  have name_mem₁ {a : Name} (h : name a ∈ G₁) : a = .p ∨ (∃ j, a = .sec j) ∨ a = .big := by
    rcases h with h | h | ⟨j, h⟩ | ⟨q, h⟩
    · rcases mem_final h with h | ⟨i, h⟩ | ⟨ℓ, h⟩ | h
      · rcases mem_S₀ h with ⟨b, h⟩ | h | ⟨i, b, h⟩ <;> simp_all
      · simp at h
      · simp at h
      · exact Or.inr (Or.inr (peel_ne_name h.symm).2)
    · simp_all
    · simp_all
    · exact Or.inr (Or.inr (peel_ne_name h.symm).2)
  have nk₁ : ¬ Synth (· ∈ G₁) (name .k) := fun h => by
    rcases name_mem₁ h.name_mem with h | ⟨j, h⟩ | h <;> simp at h
  have nv₁ (i : ℕ) : ¬ Synth (· ∈ G₁) (name (.v i)) := fun h => by
    rcases name_mem₁ h.name_mem with h | ⟨j, h⟩ | h <;> simp at h
  have hF₁ {t : Msg Name Key} (ht : Forge inv E t) : Synth (· ∈ G₁) t := by
    refine Forge.synth_of_closed (fun m hm => Or.inl hm) ?_ (fun {_ k} => k.elim) ?_ ht
    · intro a b hab
      exfalso
      rcases hab with h | h | ⟨j, h⟩ | ⟨q, h⟩
      · rcases mem_final h with h | ⟨i, h⟩ | ⟨ℓ, h⟩ | h
        · rcases mem_S₀ h with ⟨b, h⟩ | h | ⟨i, b, h⟩ <;> simp at h
        · simp at h
        · simp at h
        · exact peel_ne_pair h.symm
      · simp at h
      · simp at h
      · exact peel_ne_pair h.symm
    · intro a b hab hb
      rcases hab with h | h | ⟨j, h⟩ | ⟨q, h⟩
      · rcases mem_final h with h | ⟨i, h⟩ | ⟨ℓ, h⟩ | h
        · rcases mem_S₀ h with ⟨b', h⟩ | h | ⟨i, b', h⟩
          · simp only [senc.injEq] at h; rw [h.2] at hb; exact absurd hb nk₁
          · simp at h
          · simp only [senc.injEq] at h; rw [h.2] at hb; exact absurd hb (nv₁ i)
        · simp only [senc.injEq] at h; rw [h.2] at hb; exact absurd hb (nv₁ i)
        · simp only [senc.injEq] at h; rw [h.1]; exact .mem (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))
        · obtain ⟨q', -, rfl, -⟩ := peel_eq_senc h.symm
          exact .mem (Or.inr (Or.inr (Or.inr ⟨q', rfl⟩)))
      · simp at h
      · simp at h
      · obtain ⟨q', -, rfl, -⟩ := peel_eq_senc h.symm
        exact .mem (Or.inr (Or.inr (Or.inr ⟨q', rfl⟩)))
  -- So each `x_i` is `{P}_⊤`, `{P}_⊥` or some `Secret_j`.
  have hx (i : Fin f.nvars) : (∃ b, σ (.inl i) = senc (name .p) (bit b)) ∨
      ∃ j, σ (.inl i) = name (.sec j) := by
    rcases (hF₁ (h.forge_recv (.inl i))).senc_mem_or with hm | ⟨-, hk⟩
    · rcases hm with h | h | ⟨j, h⟩ | ⟨q, h⟩
      · rcases mem_final h with h | ⟨i', h⟩ | ⟨ℓ, h⟩ | h
        · rcases mem_S₀ h with ⟨b, h⟩ | h | ⟨i', b, h⟩
          · simp only [subst, senc.injEq] at h; exact Or.inl ⟨b, h.1⟩
          · simp [subst] at h
          · simp [subst] at h
        · simp [subst] at h
        · simp only [subst, senc.injEq] at h; exact Or.inr ⟨_, h.1⟩
        · obtain ⟨q', -, -, h⟩ := peel_eq_senc h.symm; simp [subst] at h
      · simp [subst] at h
      · simp [subst] at h
      · obtain ⟨q', -, -, h⟩ := peel_eq_senc h.symm; simp [subst] at h
    · exact absurd hk nk₁
  -- And each `y` is `K`, or `P` when `x_i` has the value that makes its literal true.
  have hy (ℓ : Fin f.lits.length) : σ (.inr ℓ) = name .k ∨ (σ (.inr ℓ) = name .p ∧
      ∃ i : Fin f.nvars, i.val = f.lits[ℓ].2.1 ∧
        σ (.inl i) = senc (name .p) (bit f.lits[ℓ].2.2)) := by
    rcases (hF₁ (h.forge_recv (.inr (.inl ℓ)))).senc_mem_or with hm | ⟨-, hv⟩
    · rcases hm with h | h | ⟨j, h⟩ | ⟨q, h⟩
      · rcases mem_final h with h | ⟨i, h⟩ | ⟨ℓ', h⟩ | h
        · rcases mem_S₀ h with ⟨b, h⟩ | h | ⟨i, b, h⟩
          · simp [subst] at h
          · simp [subst] at h
          · simp only [subst, senc.injEq] at h; exact Or.inl h.1.1
        · simp only [subst, subst_bit, senc.injEq, name.injEq, Name.v.injEq] at h
          rcases hx i with ⟨b, hb⟩ | ⟨j, hj⟩
          · rw [hb, senc.injEq] at h
            have hb' := bit_inj h.1.2
            subst hb'
            exact Or.inr ⟨h.1.1, i, h.2.symm, hb⟩
          · rw [hj] at h; simp at h
        · simp [subst] at h
        · obtain ⟨q', -, -, h⟩ := peel_eq_senc h.symm; simp [subst] at h
      · simp [subst] at h
      · simp [subst] at h
      · obtain ⟨q', -, -, h⟩ := peel_eq_senc h.symm; simp [subst] at h
    · exact absurd hv (nv₁ _)
  -- Stage 2: `Secret_j` is learnt only through a step `(A, j, i)` with `y = P`.
  let J : Set ℕ := {j | ∃ ℓ : Fin f.lits.length, f.lits[ℓ].1 = j ∧ σ (.inr ℓ) = name .p}
  let C (q : ℕ) : Prop := ∀ j, q ≤ j → j < f.nclauses → j ∈ J
  let G₂ : Set (Msg Name Key) := {m | m ∈ E ∨ m = name .p ∨ (∃ j ∈ J, m = name (.sec j)) ∨
    ∃ q, C q ∧ m = peel q}
  have name_mem₂ {a : Name} (h : name a ∈ G₂) :
      a = .p ∨ (∃ j ∈ J, a = .sec j) ∨ (a = .big ∧ C 0) := by
    rcases h with h | h | ⟨j, hj, h⟩ | ⟨q, hq, h⟩
    · rcases mem_final h with h | ⟨i, h⟩ | ⟨ℓ, h⟩ | h
      · rcases mem_S₀ h with ⟨b, h⟩ | h | ⟨i, b, h⟩ <;> simp_all
      · simp at h
      · simp at h
      · obtain ⟨hq, ha⟩ := peel_ne_name h.symm
        exact Or.inr (Or.inr ⟨ha, fun j _ hj => by omega⟩)
    · simp_all
    · simp only [name.injEq] at h; exact Or.inr (Or.inl ⟨j, hj, h⟩)
    · obtain ⟨rfl, ha⟩ := peel_ne_name h.symm
      exact Or.inr (Or.inr ⟨ha, hq⟩)
  have nk₂ : ¬ Synth (· ∈ G₂) (name .k) := fun h => by
    rcases name_mem₂ h.name_mem with h | ⟨j, -, h⟩ | ⟨h, -⟩ <;> simp at h
  have nv₂ (i : ℕ) : ¬ Synth (· ∈ G₂) (name (.v i)) := fun h => by
    rcases name_mem₂ h.name_mem with h | ⟨j, -, h⟩ | ⟨h, -⟩ <;> simp at h
  have hpeel {q : ℕ} (hq : C q) {a b : Msg Name Key} (h : peel q = senc a b)
      (hb : Synth (· ∈ G₂) b) : Synth (· ∈ G₂) a := by
    obtain ⟨q', rfl, rfl, rfl⟩ := peel_eq_senc h
    rcases name_mem₂ hb.name_mem with h | ⟨j, hj, h⟩ | ⟨h, -⟩
    · simp at h
    · simp only [Name.sec.injEq] at h
      subst h
      refine .mem (Or.inr (Or.inr (Or.inr ⟨q', fun j hj' hjm => ?_, rfl⟩)))
      rcases Nat.lt_or_ge q' j with hlt | hle
      · exact hq j hlt hjm
      · rwa [show j = q' by omega]
    · simp at h
  have hF₂ {t : Msg Name Key} (ht : Forge inv E t) : Synth (· ∈ G₂) t := by
    refine Forge.synth_of_closed (fun m hm => Or.inl hm) ?_ (fun {_ k} => k.elim) ?_ ht
    · intro a b hab
      exfalso
      rcases hab with h | h | ⟨j, -, h⟩ | ⟨q, -, h⟩
      · rcases mem_final h with h | ⟨i, h⟩ | ⟨ℓ, h⟩ | h
        · rcases mem_S₀ h with ⟨b, h⟩ | h | ⟨i, b, h⟩ <;> simp at h
        · simp at h
        · simp at h
        · exact peel_ne_pair h.symm
      · simp at h
      · simp at h
      · exact peel_ne_pair h.symm
    · intro a b hab hb
      rcases hab with h | h | ⟨j, -, h⟩ | ⟨q, hq, h⟩
      · rcases mem_final h with h | ⟨i, h⟩ | ⟨ℓ, h⟩ | h
        · rcases mem_S₀ h with ⟨b', h⟩ | h | ⟨i, b', h⟩
          · simp only [senc.injEq] at h; rw [h.2] at hb; exact absurd hb nk₂
          · simp at h
          · simp only [senc.injEq] at h; rw [h.2] at hb; exact absurd hb (nv₂ i)
        · simp only [senc.injEq] at h; rw [h.2] at hb; exact absurd hb (nv₂ i)
        · simp only [senc.injEq] at h
          rw [h.2] at hb
          rcases hy ℓ with hk | ⟨hp, -⟩
          · rw [hk] at hb; exact absurd hb nk₂
          · rw [h.1]; exact .mem (Or.inr (Or.inr (Or.inl ⟨_, ⟨ℓ, rfl, hp⟩, rfl⟩)))
        · exact hpeel (fun j hj hjm => by omega) h.symm hb
      · simp at h
      · simp at h
      · exact hpeel hq h.symm hb
  -- `BigSecret` is learnt only when every `Secret_j` is.
  have hall : C 0 := by
    have hs := h.secret_mem_forge
    rw [forge_eq] at hs
    rcases name_mem₂ (hF₂ hs).name_mem with h | ⟨j, -, h⟩ | ⟨-, h⟩
    · simp at h
    · simp at h
    · exact h
  refine ⟨fun i => decide (∃ i' : Fin f.nvars, i'.val = i ∧
    σ (.inl i') = senc (name .p) (bit true)), fun j hj => ?_⟩
  obtain ⟨ℓ, hℓ, hp⟩ := hall j (Nat.zero_le _) hj
  rcases hy ℓ with hk | ⟨-, i, hi, hxi⟩
  · rw [hp] at hk; simp at hk
  · refine ⟨f.lits[ℓ], List.getElem_mem _, hℓ, ?_⟩
    cases hs : f.lits[ℓ].2.2
    · rw [hs] at hxi
      simp only [decide_eq_false_iff_not, not_exists, not_and]
      intro i' hi' hxi'
      have : i' = i := Fin.ext (hi'.trans hi.symm)
      subst this
      rw [hxi] at hxi'
      simp [bit] at hxi'
    · rw [hs] at hxi
      exact decide_eq_true ⟨i, hi, hxi⟩

end Attack

/-- The execution order: the steps `(A, i)` first, then the steps `(A, j, i)`, then `(A, end)`. -/
def order : Step f ≃ Fin (f.nvars + (f.lits.length + 1)) :=
  (Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm).trans finSumFinEquiv)).trans finSumFinEquiv

theorem order_inl (i : Fin f.nvars) : (order (.inl i)).val = i.val := by
  simp [order]

theorem order_inr_inl (ℓ : Fin f.lits.length) : (order (f := f) (.inr (.inl ℓ))).val =
    f.nvars + ℓ.val := by
  simp [order]

theorem card_step : f.nvars + (f.lits.length + 1) = Fintype.card (Step f) := by
  simp [Step]

/-- The execution order as a correct execution order of the protocol. -/
def execOrder : (protocol f).ExecOrder where
  toEquiv := order.trans (finCongr card_step)
  lt_of_lt {ι ι'} h := by
    rcases ι with i | _ <;> rcases ι' with i' | _ <;> simp only [protocol, stepLt] at h
    rw [Fin.lt_def]
    simpa [order_inl] using h

/-- A satisfying assignment gives an attack. -/
theorem exists_isAttack_of_satisfiable (hwf : f.WF) (hsat : f.Satisfiable) :
    ∃ σ π, (protocol f).IsAttack inv (S₀ f) (name .big) σ π := by
  obtain ⟨v, hv⟩ := hsat
  let σ : Var f → Msg Name Key
    | .inl i => senc (name .p) (bit (v i))
    | .inr ℓ => if v f.lits[ℓ].2.1 = f.lits[ℓ].2.2 then name .p else name .k
  let π : (protocol f).ExecOrder := execOrder
  have hS₀ {m : Msg Name Key} (hm : m ∈ S₀ f) (q : ℕ) : m ∈ knows (S₀ f) σ π q := Or.inl hm
  have hsent (ι : Step f) (q : ℕ) (hq : (π.toEquiv ι).val < q) :
      ((protocol f).send ι).subst σ ∈ knows (S₀ f) σ π q :=
    Or.inr ⟨π.toEquiv ι, hq, by simp [ExecOrder.send]⟩
  have hrecv (ι : Step f) : ((protocol f).recv ι).subst σ ∈
      forge inv (knows (S₀ f) σ π (π.toEquiv ι).val) := by
    rcases ι with i | ℓ | ⟨⟩
    · refine subset_forge _ (hS₀ ?_ _)
      simp [S₀, protocol, subst, σ]
      cases v i <;> simp
    · refine subset_forge _ ?_
      have hi := hwf _ (List.getElem_mem (l := f.lits) ℓ.isLt)
      by_cases hl : v f.lits[ℓ].2.1 = f.lits[ℓ].2.2
      · convert hsent (.inl ⟨_, hi⟩) _ ?_ using 1
        · have hl' : v f.lits[(ℓ : ℕ)].2.1 = f.lits[(ℓ : ℕ)].2.2 := hl
          simp [protocol, subst, σ, hl']
        · simp [π, execOrder, order_inl, order_inr_inl]; omega
      · refine hS₀ ?_ _
        simp only [protocol, subst, σ, hl, ite_false]
        simp only [S₀, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
        refine Or.inr ⟨_, hi, ?_⟩
        cases f.lits[ℓ].2.2 <;> simp
    · exact subset_forge _ (hS₀ (by simp [S₀, protocol, subst]) _)
  refine ⟨σ, π, ⟨fun q => ?_, ?_⟩⟩
  · simpa [ExecOrder.recv] using hrecv (π.toEquiv.symm q)
  · rw [forge_eq]
    have hall (q : Step f) : Forge inv (knows (S₀ f) σ π (Fintype.card (Step f)))
        (((protocol f).send q).subst σ) :=
      .mem (hsent q _ (π.toEquiv q).isLt)
    have hp : Forge inv (knows (S₀ f) σ π (Fintype.card (Step f))) (name .p) :=
      .mem (hS₀ (by simp [S₀]) _)
    have hsec (j : ℕ) (hj : j < f.nclauses) :
        Forge inv (knows (S₀ f) σ π (Fintype.card (Step f))) (name (.sec j)) := by
      obtain ⟨l, hl, rfl, hvl⟩ := hv j hj
      obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 hl
      have hσ : σ (.inr ⟨n, hn⟩) = name .p :=
        show (if v f.lits[n].2.1 = f.lits[n].2.2 then name Name.p else name Name.k :
          Msg Name Key) = name Name.p by simp [hvl]
      have heq : ((protocol f).send (.inr (.inl ⟨n, hn⟩))).subst σ =
          senc (name (.sec f.lits[n].1)) (name .p) := by
        change (Term.senc (name (Name.sec f.lits[n].1)) (σ (.inr ⟨n, hn⟩)) : Msg Name Key) = _
        rw [hσ]
      have := hall (.inr (.inl ⟨n, hn⟩))
      rw [heq] at this
      exact .sdec this hp
    have hend := hall (.inr (.inr ()))
    rw [show ((protocol f).send (.inr (.inr ()))).subst σ = peel f.nclauses from
      subst_lift _ _] at hend
    have key : ∀ d, d ≤ f.nclauses →
        Forge inv (knows (S₀ f) σ π (Fintype.card (Step f))) (peel (f.nclauses - d)) := by
      intro d
      induction d with
      | zero => intro; rw [Nat.sub_zero]; exact hend
      | succ d ih =>
        intro hd
        have h := ih (by omega)
        rw [show f.nclauses - d = (f.nclauses - (d + 1)) + 1 by omega, peel] at h
        exact .sdec h (hsec _ (by omega))
    have := key f.nclauses le_rfl
    rw [Nat.sub_self] at this
    exact this

/-- The second reduction of Section 4: the protocol has an attack on `BigSecret` if and only if
the formula is satisfiable. -/
theorem exists_isAttack_iff (hwf : f.WF) :
    (∃ σ π, (protocol f).IsAttack inv (S₀ f) (name .big) σ π) ↔ f.Satisfiable :=
  ⟨fun ⟨_, _, h⟩ => satisfiable_of_isAttack h, exists_isAttack_of_satisfiable hwf⟩

end RusinowitchTuruani2003.Reduction2
