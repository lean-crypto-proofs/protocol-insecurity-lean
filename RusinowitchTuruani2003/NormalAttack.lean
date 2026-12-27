/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import RusinowitchTuruani2003.Theorem1
public import Mathlib.Data.Multiset.DershowitzManna
public import Mathlib.Data.Finset.Max

/-!
# Normal attacks exist, and some attack is small

Section 2 says: "Clearly if there is an attack there is a normal attack since the measure is a
well-founded ordering on finite multisets of nonnegative integers." The paper's ordering `>>` is
contained in the Dershowitz-Manna ordering, which is well founded.

With the corrected Theorem 1 this gives the bound behind the NP procedure of Figure 1 (step 2): if
a protocol has an attack, it has one in which every `σ(x)` has DAG size at most `|P, Secret|_DAG`.

## Main results

* `isDershowitzMannaLT_of_multisetGT`: `M >> N` implies that `N` is below `M` for Dershowitz-Manna.
* `wellFounded_multisetGT`: `>>` is well founded.
* `Protocol.exists_isNormalAttack`: if there is an attack, there is a normal attack.
* `Protocol.exists_isAttack_dagSize_le`: if there is an attack, there is one with small `σ`.
-/

@[expose] public section

namespace RusinowitchTuruani2003

open Multiset in
/-- The paper's `>>` is contained in the Dershowitz-Manna ordering. -/
theorem isDershowitzMannaLT_of_multisetGT {M N : Multiset ℕ} (h : MultisetGT M N) :
    IsDershowitzMannaLT N M := by
  obtain ⟨hne, h⟩ := h
  refine ⟨N ∩ M, N - M, M - N, ?_, ?_, ?_, ?_⟩
  · intro hz
    have hle : ∀ a, count a M ≤ count a N := fun a => by
      have := congrArg (count a) hz
      simp only [count_sub] at this
      simpa using Nat.sub_eq_zero_iff_le.1 this
    have hlt : ∃ a, count a M < count a N := by
      by_contra hc
      push Not at hc
      exact hne (ext.2 fun a => le_antisymm (hle a) (hc a))
    classical
    set S := N.toFinset.filter fun a => count a M < count a N
    have hS : S.Nonempty := by
      obtain ⟨a, ha⟩ := hlt
      exact ⟨a, Finset.mem_filter.2 ⟨mem_toFinset.2 (count_pos.1 (by omega)), ha⟩⟩
    obtain ⟨y, hy, hcy⟩ := h _ (Finset.mem_filter.1 (S.max'_mem hS)).2
    have := hle y
    omega
  · rw [add_comm]; exact (sub_add_inter N M).symm
  · rw [add_comm, inter_comm]; exact (sub_add_inter M N).symm
  · intro y hy
    have hy : count y M < count y N := by
      have := count_pos.2 hy
      rw [count_sub] at this
      omega
    obtain ⟨z, hz, hcz⟩ := h y hy
    exact ⟨z, count_pos.1 (by rw [count_sub]; omega), hz⟩

/-- The paper's ordering `>>` is well founded: there is no infinite sequence `M₀ >> M₁ >> …`. -/
theorem wellFounded_multisetGT : WellFounded fun N M : Multiset ℕ => MultisetGT M N :=
  Subrelation.wf (fun h => isDershowitzMannaLT_of_multisetGT h)
    Multiset.wellFounded_isDershowitzMannaLT

namespace Protocol

open Term

variable {N K V I : Type*} [Fintype I] [DecidableEq N] {P : Protocol N K V I} {inv : K → K}
  {charlie : N} {S₀ : Finset (Msg N K)} {secret : Msg N K}

/-- If there is an attack, there is a normal attack (Section 2). -/
theorem exists_isNormalAttack
    (h : ∃ (σ : V → Msg N K) (π : P.ExecOrder), P.IsAttack inv S₀ secret σ π) :
    ∃ (σ : V → Msg N K) (π : P.ExecOrder), P.IsNormalAttack inv charlie S₀ secret σ π := by
  obtain ⟨M, ⟨σ, π, hσ, rfl⟩, hmin⟩ := wellFounded_multisetGT.has_min
    {M | ∃ (σ : V → Msg N K) (π : P.ExecOrder),
      P.IsAttack inv S₀ secret σ π ∧ measure charlie σ π = M}
    (let ⟨σ, π, hσ⟩ := h; ⟨_, σ, π, hσ, rfl⟩)
  exact ⟨σ, π, hσ, fun σ' π' hσ' hlt => hmin _ ⟨σ', π', hσ', rfl⟩ hlt⟩

variable [DecidableEq K] [DecidableEq V]

/-- If a protocol whose principals reply only with variables they have received has an attack, it
has one in which every `σ(x)` has DAG size at most `|P, Secret|_DAG` (Theorem 1 and step 2 of
Figure 1, corrected). -/
theorem exists_isAttack_dagSize_le (hcharlie : name charlie ∈ S₀) (hP : P.SendsReceived)
    (h : ∃ (σ : V → Msg N K) (π : P.ExecOrder), P.IsAttack inv S₀ secret σ π) :
    ∃ (σ : V → Msg N K) (π : P.ExecOrder), P.IsAttack inv S₀ secret σ π ∧
      ∀ x ∈ P.vars, dagSize {σ x} ≤ dagSize (P.termsSecret S₀ secret) := by
  obtain ⟨σ, π, hσ⟩ := exists_isNormalAttack (charlie := charlie) h
  exact ⟨σ, π, hσ.1, fun x hx => theorem1_of_sendsReceived hcharlie hP hσ hx⟩

end Protocol

end RusinowitchTuruani2003
