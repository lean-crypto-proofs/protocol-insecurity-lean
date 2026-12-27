/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import RusinowitchTuruani2003.Intruder

/-!
# Forge as an inductive closure

The rewriting definition of `forge` (Definition 1) is equivalent to the least set that contains `E`
and is closed under the rules of Table 1 read as inference rules (`Forge`). Every forged message is
obtained by first decomposing messages of `E` (`Analz`) and then composing (`Synth`), as in
Paulson's `analz` and `synth`; because symmetric keys may be composed, the keys used to decompose
are themselves forged.

## Main results

* `forge_eq`: `forge inv E` is the set of `t` with `Forge inv E t`.
* `forge_iff_synth_analz`: `Forge inv E = Synth (Analz inv E)`.
* `Forge.mem_subterms_or`: a forged message is a subterm of `E` or is composed of forged messages.
* `Forge.subterm`: a subterm of a forged message is forged or is a subterm of `E`.
-/

@[expose] public section

namespace RusinowitchTuruani2003

open Term

variable {N K : Type*} (inv : K → K)

/-- The messages the intruder can forge from `E`, as an inductive closure under Table 1. -/
inductive Forge (E : Set (Msg N K)) : Msg N K → Prop
  | mem {t} : t ∈ E → Forge E t
  | pair {a b} : Forge E a → Forge E b → Forge E (pair a b)
  | penc {a k} : Forge E a → Forge E (key k) → Forge E (penc a k)
  | senc {a b} : Forge E a → Forge E b → Forge E (senc a b)
  | fst {a b} : Forge E (pair a b) → Forge E a
  | snd {a b} : Forge E (pair a b) → Forge E b
  | pdec {a k} : Forge E (penc a k) → Forge E (key (inv k)) → Forge E a
  | sdec {a b} : Forge E (senc a b) → Forge E b → Forge E a

/-- The closure of `S` under the composition rules. -/
inductive Synth (S : Msg N K → Prop) : Msg N K → Prop
  | mem {t} : S t → Synth S t
  | pair {a b} : Synth S a → Synth S b → Synth S (pair a b)
  | penc {a k} : Synth S a → Synth S (key k) → Synth S (penc a k)
  | senc {a b} : Synth S a → Synth S b → Synth S (senc a b)

/-- What decomposition yields from `E`, the decryption keys being forged from `E`. -/
inductive Analz (E : Set (Msg N K)) : Msg N K → Prop
  | mem {t} : t ∈ E → Analz E t
  | fst {a b} : Analz E (pair a b) → Analz E a
  | snd {a b} : Analz E (pair a b) → Analz E b
  | pdec {a k} : Analz E (penc a k) → Forge inv E (key (inv k)) → Analz E a
  | sdec {a b} : Analz E (senc a b) → Forge inv E b → Analz E a

variable {inv}

theorem Forge.mono {E F : Set (Msg N K)} (hEF : E ⊆ F) {t : Msg N K} (h : Forge inv E t) :
    Forge inv F t := by
  induction h with
  | mem h => exact .mem (hEF h)
  | pair _ _ iha ihb => exact .pair iha ihb
  | penc _ _ iha ihb => exact .penc iha ihb
  | senc _ _ iha ihb => exact .senc iha ihb
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | pdec _ _ iha ihb => exact .pdec iha ihb
  | sdec _ _ iha ihb => exact .sdec iha ihb

/-- Every rule adds a fixed set of messages, and still applies to a larger set. -/
theorem Step.exists_union {E E' : Set (Msg N K)} {L : Rule N K} (h : Step inv E L E') :
    ∃ R, E' = E ∪ R ∧ (∀ t ∈ R, Forge inv E t) ∧ ∀ F, E ⊆ F → Step inv F L (F ∪ R) := by
  have one {E : Set (Msg N K)} {x : Msg N K} (hx : Forge inv E x) :
      insert x E = E ∪ {x} ∧ ∀ t ∈ ({x} : Set (Msg N K)), Forge inv E t :=
    ⟨Set.union_singleton.symm, fun t ht => (Set.mem_singleton_iff.1 ht) ▸ hx⟩
  cases h with
  | compPair ha hb =>
    exact ⟨_, one (.pair (.mem ha) (.mem hb)) |>.1, one (.pair (.mem ha) (.mem hb)) |>.2,
      fun F hF => Set.union_singleton ▸ Step.compPair (hF ha) (hF hb)⟩
  | compPenc ha hb =>
    exact ⟨_, one (.penc (.mem ha) (.mem hb)) |>.1, one (.penc (.mem ha) (.mem hb)) |>.2,
      fun F hF => Set.union_singleton ▸ Step.compPenc (hF ha) (hF hb)⟩
  | compSenc ha hb =>
    exact ⟨_, one (.senc (.mem ha) (.mem hb)) |>.1, one (.senc (.mem ha) (.mem hb)) |>.2,
      fun F hF => Set.union_singleton ▸ Step.compSenc (hF ha) (hF hb)⟩
  | @decompPair a b h =>
    have hab (S : Set (Msg N K)) : insert a (insert b S) = S ∪ {a, b} := by
      ext; simp only [Set.mem_insert_iff, Set.mem_union]; tauto
    refine ⟨{a, b}, hab E, ?_, fun F hF => hab F ▸ Step.decompPair (hF h)⟩
    rintro t (rfl | rfl)
    exacts [.fst (.mem h), .snd (.mem h)]
  | decompPenc h hk =>
    exact ⟨_, one (.pdec (.mem h) (.mem hk)) |>.1, one (.pdec (.mem h) (.mem hk)) |>.2,
      fun F hF => Set.union_singleton ▸ Step.decompPenc (hF h) (hF hk)⟩
  | decompSenc h hk =>
    exact ⟨_, one (.sdec (.mem h) (.mem hk)) |>.1, one (.sdec (.mem h) (.mem hk)) |>.2,
      fun F hF => Set.union_singleton ▸ Step.decompSenc (hF h) (hF hk)⟩

theorem Rewrites.mono {E E' F : Set (Msg N K)} (h : Relation.ReflTransGen (Rewrites inv) E E')
    (hF : E ⊆ F) : Relation.ReflTransGen (Rewrites inv) F (F ∪ E') := by
  induction h with
  | refl => simpa [Set.union_eq_left.2 hF] using Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    obtain ⟨L, hL⟩ := hstep
    obtain ⟨R, rfl, -, hR⟩ := hL.exists_union
    refine ih.tail ⟨L, ?_⟩
    simpa [Set.union_assoc] using hR _ Set.subset_union_right

theorem Rewrites.subset {E E' : Set (Msg N K)} (h : Relation.ReflTransGen (Rewrites inv) E E') :
    E ⊆ E' := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨L, hL⟩ := hstep
    obtain ⟨R, rfl, -⟩ := hL.exists_union
    exact ih.trans Set.subset_union_left

theorem mem_forge_of_forge {E : Set (Msg N K)} {t : Msg N K} (h : Forge inv E t) :
    t ∈ forge inv E := by
  induction h with
  | mem h => exact subset_forge _ h
  | @pair a b _ _ iha ihb =>
    obtain ⟨E₁, h₁, ha⟩ := iha
    obtain ⟨E₂, h₂, hb⟩ := ihb
    have h₁₂ := h₁.trans (Rewrites.mono h₂ (Rewrites.subset h₁))
    exact ⟨_, h₁₂.tail ⟨_, .compPair (Or.inl ha) (Or.inr hb)⟩, Set.mem_insert _ _⟩
  | @penc a k _ _ iha ihb =>
    obtain ⟨E₁, h₁, ha⟩ := iha
    obtain ⟨E₂, h₂, hb⟩ := ihb
    have h₁₂ := h₁.trans (Rewrites.mono h₂ (Rewrites.subset h₁))
    exact ⟨_, h₁₂.tail ⟨_, .compPenc (Or.inl ha) (Or.inr hb)⟩, Set.mem_insert _ _⟩
  | @senc a b _ _ iha ihb =>
    obtain ⟨E₁, h₁, ha⟩ := iha
    obtain ⟨E₂, h₂, hb⟩ := ihb
    have h₁₂ := h₁.trans (Rewrites.mono h₂ (Rewrites.subset h₁))
    exact ⟨_, h₁₂.tail ⟨_, .compSenc (Or.inl ha) (Or.inr hb)⟩, Set.mem_insert _ _⟩
  | fst _ ih =>
    obtain ⟨E₁, h₁, h⟩ := ih
    exact ⟨_, h₁.tail ⟨_, .decompPair h⟩, Set.mem_insert _ _⟩
  | snd _ ih =>
    obtain ⟨E₁, h₁, h⟩ := ih
    exact ⟨_, h₁.tail ⟨_, .decompPair h⟩, Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩
  | pdec _ _ iha ihb =>
    obtain ⟨E₁, h₁, ha⟩ := iha
    obtain ⟨E₂, h₂, hb⟩ := ihb
    have h₁₂ := h₁.trans (Rewrites.mono h₂ (Rewrites.subset h₁))
    exact ⟨_, h₁₂.tail ⟨_, .decompPenc (Or.inl ha) (Or.inr hb)⟩, Set.mem_insert _ _⟩
  | sdec _ _ iha ihb =>
    obtain ⟨E₁, h₁, ha⟩ := iha
    obtain ⟨E₂, h₂, hb⟩ := ihb
    have h₁₂ := h₁.trans (Rewrites.mono h₂ (Rewrites.subset h₁))
    exact ⟨_, h₁₂.tail ⟨_, .decompSenc (Or.inl ha) (Or.inr hb)⟩, Set.mem_insert _ _⟩

theorem forge_of_rewrites {E E' : Set (Msg N K)} (h : Relation.ReflTransGen (Rewrites inv) E E') :
    ∀ t ∈ E', Forge inv E t := by
  induction h with
  | refl => exact fun _ => .mem
  | tail _ hstep ih =>
    obtain ⟨L, hL⟩ := hstep
    obtain ⟨R, rfl, hR, -⟩ := hL.exists_union
    rintro t (ht | ht)
    · exact ih t ht
    · exact (hR t ht).recOn (motive := fun t _ => Forge inv E t) (fun h => ih _ h)
        (fun _ _ => .pair) (fun _ _ => .penc) (fun _ _ => .senc) (fun _ => .fst) (fun _ => .snd)
        (fun _ _ => .pdec) (fun _ _ => .sdec)

/-- The rewriting definition of `forge` (Definition 1) agrees with the inductive closure. -/
theorem forge_eq (E : Set (Msg N K)) : forge inv E = {t | Forge inv E t} := by
  ext t
  exact ⟨fun ⟨_, h, ht⟩ => forge_of_rewrites h t ht, mem_forge_of_forge⟩

theorem Synth.forge {E : Set (Msg N K)} {t : Msg N K} (h : Synth (Analz inv E) t) :
    Forge inv E t := by
  induction h with
  | mem h =>
    induction h with
    | mem h => exact .mem h
    | fst _ ih => exact .fst ih
    | snd _ ih => exact .snd ih
    | pdec _ hk ih => exact .pdec ih hk
    | sdec _ hk ih => exact .sdec ih hk
  | pair _ _ iha ihb => exact .pair iha ihb
  | penc _ _ iha ihb => exact .penc iha ihb
  | senc _ _ iha ihb => exact .senc iha ihb

/-- Every forged message is composed from what decomposition yields. -/
theorem forge_iff_synth_analz {E : Set (Msg N K)} {t : Msg N K} :
    Forge inv E t ↔ Synth (Analz inv E) t := by
  refine ⟨fun h => ?_, Synth.forge⟩
  induction h with
  | mem h => exact .mem (.mem h)
  | pair _ _ iha ihb => exact .pair iha ihb
  | penc _ _ iha ihb => exact .penc iha ihb
  | senc _ _ iha ihb => exact .senc iha ihb
  | fst _ ih =>
    cases ih with
    | mem h => exact .mem (.fst h)
    | pair ha _ => exact ha
  | snd _ ih =>
    cases ih with
    | mem h => exact .mem (.snd h)
    | pair _ hb => exact hb
  | pdec _ hk ih _ =>
    cases ih with
    | mem h => exact .mem (.pdec h hk)
    | penc ha _ => exact ha
  | sdec _ hk ih _ =>
    cases ih with
    | mem h => exact .mem (.sdec h hk)
    | senc ha _ => exact ha

variable [DecidableEq N] [DecidableEq K]

theorem Analz.mem_subterms {E : Set (Msg N K)} {t : Msg N K} (h : Analz inv E t) :
    ∃ e ∈ E, t ∈ e.subterms := by
  induction h with
  | mem h => exact ⟨_, h, mem_subterms_self _⟩
  | fst _ ih =>
    obtain ⟨e, he, h⟩ := ih
    exact ⟨e, he, subterms_subset h (by simp [subterms])⟩
  | snd _ ih =>
    obtain ⟨e, he, h⟩ := ih
    exact ⟨e, he, subterms_subset h (by simp [subterms])⟩
  | pdec _ _ ih =>
    obtain ⟨e, he, h⟩ := ih
    exact ⟨e, he, subterms_subset h (by simp [subterms])⟩
  | sdec _ _ ih =>
    obtain ⟨e, he, h⟩ := ih
    exact ⟨e, he, subterms_subset h (by simp [subterms])⟩

/-- A forged message is a subterm of `E`, or it is composed and its arguments are forged. -/
theorem Forge.mem_subterms_or {E : Set (Msg N K)} {t : Msg N K} (h : Forge inv E t) :
    (∃ e ∈ E, t ∈ e.subterms) ∨ (t.args ≠ [] ∧ ∀ s ∈ t.args, Forge inv E s) := by
  cases forge_iff_synth_analz.1 h with
  | mem h => exact Or.inl h.mem_subterms
  | pair ha hb => exact Or.inr ⟨by simp [args], by simp [args, ha.forge, hb.forge]⟩
  | penc ha hb => exact Or.inr ⟨by simp [args], by simp [args, ha.forge, hb.forge]⟩
  | senc ha hb => exact Or.inr ⟨by simp [args], by simp [args, ha.forge, hb.forge]⟩

/-- A subterm of a forged message is forged, or is a subterm of `E`. -/
theorem Forge.subterm {E : Set (Msg N K)} {s t : Msg N K} (h : Forge inv E t)
    (hs : s ∈ t.subterms) : Forge inv E s ∨ ∃ e ∈ E, s ∈ e.subterms := by
  have h' := forge_iff_synth_analz.1 h
  clear h
  induction h' with
  | mem h =>
    obtain ⟨e, he, ht⟩ := h.mem_subterms
    exact Or.inr ⟨e, he, subterms_subset ht hs⟩
  | @pair a b ha hb iha ihb =>
    simp only [subterms, Finset.mem_insert, Finset.mem_union] at hs
    rcases hs with rfl | hs | hs
    · exact Or.inl (.pair ha.forge hb.forge)
    · exact iha hs
    · exact ihb hs
  | @penc a k ha hb iha _ =>
    simp only [subterms, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hs
    rcases hs with rfl | hs | rfl
    · exact Or.inl (.penc ha.forge hb.forge)
    · exact iha hs
    · exact Or.inl hb.forge
  | @senc a b ha hb iha ihb =>
    simp only [subterms, Finset.mem_insert, Finset.mem_union] at hs
    rcases hs with rfl | hs | hs
    · exact Or.inl (.senc ha.forge hb.forge)
    · exact iha hs
    · exact ihb hs

end RusinowitchTuruani2003
