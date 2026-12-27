/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import RusinowitchTuruani2003.Closure
public import RusinowitchTuruani2003.Protocol

/-!
# Bounding what the intruder can forge

To show that the intruder cannot forge a message, it is enough to find a set `G` that contains
what it knows and from which decomposition, with keys composed from `G`, yields nothing new: the
intruder then forges only compositions of elements of `G`.

## Main results

* `Forge.synth_of_closed`: the invariant above.
* `Synth.name_mem`, `Synth.key_mem`: an atom composed from `G` is in `G`.
* `Protocol.mem_knows_card`: after the last step the intruder knows `S₀` and every reply.
-/

@[expose] public section

namespace RusinowitchTuruani2003

open Term

variable {N K : Type*} {inv : K → K}

/-- If `G` contains `E` and decomposing an element of `G`, with a key composed from `G`, gives
something composed from `G`, then everything forged from `E` is composed from `G`. -/
theorem Forge.synth_of_closed {E G : Set (Msg N K)} (hE : E ⊆ G)
    (hpair : ∀ {a b : Msg N K}, Term.pair a b ∈ G → Synth (· ∈ G) a ∧ Synth (· ∈ G) b)
    (hpenc : ∀ {a : Msg N K} {k : K}, Term.penc a k ∈ G → Synth (· ∈ G) (key (inv k)) →
      Synth (· ∈ G) a)
    (hsenc : ∀ {a b : Msg N K}, Term.senc a b ∈ G → Synth (· ∈ G) b → Synth (· ∈ G) a)
    {t : Msg N K} (h : Forge inv E t) : Synth (· ∈ G) t := by
  induction h with
  | mem h => exact .mem (hE h)
  | pair _ _ iha ihb => exact .pair iha ihb
  | penc _ _ iha ihb => exact .penc iha ihb
  | senc _ _ iha ihb => exact .senc iha ihb
  | fst _ ih =>
    cases ih with
    | mem h => exact (hpair h).1
    | pair ha _ => exact ha
  | snd _ ih =>
    cases ih with
    | mem h => exact (hpair h).2
    | pair _ hb => exact hb
  | pdec _ _ ih ihk =>
    cases ih with
    | mem h => exact hpenc h ihk
    | penc ha _ => exact ha
  | sdec _ _ ih ihk =>
    cases ih with
    | mem h => exact hsenc h ihk
    | senc ha _ => exact ha

theorem Synth.name_mem {G : Set (Msg N K)} {a : N} (h : Synth (· ∈ G) (name a)) : name a ∈ G := by
  cases h with
  | mem h => exact h

theorem Synth.key_mem {G : Set (Msg N K)} {k : K} (h : Synth (· ∈ G) (key k)) : key k ∈ G := by
  cases h with
  | mem h => exact h

theorem Synth.senc_mem_or {G : Set (Msg N K)} {a b : Msg N K} (h : Synth (· ∈ G) (Term.senc a b)) :
    Term.senc a b ∈ G ∨ (Synth (· ∈ G) a ∧ Synth (· ∈ G) b) := by
  cases h with
  | mem h => exact Or.inl h
  | senc ha hb => exact Or.inr ⟨ha, hb⟩

namespace Protocol

variable {V I : Type*} [Fintype I] {P : Protocol N K V I}

/-- After the last step, the intruder knows `S₀` and every reply. -/
theorem mem_knows_card {S₀ : Finset (Msg N K)} {σ : V → Msg N K} {π : P.ExecOrder}
    {m : Msg N K} :
    m ∈ knows S₀ σ π (Fintype.card I) ↔ m ∈ S₀ ∨ ∃ ι, (P.send ι).subst σ = m := by
  constructor
  · rintro (hm | ⟨j, -, rfl⟩)
    · exact Or.inl hm
    · exact Or.inr ⟨_, rfl⟩
  · rintro (hm | ⟨ι, rfl⟩)
    · exact Or.inl hm
    · refine Or.inr ⟨π.toEquiv ι, (π.toEquiv ι).isLt, ?_⟩
      simp [ExecOrder.send]

/-- Everything a principal receives in an attack can be forged from the final knowledge. -/
theorem IsAttack.forge_recv {S₀ : Finset (Msg N K)} {secret : Msg N K} {σ : V → Msg N K}
    {π : P.ExecOrder} (h : P.IsAttack inv S₀ secret σ π) (ι : I) :
    Forge inv (knows S₀ σ π (Fintype.card I)) ((P.recv ι).subst σ) := by
  have := h.recv_mem_forge (π.toEquiv ι)
  rw [forge_eq] at this
  refine Forge.mono (fun m hm => ?_) (by simpa [ExecOrder.recv] using this)
  rcases hm with hm | ⟨j, hj, rfl⟩
  · exact Or.inl hm
  · exact Or.inr ⟨j, j.isLt, rfl⟩

end Protocol

end RusinowitchTuruani2003
