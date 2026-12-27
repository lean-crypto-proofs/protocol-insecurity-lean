/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import RusinowitchTuruani2003.Theorem1
public import Mathlib.Data.Fintype.EquivFin

/-!
# Theorem 1 fails when the secret is composed

The bound of Theorem 1 counts the protocol's terms and the intruder's initial knowledge, but not the
secret. The proof of Lemma 4 needs `Secret` unchanged when `σ(x)` is replaced by `Charlie`, which
fails when `σ(x)` occurs in `Secret`.

The protocol here has one step, `x ⇒ {x}ᵖ_K`: the principal encrypts what it receives with a key
`K` whose inverse the intruder does not know. Every variable of the reply has been received, so
the condition of `Theorem1.lean` holds. With `Secret = {m}ᵖ_K`, the only attack is `x ↦ m`, which
is therefore normal, and `m` can be as large as wanted.

## Main results

* `sendsReceived`: the protocol replies only with what it has received.
* `isNormalAttack`: `x ↦ m` is a normal attack for the secret `{m}ᵖ_K`, `m = tower n`.
* `not_theorem1`: for some composed secret, Theorem 1 as printed fails for this protocol.
-/

@[expose] public section

namespace RusinowitchTuruani2003.SecretCounterexample

open Term Protocol

/-- The names: the principal `A`, the intruder `Charlie` and an atom `B` that the intruder knows. -/
inductive Name where
  | a
  | charlie
  | b
  deriving DecidableEq

/-- Two keys, `K = true` and its inverse `K⁻¹ = false`. -/
abbrev Key := Bool

/-- The single variable `x`. -/
abbrev Var := Unit

/-- The protocol has a single step `(A, 1)`. -/
abbrev Step := Unit

/-- `K⁻¹`. -/
def inv : Key → Key := not

/-- The protocol `{((A, 1), x ⇒ {x}ᵖ_K)}`. -/
def protocol : Protocol Name Key Var Step where
  principal _ := .a
  lt _ _ := False
  isStrictOrder := { irrefl := fun _ h => h, trans := fun _ _ _ h _ => h }
  principal_eq_of_lt h := h.elim
  recv _ := var ()
  send _ := penc (var ()) true

/-- The intruder's initial knowledge `S₀ = {Charlie, B}`. -/
def S₀ : Finset (Msg Name Key) := {name .charlie, name .b}

/-- `⟨…⟨⟨B, B⟩, B⟩, …, B⟩`, a message of height `n`. -/
def tower : ℕ → Msg Name Key
  | 0 => name .b
  | n + 1 => pair (tower n) (name .b)

/-- The secret `{tower n}ᵖ_K`. -/
def secret (n : ℕ) : Msg Name Key := penc (tower n) true

/-- The substitution `x ↦ tower n`. -/
def σ (n : ℕ) : Var → Msg Name Key := fun _ => tower n

theorem sendsReceived : protocol.SendsReceived :=
  fun ι _ _ => ⟨ι, Finset.mem_singleton.2 rfl, Or.inl rfl⟩

theorem depth_tower (n : ℕ) : (tower n).depth = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tower, depth, ih]

theorem forge_tower {E : Set (Msg Name Key)} (hb : name .b ∈ E) (n : ℕ) :
    Forge inv E (tower n) := by
  induction n with
  | zero => exact .mem hb
  | succ n ih => exact .pair ih (.mem hb)

/-- After the step, the intruder knows `Charlie`, `B` and `{σ(x)}ᵖ_K`. -/
theorem mem_knows {σ' : Var → Msg Name Key} {π : protocol.ExecOrder} {i : ℕ} {m : Msg Name Key}
    (h : m ∈ knows S₀ σ' π i) : m = name .charlie ∨ m = name .b ∨ m = penc (σ' ()) true := by
  rcases h with hm | ⟨j, -, rfl⟩
  · simp only [S₀, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hm
    tauto
  · exact Or.inr (Or.inr rfl)

variable {m : Msg Name Key} {E : Set (Msg Name Key)}

theorem not_synth_key (hE : ∀ e ∈ E, e = name .charlie ∨ e = name .b ∨ e = penc m true)
    (k : Key) : ¬ Synth (· ∈ E) (key k) := fun h => by
  cases h with
  | mem h => rcases hE _ h with h | h | h <;> simp at h

/-- Without any key, the intruder can only compose. -/
theorem synth_of_forge (hE : ∀ e ∈ E, e = name .charlie ∨ e = name .b ∨ e = penc m true)
    {t : Msg Name Key} (h : Forge inv E t) : Synth (· ∈ E) t := by
  induction h with
  | mem h => exact .mem h
  | pair _ _ iha ihb => exact .pair iha ihb
  | penc _ _ iha ihb => exact .penc iha ihb
  | senc _ _ iha ihb => exact .senc iha ihb
  | fst _ ih =>
    cases ih with
    | mem h => rcases hE _ h with h | h | h <;> simp at h
    | pair ha _ => exact ha
  | snd _ ih =>
    cases ih with
    | mem h => rcases hE _ h with h | h | h <;> simp at h
    | pair _ hb => exact hb
  | pdec _ _ _ ihk => exact absurd ihk (not_synth_key hE _)
  | sdec _ _ ih _ =>
    cases ih with
    | mem h => rcases hE _ h with h | h | h <;> simp at h
    | senc ha _ => exact ha

/-- Every attack for the secret `{tower n}ᵖ_K` has `σ(x) = tower n`. -/
theorem eq_of_isAttack {n : ℕ} {σ' : Var → Msg Name Key} {π : protocol.ExecOrder}
    (h : protocol.IsAttack inv S₀ (secret n) σ' π) : σ' () = tower n := by
  have hs := h.secret_mem_forge
  rw [forge_eq] at hs
  cases synth_of_forge (fun _ he => mem_knows he) hs with
  | mem h' =>
    rcases mem_knows h' with h' | h' | h'
    · simp [secret] at h'
    · simp [secret] at h'
    · simp only [secret, penc.injEq, and_true] at h'
      exact h'.symm
  | penc _ hk => exact absurd hk (not_synth_key (fun _ he => mem_knows he) _)

/-- `x ↦ tower n` is a normal attack for the secret `{tower n}ᵖ_K`. -/
theorem isNormalAttack (n : ℕ) (π : protocol.ExecOrder) :
    protocol.IsNormalAttack inv .charlie S₀ (secret n) (σ n) π := by
  refine ⟨⟨fun i => ?_, ?_⟩, fun σ' π' h hgt => hgt.1 ?_⟩
  · exact mem_forge_of_forge (forge_tower (Or.inl (by simp [S₀])) n)
  · exact subset_forge _ (Or.inr ⟨π.toEquiv (), (π.toEquiv ()).isLt, rfl⟩)
  · have hx := eq_of_isAttack h
    unfold Protocol.measure
    congr 1
    funext i
    change (tower n).size _ = (σ' ()).size _
    rw [hx]

/-- The condition of `Theorem1.lean` holds, and yet for some composed secret Theorem 1 as printed
fails: the bound must count the secret. -/
theorem not_theorem1 :
    ∃ secret, ¬ protocol.Theorem1 inv .charlie S₀ secret := by
  set c := dagSize (protocol.terms S₀)
  refine ⟨secret c, fun h => ?_⟩
  have := h (σ c) ⟨Fintype.equivFin Step, fun h => h.elim⟩ (isNormalAttack c _) ()
  have hd := depth_lt_card_subterms (tower c)
  rw [depth_tower] at hd
  rw [dagSize_singleton] at this
  exact absurd this (Nat.not_le.2 hd)

end RusinowitchTuruani2003.SecretCounterexample
