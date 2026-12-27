# Protocol insecurity with a finite number of sessions in Lean

A Lean 4 formalization of

> M. Rusinowitch and M. Turuani, *Protocol insecurity with a finite number of sessions and composed
> keys is NP-complete*, Theoretical Computer Science 299, 2003, pp. 451-475.
> [doi:10.1016/S0304-3975(02)00490-5](https://doi.org/10.1016/S0304-3975(02)00490-5)

This follows the revised version of March 12, 2002, which appeared in Theoretical Computer Science.
An earlier version appeared at CSFW 2001 and as INRIA research report RR-4134.

The paper shows that, against a Dolev-Yao intruder, deciding whether a protocol run for a fixed
number of sessions leaks a secret is NP-complete, even with no bound on the size of messages and
with any message usable as a symmetric key. The key step is Theorem 1: in a minimal ("normal")
attack, each variable is replaced by a message whose DAG size is at most the DAG size of the protocol.

## Gaps in the paper

1. **Theorem 1 fails as printed** (Lemma 4, Section 3.3). The proof of Lemma 4 assumes that `σ(x)`
   first appears inside a message `R_{N_x}σ` that a principal receives. A variable that occurs only in
   replies breaks this: the measure of an attack, `{|R_1σ|, …, |R_kσ|}`, does not see it, so
   minimality does not keep `σ(x)` small. With the single step `Init ⇒ x`, the substitution
   `x ↦ ⟨Secret, m⟩` is a normal attack for every message `m`, so `|σ(x)|_DAG` has no bound.
   This is proved in [`Counterexample.lean`](RusinowitchTuruani2003/Counterexample.lean)
   (`not_theorem1`). The paper says informally that a principal builds its reply from the messages
   it received and its initial knowledge, but its definition of a protocol does not require it. The
   condition the proof needs is that every variable of a reply `S_i` occurs in some `R_j` with
   `j ≤ i`. This counterexample does not refute the NP upper bound: here `x ↦ Secret` is also an
   attack, and it is small.

2. **The bound must count the secret.** The set `P` whose DAG size bounds `σ(x)` holds the
   messages `R_j` and `S_j` of the protocol, but not `Secret`. Take the single step
   `x ⇒ {x}ᵖ_K`, an intruder who knows only `Charlie` and `B`, and `Secret = {m}ᵖ_K`. The protocol
   satisfies the condition of gap 1, the intruder never learns `K⁻¹`, and the only attack is
   `x ↦ m`, so `|σ(x)|_DAG` grows with `m` while `|P|_DAG` stays fixed. This is proved in
   [`SecretCounterexample.lean`](RusinowitchTuruani2003/SecretCounterexample.lean)
   (`not_theorem1`). Adding `Secret` to `P` repairs it, and the NP upper bound is unaffected, since
   `Secret` is part of the input.
3. **The substitution in the proof of Lemma 4 is not the one the argument builds.** The proof
   replaces every occurrence of `σ(x)` by `Charlie` in a derivation, which yields an attack for the
   substitution `y ↦ σ(y)δ`, where `δ` makes that replacement inside every `σ(y)`. The paper instead
   takes `σ'`, equal to `σ` except that `σ'(x) = Charlie`. When `σ(x)` also occurs inside some `σ(y)`
   with `y ≠ x`, the transformed derivation does not show that `σ'` is an attack. Found by reading;
   the Lean proof of Lemma 4 below uses `y ↦ σ(y)δ`, for which the measure still decreases, but
   there is no Lean counterexample to the paper's step.
4. **Definition 2 requires every step to run, which breaks the first NP-hardness reduction.** An
   attack's execution order `π` is a bijection from all the steps `I` onto `{1, …, |I|}`, so every
   expected message must be forged. The first reduction (Section 4) needs steps to stay unused. For a
   formula with one clause, the steps `(B, 1)` and `(B', 1)` can only receive the reply of `A`, and
   they expect its first component to be `⊤` and `{⊥}_K`. One of them can never run, so under
   Definition 2 there is no attack, although a formula with one clause is always satisfiable. This is
   proved in [`EveryStepRuns.lean`](RusinowitchTuruani2003/EveryStepRuns.lean) (`not_isAttack`), for
   every choice of the three literals. The intended notion is presumably an execution of some of the
   steps, closed under each principal's order; with it, the same protocol has the attack that the
   paper describes (`exists_isPartialAttack`). The Otway-Rees attack in Section 2 also runs only 2 of
   the protocol's 6 steps (found by reading, not checked in Lean). The NP-hardness result stands: in
   the second reduction the intruder's fake values let every step run, and its correctness is proved
   below under Definition 2.

Liang and Verma (ICISS 2009, [doi:10.1007/978-3-642-10772-6_9](https://doi.org/10.1007/978-3-642-10772-6_9))
report an error in this paper's NP proof and correct it. Only their abstract was read here, so it is
not known whether they found any of the gaps above, and none of them is claimed to be new.

## What is formalized

- [`Term.lean`](RusinowitchTuruani2003/Term.lean): messages and terms, substitution, subterms, DAG
  size and the size `|t|` of Section 2.
- [`Intruder.lean`](RusinowitchTuruani2003/Intruder.lean): the rules of Table 1 and `forge`
  (Definition 1).
- [`Protocol.lean`](RusinowitchTuruani2003/Protocol.lean): protocols, correct execution orders,
  attacks (Definition 2), the multiset order `>>`, normal attacks (Definition 3) and the statement of
  Theorem 1.
- [`Counterexample.lean`](RusinowitchTuruani2003/Counterexample.lean): Theorem 1 fails as printed
  (gap 1).
- [`Closure.lean`](RusinowitchTuruani2003/Closure.lean): `forge` as an inductive closure, and the
  split of a derivation into decomposition followed by composition.
- [`Replace.lean`](RusinowitchTuruani2003/Replace.lean): replacing a message by `Charlie` in a
  derivation, the transformation of Lemma 4.
- [`Theorem1.lean`](RusinowitchTuruani2003/Theorem1.lean): Lemma 4 and Theorem 1, with the
  condition of gap 1 and with `Secret` counted (gap 2).
- [`SecretCounterexample.lean`](RusinowitchTuruani2003/SecretCounterexample.lean): Theorem 1 fails
  without `Secret` (gap 2).
- [`NormalAttack.lean`](RusinowitchTuruani2003/NormalAttack.lean): normal attacks exist (`>>` is
  well founded), so an attack exists only if a small one does. This is the bound behind the NP
  algorithm of Figure 1.
- [`Invariant.lean`](RusinowitchTuruani2003/Invariant.lean): a closure invariant that bounds what
  the intruder can forge.
- [`Reduction2.lean`](RusinowitchTuruani2003/Reduction2.lean): the second 3-SAT reduction of
  Section 4 (one principal, atomic keys, no pairs) is correct, for any formula in conjunctive
  normal form.
- [`EveryStepRuns.lean`](RusinowitchTuruani2003/EveryStepRuns.lean): the first reduction fails
  under Definition 2 for every formula with one clause, and works for it when steps can be left out
  (gap 4).

```lean
-- Theorem 1 as printed fails (gaps 1 and 2).
theorem Counterexample.not_theorem1 : ¬ protocol.Theorem1 inv .charlie S₀ secret
theorem SecretCounterexample.not_theorem1 : ∃ secret, ¬ protocol.Theorem1 inv .charlie S₀ secret

-- Theorem 1, corrected: every variable of a reply occurs in a message received at the same step
-- or at an earlier step of the same principal, and `termsSecret` adds `Secret` to `P`.
theorem theorem1_of_sendsReceived (hcharlie : name charlie ∈ S₀) (hP : P.SendsReceived)
    {σ : V → Msg N K} {π : P.ExecOrder} (hσ : P.IsNormalAttack inv charlie S₀ secret σ π) {x : V}
    (hx : x ∈ P.vars) : dagSize {σ x} ≤ dagSize (P.termsSecret S₀ secret)

-- If there is an attack, there is one whose substitution is small.
theorem exists_isAttack_dagSize_le (hcharlie : name charlie ∈ S₀) (hP : P.SendsReceived)
    (h : ∃ (σ : V → Msg N K) (π : P.ExecOrder), P.IsAttack inv S₀ secret σ π) :
    ∃ (σ : V → Msg N K) (π : P.ExecOrder), P.IsAttack inv S₀ secret σ π ∧
      ∀ x ∈ P.vars, dagSize {σ x} ≤ dagSize (P.termsSecret S₀ secret)

-- NP-hardness: the reduction's protocol has an attack exactly when the formula is satisfiable.
theorem Reduction2.exists_isAttack_iff (hwf : f.WF) :
    (∃ σ π, (protocol f).IsAttack inv (S₀ f) (name .big) σ π) ↔ f.Satisfiable

-- The first reduction has no attack for a one-clause formula, which is satisfiable (gap 4).
theorem EveryStepRuns.not_isAttack (c : Clause) (σ : Var → Msg Name Key)
    (π : (protocol c).ExecOrder) : ¬ (protocol c).IsAttack inv S₀ (name .secret) σ π
theorem EveryStepRuns.satisfiable (c : Clause) : (formula c).Satisfiable
```

Not formalized: the running time of the algorithm and of the reduction, the bound on derivations
(Proposition 1), the first reduction for more than one clause, several sessions (Lemma 5), and the
extensions of Section 5 (more intruder rules, a weaker intruder, choice points).

## Modelling choices

- The atoms are split into names `N` and atomic keys `K`; the paper's `Atoms` is `N ⊕ K` and its
  `Keys` is `K`. Public-key encryption takes a key from `K`, symmetric encryption any message.
- A message is a term over the empty type of variables, so a ground substitution maps terms to
  messages.
- Section 4 writes `{…}_P` and `{…}_K` without the superscript that tells symmetric from public-key
  encryption; here they are symmetric.
- Steps are numbered from 0, so `R_i` is received after the replies of the steps before `i`.

## Building

```sh
lake exe cache get
lake build --wfail
lake env lean scripts/Axioms.lean
```

Every declaration depends only on Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`): no `sorry`, `native_decide` or added axioms. `scripts/Axioms.lean` checks this.

## License

Apache 2.0. See [LICENSE](LICENSE).
