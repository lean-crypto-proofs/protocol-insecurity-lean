# Protocol insecurity with a finite number of sessions in Lean

A Lean 4 formalization, in progress, of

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

The following were found by reading the paper and are not yet checked in Lean:

2. **The substitution in the proof of Lemma 4 is not the one the argument builds.** The proof
   replaces every occurrence of `σ(x)` by `Charlie` in a derivation, which yields an attack for the
   substitution `y ↦ σ(y)δ`, where `δ` makes that replacement inside every `σ(y)`. The paper instead
   takes `σ'`, equal to `σ` except that `σ'(x) = Charlie`. When `σ(x)` also occurs inside some `σ(y)`
   with `y ≠ x`, the transformed derivation does not show that `σ'` is an attack. The measure still
   decreases for `y ↦ σ(y)δ`, so the proof can be repaired.
3. **Definition 2 requires every step to run.** An attack's execution order `π` is a bijection from
   all the steps `I` onto `{1, …, |I|}`, so every expected message must be forged. The Otway-Rees
   attack in Section 2 runs 2 of the protocol's 6 steps, and the first NP-hardness reduction
   (Section 4) needs steps to stay unused: for a formula with one clause whose three literals are
   positive, the intruder cannot build `{⊥}_K`, so the step `(B', 1)` can never run, and under
   Definition 2 there is no attack although the formula is satisfiable. The intended
   notion is presumably an execution of a subset of the steps, closed under each principal's order.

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
- [`Counterexample.lean`](RusinowitchTuruani2003/Counterexample.lean): Theorem 1 fails as printed.

```lean
theorem not_theorem1 : ¬ protocol.Theorem1 inv .charlie S₀ secret
```

Planned next: Lemma 4 and Theorem 1 under the missing condition, the bound on derivations
(Proposition 1) and the correctness of the 3-SAT reductions. Running time is not formalized.

## Modelling choices

- The atoms are split into names `N` and atomic keys `K`; the paper's `Atoms` is `N ⊕ K` and its
  `Keys` is `K`. Public-key encryption takes a key from `K`, symmetric encryption any message.
- A message is a term over the empty type of variables, so a ground substitution maps terms to
  messages.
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
