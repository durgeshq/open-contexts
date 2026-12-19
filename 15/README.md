# A cyclic test for transformation contextuality in dimensions two and higher

**This proposed solution is entirely AI-generated.** OpenAI Codex developed the argument, wrote the paper and produced the Lean proofs and Python checks. No independent human verification is claimed.

In [Problem 15](https://www.open-contexts.com/problems/transformation-contextuality-in-higher-dimensions), Rafael Wagner asks whether one can give a transformation noncontextuality inequality which can be violated in dimension $d$ and in no smaller dimension.

[Summary](Summary.md) · [Paper](OpenContexts15.pdf) · [Read online](Result.md) · [LaTeX](Manuscript.tex) · [Lean theorem](OpenContexts15.lean#L75-L88)

## Why three dimensions?

Suppose we have two lists of transformations with the same average. Each list is labeled $0,1,2$. We apply one transformation to a fixed state and make one of two measurements. The choices are uniform and independent.

The first measurement is asked for the label $a$. The second is also asked for $a$, except that on the first list it is asked for $a-1$ modulo three. For instance, for label zero on the first list, the two required answers are $0$ and $2$.

| Model or system | Probability of a correct answer |
| --- | --- |
| Any qubit implementation | At most $2/3$ |
| Best noncontextual model | $3/4$ |
| Our qutrit construction | $(4+2\sqrt{3})/9$, about $0.829345$ |

For $d$ outcomes we use $m=\max\lbrace 2,\lceil d/2\rceil\rbrace$ lists. A $k$-dimensional system succeeds with probability at most $k/d$. We choose $m$ so that when $k\lt d$ this bound is at most the noncontextual bound. The [Fourier construction](Result.md#a-quantum-realization) gives a strict violation in dimension $d$.

## What is deleted in condition (ii)?

We keep the preparation and effect lists fixed and remove the identities among transformations. A classical register can then store both the list and the label. This gives a model for every conditional probability table.

There is a different question one can ask. What if the transformed states are themselves taken as preparations and we retain the equality of their averages? In that experiment every violating table is preparation contextual. [Remark 3.1](Result.md#the-role-of-the-transformations) gives the argument. The proposed solution concerns the deletion specified in condition (ii).

## Checking the proof

[Verification notes](Verification.md) · [Recorded checks](verification.txt) · [Channels and the model after deletion](Channels.lean) · [Main theorem](OpenContexts15.lean#L75-L88)

The theorem `CycleWitness.solution` uses one scoring rule for the noncontextual bound, the quantum construction and the exclusion of smaller dimensions. The theorem `retained_preparations` covers the alternative in Remark 3.1.

With Lean installed through elan, run the following from this directory. The project pins Lean 4.36.0 and the Mathlib revision.

```sh
lake exe cache get
lake --wfail build
for module in Cycle Advantage Dimension Game Kernels ClassicalModels Phase Waves Construction Channels OneDimension OpenContexts15
do
  lake env leanchecker --verbose "$module" || exit 1
done
```

To check the exported theorems with the six programs bundled with this Lean release, run `lake env python3 ../verify_kernels.py`. The [script](../verify_kernels.py) checks the theorem names and axioms in the export before running the programs one at a time.

The [finite checks](check.py) use Python 3.10 or later and NumPy. The optional linear programs also use SciPy.

```sh
python3 check.py
python3 check.py --lp
```

To typeset the paper, run `pdflatex Manuscript.tex` twice with a TeX Live installation that includes NewTX and Open Sans.

## References

We use the framework of [Schmid and collaborators](https://quantum-journal.org/papers/q-2026-10-27-2250/) and adapt the phases in the chained correlations of [Barrett, Kent and Pironio](https://arxiv.org/abs/quant-ph/0605182).
