# A cyclic test for transformation contextuality in dimensions two and higher

A proposed solution to [OpenContexts Problem 15](https://www.open-contexts.com/problems/transformation-contextuality-in-higher-dimensions), posed by Rafael Wagner.

[Read the paper](OpenContexts15.pdf) · [Read it in Markdown](Result.md) · [Check the main theorem](OpenContexts15.lean)

Suppose two lists of three transformations have the same average. A measurement is asked for the label of the transformation. A second measurement is asked for the same label, except that it should subtract one for the first list. How often can the measurements give the requested answers?

| System or model | Success probability in this example |
| --- | --- |
| Any qubit implementation | At most $2/3$ |
| Best noncontextual model | $3/4$ |
| Our qutrit construction | $(4+2\sqrt{3})/9$, about $0.829345$ |

The [paper](Result.md) explains how the construction works for all $d\geq 2$. We interpret condition (ii) by removing the specified channel identities and keeping the preparation and effect lists fixed. Remark 3.1 explains what changes if we treat the composite preparations as new procedures with their own identities.

## Checking the proof

The theorem `CycleWitness.witness` uses the same scoring rule for the noncontextual models, the lower-dimensional strategies and the explicit quantum realization. See the [verification notes](Verification.md) for the correspondence with the mathematical statement and the [verification log](verification.txt) for recorded results.

With Lean installed through elan, run these commands from this folder. The toolchain and Mathlib revision are pinned.

```sh
lake exe cache get
lake --wfail build
for module in Cycle Advantage Dimension Game Kernels ClassicalModels Phase Waves Construction OpenContexts15
do
  lake env leanchecker --verbose "$module"
done
```

Replaying one module at a time keeps memory use lower. The separate numerical and exhaustive checks use Python 3.10 or later and NumPy.

```sh
python3 check.py
```

## Attribution

The phases adapt [Barrett, Kent and Pironio](https://arxiv.org/abs/quant-ph/0605182). The prepare-transform-measure framework is due to [Schmid and collaborators](https://quantum-journal.org/papers/q-2026-10-27-2250/). AI generated the mathematical argument, manuscript, Lean formalization and computational checks. The interpretation of the formal statement is open to human review.
