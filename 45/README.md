# A parity-oblivious task for a single qubit

**This proposed solution is entirely AI-generated.** OpenAI Codex developed the argument, wrote the paper and produced the Lean proofs and Python checks. No independent human verification is claimed.

In [Problem 45](https://www.open-contexts.com/problems/protocols-powered-by-transformation-contextuality), Roberto Baldijão, Lorenzo Catani and Ricardo Faleiro ask whether one can use the equivalence of Lillystone, Wallman and Emerson to give a task in which a stabilizer qubit outperforms every noncontextual model.

[Summary](Summary.md) · [Paper](OpenContexts45.pdf) · [Read online](Result.md) · [LaTeX](Manuscript.tex) · [Lean theorem](OpenContexts45.lean#L135-L145)

## What does Charlie have to do?

Alice is given a sign on one of three axes. She sends a qubit to Bob who applies a Pauli and, possibly, a Hadamard. Charlie receives the qubit and a question from the referee.

Suppose Charlie is asked about $X$. If Alice was given $(X,+)$ and Bob did nothing, Charlie should answer $+$. If Alice was given $(Z,+)$ and Bob applied $X$ followed by $H$, Charlie should answer $-$. How does Charlie distinguish the two cases?

He measures $X$. In the first case he receives the positive $X$ eigenstate. In the second case he receives the negative one, since $HZH=X$ and $XZX=-Z$. The [two tables in the paper](Result.md#the-task) specify all 48 cases. Measuring the indicated Pauli always gives the right answer.

## Why is there a bound?

Averaging over Alice's sign hides her axis. Averaging over Bob's Pauli hides whether he applied the Hadamard, even in an experiment with an ancilla. The referee can use Alice's axis and Bob's bit in choosing the question. Only one system passes between the parties and they share no randomness.

The product of the three required signs changes when the Hadamard is included. Thus for any two Pauli labels, one on each side of the equivalence, some question requires opposite answers. [Lemma 3.1 and the two averages](Result.md#the-noncontextual-bound) turn this observation into the bound $5/6$. An [eight-state classical register](Result.md#attaining-the-bound) attains it.

## Checking the proof

[Verification notes](Verification.md) · [Recorded checks](verification.txt) · [The referee and the two hiding conditions](Protocol.lean) · [Main theorem](OpenContexts45.lean#L135-L145)

The theorem `ParityGame.solution` gives the two scores. The theorem `operational_supremum` states the assumptions needed to pass from the stochastic models to the operational question.

With Lean installed through elan, run the following from this directory. The project pins Lean 4.36.0 and the Mathlib revision.

```sh
lake exe cache get
lake --wfail build
for module in Bound Rules Attainment Qubit Protocol OpenContexts45
do
  lake env leanchecker --verbose "$module" || exit 1
done
```

To check the exported theorems with the six programs bundled with this Lean release, run `lake env python3 ../verify_kernels.py`. The [script](../verify_kernels.py) checks the theorem names and axioms in the export before running the programs one at a time.

The [finite checks](check.py) use Python 3.10 or later. The optional linear program also uses SciPy and NumPy.

```sh
python3 check.py
python3 check.py --lp
```

To typeset the paper, run `pdflatex Manuscript.tex` twice with a TeX Live installation that includes NewTX and Open Sans.

## References

The construction uses the observation of [Lillystone, Wallman and Emerson](https://doi.org/10.1103/PhysRevLett.122.140405) and [Spekkens' definition of noncontextuality](https://doi.org/10.1103/PhysRevA.71.052108).
