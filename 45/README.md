# A parity-oblivious task for a single qubit

**This proposed solution was generated entirely by AI.** OpenAI Codex developed the argument, wrote this account and produced the Lean proofs and Python checks. No independent human verification is claimed.

Roberto Baldijão, Lorenzo Catani and Ricardo Faleiro ask in [Problem 45](https://www.open-contexts.com/problems/protocols-powered-by-transformation-contextuality) whether the equivalence of Lillystone, Wallman and Emerson can be used to give a task in which a single stabilizer qubit outperforms every noncontextual model.

[Summary](Summary.md) · [Read the paper](OpenContexts45.pdf) · [Read it in Markdown](Result.md) · [Check the main theorem](OpenContexts45.lean)

Suppose Charlie is asked about $X$. If Bob did nothing, Charlie should return the sign Alice was given for $X$. If Bob applied $X$ followed by a Hadamard, Charlie should return the opposite of the sign Alice was given for $Z$. How is Charlie to decide which answer to give?

He simply measures $X$ on the qubit he receives. We show how to choose the other questions so that the same prescription works in every case. The best a noncontextual model can do, in any dimension, is $5/6$. We give an eight-state model attaining the bound.

## What the proof uses

- Alice's preparations have the same average over the two signs for all three axes.
- Bob's uniform mixtures of transformations, with and without the Hadamard, are operationally equivalent, even in an experiment with an ancilla.
- The referee can choose Charlie's question as a function of the other inputs. One system travels from Alice to Bob to Charlie, and the parties have no shared randomness.

The [statement and proof](Result.md) give the entire task, including the winning rule. The [verification notes](Verification.md) explain how the formal statements correspond to the problem.

## Checking the proof

The files pin Lean 4.36.0 and Mathlib. From this directory, with Lean installed through elan, run

```sh
lake exe cache get
lake --wfail build
lake env leanchecker --verbose Bound Rules Attainment Qubit OpenContexts45
```

The main theorem is `ParityGame.comparison`. It compares the average success probabilities of an arbitrary noncontextual model, an explicit model with eight states, and the qubit protocol. The statement about the channel with an ancilla is `ParityGame.Qubit.ancilla`.

The [finite checks](check.py) run with Python 3.10 or later. The second command adds a numerical linear program and requires SciPy and NumPy.

```sh
python3 check.py
python3 check.py --lp
```

## Attribution

This construction uses the observation of [Lillystone, Wallman and Emerson](https://doi.org/10.1103/PhysRevLett.122.140405) about Pauli and Hadamard conjugation and the framework of [Spekkens](https://doi.org/10.1103/PhysRevA.71.052108).
