# A parity-oblivious task for a single qubit

A proposed solution to [OpenContexts Problem 45](https://www.open-contexts.com/problems/protocols-powered-by-transformation-contextuality), posed by Roberto Baldijão, Lorenzo Catani and Ricardo Faleiro.

[Read the paper](OpenContexts45.pdf) · [Read it in Markdown](Result.md) · [Check the main theorem](OpenContexts45.lean)

Suppose Charlie is asked about $X$. If Bob applied the identity, the answer is the sign Alice was given for $X$. If Bob applied $X$ followed by a Hadamard, the answer is the opposite of the sign Alice was given for $Z$. Charlie receives the same question in both cases.

We show how to arrange the other questions so that a single stabilizer qubit suffices to win every round. A noncontextual strategy, in any dimension, wins at most five times in six on average. The bound is attained.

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

This construction uses the observation of [Lillystone, Wallman and Emerson](https://doi.org/10.1103/PhysRevLett.122.140405) about Pauli and Hadamard conjugation and the framework of [Spekkens](https://doi.org/10.1103/PhysRevA.71.052108). AI generated the candidate argument, exposition, Lean formalization and computational checks. The correspondence between the formal statement and the physical problem is open to human review.
