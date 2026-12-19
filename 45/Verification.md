# How the proof matches Problem 45

The [problem](https://www.open-contexts.com/problems/protocols-powered-by-transformation-contextuality) was posed by Roberto Baldijão, Lorenzo Catani and Ricardo Faleiro. The version checked here was dated 2 December 2026. [The paper](OpenContexts45.pdf) is self-contained. This note explains what is encoded in Lean and how to check the encoding against the problem.

## Where to start a human review

OpenAI Codex proposed the argument, wrote the paper and the code, and ran the checks. I asked it to look for counterexamples and to test the formalisation against the question. These checks do not give an independent human endorsement.

1. Compare the two tables with [the question and target](Bound.lean#L21-L34). Then check [the model](Bound.lean#L56-L65). In particular, `hideBit` equates the two **sums** for each incoming state. It does not identify individual gates.
2. Compare [the classical success probability](Rules.lean#L16-L24) with [the Born probability and the comparison theorem](OpenContexts45.lean#L15-L29). Both expressions use exactly the same 48 inputs.
3. Check [the matrices and gate order](Qubit.lean#L23-L43), [the channel identity](Qubit.lean#L178-L181) and [its extension to an ancilla](Qubit.lean#L202-L217). The gate acts on the qubit and the identity acts on the reference system.
4. In [the eight-state strategy](Attainment.lean#L48-L74), locate the second sign change. Removing it makes the score one but breaks the channel identity.

The [log](verification.txt) reports axiom dependencies for 16 named results. Lean checks the statements as encoded. The central question for a reader is whether the model and the two scores express the operational task described in the paper.

## The game

| Requirement | Where it enters |
| --- | --- |
| Independent inputs to Alice and Bob | Alice has six equally likely labels and Bob has eight. [Rules.lean](Rules.lean) defines the direct average of the 48 conditional success probabilities. The theorem `score_eq_win` shows that this is exactly the score used in the proof. |
| A possibly conditional question and a fixed target | [Bound.lean](Bound.lean) defines `question` and `target`. The conditional distribution is concentrated on the question in the second table of the paper. Its target can be used unchanged on the other questions of probability zero. |
| One system, no shared randomness | Alice chooses the input state from her preparation law. A stochastic kernel, given only that state and Bob's input, produces the output state. Charlie's response has just two arguments, the question and the output state. In the attaining strategy only Alice needs private randomness. |
| Bob hides a binary function of his input | For either bit the Pauli is uniform. The two averages of the transformations must be equivalent as channels. In a noncontextual model this requires equality of the two averages of kernels at each input. This is `Model.hideBit` after multiplication by four. |
| Permitted constraints on Alice | Hiding the two binary predicates in the paper gives one common average for all three axes. See `hide_two_predicates` in [Rules.lean](Rules.lean). The equation `Model.hideAxis` clears a common denominator of two. |
| A stabilizer-only implementation | [Qubit.lean](Qubit.lean) uses the complex Pauli matrices and the normalized Hadamard. The lemmas `proj_valid`, `proj_sq`, `eigenstate` and `complete` check the preparations and measurements. The results `unitary` and `clifford` check the gates and their action on signed Paulis. |
| Operational equivalence with a reference system | `twirl` holds on **every** complex two-by-two matrix. `ancilla` proves equality for the Kronecker product with the identity on an arbitrary finite index type. For any larger reference, testing between any two reference vectors reduces to the same two-by-two matrix identity. |
| A theory-independent strict inequality | [Bound.lean](Bound.lean) proves `noncontextual_bound` with arbitrary measurable input and output spaces. [Attainment.lean](Attainment.lean) constructs the matching model. [OpenContexts45.lean](OpenContexts45.lean) compares the resulting scores with the qubit score. |

## Conventions worth checking

The Boolean value false represents $+1$ and true represents $-1$. The masks 00, 01, 10 and 11 represent $I,X,Y,Z$, respectively. The mask records the signs on $X,Y$. The sign on $Z$ is their product, represented by exclusive or. On the Hadamard branch the $X$ and $Z$ questions are interchanged. Only the $Y$ sign is reversed.

The order matters. For example, $HX$ maps the positive $Z$ eigenstate to the negative $X$ eigenstate, whereas $XH$ maps it to the positive $X$ eigenstate. In the first expression $X$ acts first. Reversing the order spoils eight of the 48 scored rounds.

For a general noncontextual strategy, the conditional probability of an answer is given by the preparation, the transition and the response in succession. Classical randomization is represented by convex mixing. These are the usual assumptions of a [generalized-noncontextual ontological model](https://doi.org/10.1103/PhysRevA.71.052108). Any further operational identities can only restrict the strategies used for the upper bound. To attain the bound, one can use the full classical theory of an eight-valued register. Its ordinary states, stochastic maps and effects represent all operational identities faithfully.

## Three possible objections

**Do the two branches use the same Pauli or the same hidden state?** The pointwise inequality holds for every pair of Pauli labels. A lower bound common to all four first-branch labels can be integrated against the first mixture. Its complement can be integrated against the second mixture. Only the averaged kernels are identified. No equality between individual kernels is used.

**Does the proof assign a simultaneous value to three incompatible observables?** A triple of signs is used to index three possible inputs. Since the inequality holds for every triple, each sign can be chosen to minimize the corresponding loss. Only then are the three minima integrated against the common input law. No joint measurement or deterministic response is assumed.

**Can Charlie learn the bit by combining the question with the system?** Each question has probability one third for either bit. Given the question and bit, the input axis is fixed, while the sign and Pauli remain independent and uniform. The averaged preparation and transformation are therefore independent of the bit. So is their composition.

## What happens if one weakens the task?

- Removing Bob's equivalence lets the classical device omit its final sign change and win with certainty.
- Removing the condition on Alice lets her send her entire input. The end of the paper constructs Bob's perfect response while keeping his mixtures equal.
- Even hiding only one predicate of the form “is the axis $h$?” is insufficient. Alice records an omitted axis $k$ different from $h$ and her actual axis $i$. If $i=h$, she chooses uniformly between the other two axes. Otherwise the remaining axis is forced. She also sends a sign triple as in the attaining model. Averaging over the input sign makes the triple uniform, and the omitted axis is uniform on the two choices conditional on either truth value. Bob makes the extra sign change on the output corresponding to $k$. This preserves the parity of the triple and never changes the requested answer. The two averaged maps coincide on each input register. This construction uses one larger classical register, which the dimension-free comparison permits.

## Reproduction and limits

The [build instructions](README.md) use the exact Lean toolchain and pinned Mathlib commit. The local build and declaration replay used that revision from an existing dependency cache. The listed theorems depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. [Verification output](verification.txt) also records a finite enumeration and an optional numerical linear program. The latter uses an eight-valued register on each side of the transformation. The theorem for arbitrary spaces is proved in Lean.

The mathematical interpretation of the operational assumptions remains a matter for readers. Lean does not establish priority, independent human endorsement or acceptance by OpenContexts.
