# Checking the argument for Problem 45

**The argument, paper and checks are entirely AI-generated.** OpenAI Codex carried out the work. The checks below make the proposed solution reproducible. Independent human review is still needed.

[Problem statement](https://www.open-contexts.com/problems/protocols-powered-by-transformation-contextuality) · [Paper](OpenContexts45.pdf) · [Lean theorem](OpenContexts45.lean#L135-L145) · [Build instructions](README.md#checking-the-proof) · [Log](verification.txt)

We used the statement dated 2 December 2026. Two details matter. The referee may choose Charlie's question conditional on Alice's and Bob's inputs. The problem also permits hiding conditions on Alice's preparations. Both are used in this task.

## Are the same rounds scored on the two sides?

Yes. [The scoring rule](Protocol.lean#L27-L61) gives $(i,s)$ probability $1/6$ and $(f,P)$ probability $1/8$, independently. It sums over the three possible questions. Only the question in the second table has nonzero weight. Extending the target to the other two questions has no effect on the score.

The [question and target](Bound.lean#L21-L34) use false for $+1$ and true for $-1$. The masks 00, 01, 10 and 11 stand for $I,X,Y,Z$ respectively. The two bits record sign changes on $X$ and $Y$. Their exclusive or records the sign change on $Z$. [The parity encoding](Protocol.lean#L18-L25) checks that using three fair bits and their parity gives the same eight labels for Bob.

Compare [the two behaviors](Protocol.lean#L90-L140). Charlie receives a question and the outgoing state. He has no access to the two earlier inputs. The theorems `Devices.score_eq` and `quantum_average` reduce the referee's score to the two averages over 48 rounds used in [the comparison](OpenContexts45.lean#L16-L32).

## Where does noncontextuality enter?

An ontological model represents preparation, transformation and measurement by a probability law, a stochastic kernel and response probabilities. It represents random mixtures by convex combinations. [Generalized noncontextuality](https://doi.org/10.1103/PhysRevA.71.052108) identifies the representations of operationally equivalent procedures. Applying this to the two preparation predicates and Bob's bit gives exactly the equalities used for the upper bound.

[Devices.Hides](Protocol.lean#L79-L120) writes these equalities as conditional probabilities of measurable events. For example, given $i\ne X$, the axes $Y,Z$ are equally likely. Thus the two sides of Alice's first equality have weights $1/2$ and $1/4$ per signed input, respectively. The lemma [hide_two_predicates](Rules.lean#L70-L75) shows why the two predicates force a common sign average. Bob's two mixtures agree for **each incoming state**, after averaging over the four Paulis.

This is the interpretation of operational equivalence used in the proof. Lean starts from the resulting equalities of conditional laws. The [model for the upper bound](Bound.lean#L56-L65) permits arbitrary measurable spaces, stochastic transitions and random responses. Further identities in an operational theory can only restrict this class. For the lower bound we can choose the full classical theory on eight states, with all preparations, stochastic maps and effects. Equality of the classical representations then respects every operational equivalence.

## Why is taking the minimum legitimate?

In [Lemma 3.1](Result.md#the-noncontextual-bound) the two Pauli labels $P,Q$ are arbitrary. The six errors obey $D_{0,P}(v)+D_{1,Q}(v)\geq 1$ for the same outgoing state $v$. Yet the two kernels assigning probabilities to $v$ may be different.

Choose $g(v)=\min_P D_{0,P}(v)$. We can integrate $g$ against each kernel in the first list and $1-g$ against each kernel in the second. Only now do we equate the averaged kernels. The function $1-g$ need not be positive. It is integrable and bounds the second loss from below. See [floor_ge and branches](Bound.lean#L129-L177).

The resulting inequality holds for every choice of three signs. At a fixed input state we can choose the sign minimizing the loss for each axis separately. These are three possible inputs to Alice. No simultaneous measurement is assumed. The minima are over finite families of bounded measurable functions, so they are measurable and integrable. [The last averaging step](Bound.lean#L220-L264) uses the common preparation law.

In the paper $L$ averages over the four Pauli labels. In Lean `loss` sums over them, so [`input_bound`](Bound.lean#L191-L196) gives a lower bound of four. The sum of the two preparation laws has mass two. This gives at least eight units of error in 48 rounds, hence at most $5/6$ success.

## Does the qubit satisfy the constraints?

[Qubit.lean](Qubit.lean) uses the complex $2\times2$ Pauli matrices and the normalized Hadamard. The lemmas `proj_valid`, `proj_sq`, `eigenstate` and `complete` check the eigenprojectors and their sums. The lemmas `unitary` and `clifford` check the gates. [The full Born table](OpenContexts45.lean#L79-L90) includes both outcomes on the two questions of probability zero.

The order matters. Acting on the positive $Z$ eigenstate, $HX$ gives the negative $X$ eigenstate, whereas $XH$ gives the positive one. Reversing the order gives eight incorrect answers in 48 rounds.

The identity [twirl](Qubit.lean#L178-L190) holds on every complex matrix, including an off-diagonal block of a joint state. [ancilla](Qubit.lean#L196-L227) uses the Kronecker product of the gate with the identity on an arbitrary finite reference. [reference](OpenContexts45.lean#L34-L53) proves the entrywise formula with no restriction on the index set. For a general reference Hilbert space, take matrix elements between any two reference vectors. These determine the joint operator. This last interpretation is the usual operator argument.

For either bit the question is a permutation of the input axis. In particular the question is uniform. The theorem [conditioned](OpenContexts45.lean#L59-L76) shows that even after fixing the question and the bit, the averaged qubit state is $I/2$.

## What happens if we change the rules?

- **Omit the last sign change in the eight-state strategy.** The score becomes one, but the two mixtures have disjoint supports. [The corrected strategy](Attainment.lean#L48-L83) makes them equal on every input and loses precisely when $f=1$ and $i=Z$.
- **Remove Alice's conditions.** She can send her whole input. [The construction in the paper](Result.md#why-impose-the-condition-on-alice) then wins every round while hiding Bob's bit.
- **Retain just one predicate, say $i=h$.** Alice can record an omitted axis $k$ distinct from both $h$ and $i$. If $i=h$, she chooses between the other two axes uniformly. Otherwise $k$ is forced. She also sends the sign triple of the eight-state strategy. Conditional on either truth value, $k$ is uniform on the same two axes and the sign triple is uniform and independent of $k$. Bob moves the extra sign change to the output corresponding to $k$. It restores the product without changing the answer. The two mixtures agree for every input register. This gives perfect play with a larger classical register.

The [Python checks](check.py) test these changes. They also compute all 288 Born probabilities directly from matrices and check the channel identity on a matrix basis. The optional linear program optimizes a finite model with eight states on either side. These checks supplement the proof for arbitrary measurable spaces.

## What the formal checks establish

[ParityGame.solution](OpenContexts45.lean#L135-L145) gives the maximum of the stochastic scores, the score of the eight-state register and the score of the stabilizer protocol. [operational_supremum](OpenContexts45.lean#L147-L155) applies to any set of scores contained in those stochastic scores and containing the register's score. The two inclusions are justified above.

The [verification log](verification.txt) records 32 named results and the replay of all six project modules. The [export script](../verify_kernels.py) also checks the selected theorems and their dependencies with six programs. These are checks of the formal statements. They cannot decide whether the physical interpretation is the intended one or whether the result has appeared elsewhere.
