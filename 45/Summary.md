### Results

This proposed solution to Problem 45 is entirely AI-generated.

We use the equivalence of Lillystone, Wallman and Emerson to give a prepare–transform–measure task for which

$$
\omega_{\mathrm{NC}}=\frac{5}{6} \lt 1=\omega_{\mathrm{stab}}.
$$

Alice must hide her axis and Bob must hide his bit. In our protocol Bob applies a uniformly chosen Pauli to a single stabilizer qubit and, if his bit is $1$, then applies a Hadamard. Can Charlie tell whether Bob applied the Hadamard? The qubit and the referee's question together reveal nothing about the bit. Yet Charlie can give the required sign with certainty on all 48 inputs.

We prove that under these conditions every noncontextual strategy has average error at least $1/6$. This holds in every operational theory, irrespective of dimension. We allow arbitrary measurable spaces of hidden states and stochastic maps.

An eight-state classical register attains the bound, winning on 40 of the 48 inputs. It loses precisely when Alice's axis is $Z$ and Bob's bit is $1$. Dropping either hiding condition allows perfect classical play.

### Methods

Alice receives a Pauli axis $i$ and a sign $s=\pm1$. Bob receives a Pauli $P$ from $I,X,Y,Z$ and a bit $f$. All four are uniform and independent. One system passes from Alice to Bob to Charlie. They share no randomness.

Alice prepares the $s$ eigenstate of $\sigma_i$ and Bob applies $H^fP$. Write

$$
H^f P\sigma_i P^\dagger (H^f)^\dagger=\eta\sigma_z.
$$

The referee gives Charlie only the axis $z$. Measuring $\sigma_z$ returns the required sign $s\eta$.

If Alice gets $(X,+)$ and Bob does nothing, Charlie is asked about $X$ and should answer $+$. For $(Z,+)$ and $HX$, he gets the same question. This time he should answer $-$, since $XZX=-Z$ and $HZH=X$.

Averaging over $s$ gives $I/2$ for each $i$. Averaging over $P$ gives the same depolarizing channel for either bit, even with an ancilla. In both cases $z$ is uniform and the state averaged at fixed $z$ is $I/2$.

Choose one input sign for each axis and arrange the required answers in the order $X,Y,Z$. A Pauli changes two signs or none. The Hadamard interchanges $X$ and $Z$ and changes the sign of $Y$. Thus the products for $f=0$ and $f=1$ are opposite for any two Pauli labels $P,Q$. Some question requires opposite answers.

Fix the outgoing hidden state. The two error probabilities on that question add to one. Let $D_{f,P}$ be the sum of the three error probabilities. Then $D_{0,P}+D_{1,Q}\geq 1$ for every $P,Q$.

Put $g=\min_P D_{0,P}$. Then $D_{0,P}\geq g$ and $D_{1,Q}\geq 1-g$. By noncontextuality, Bob's two averaged kernels agree. Integrating both bounds against this common kernel gives a sum of one for every incoming hidden state.

Since this holds for every choice of signs, we can minimize over $s$ on each axis and use Alice's common average preparation. Averaging over three axes and two values of $f$ gives an error of at least $1/6$.

For equality, Alice sends a triple with $s$ on her axis and two independent fair signs elsewhere. Bob applies the sign rule above and, if $f=1$, also negates the outgoing $X$ entry. This restores the product, making both averages uniform on the same four triples. Charlie reads the requested entry.

OpenAI Codex developed the protocol and proof, looked for counterexamples, wrote the paper and summary, formalized the main result in Lean 4 and checked all 48 inputs in Python. I make no claim of independent human verification.

### Links

[Paper](OpenContexts45.pdf) · [Lean proof](OpenContexts45.lean#L135-L155) · [Verification notes](Verification.md) · [Check log](verification.txt)
