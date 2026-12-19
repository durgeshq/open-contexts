### Results

This proposed solution to Problem 45 is entirely AI-generated.

We use the equivalence of Lillystone, Wallman and Emerson to give a prepare–transform–measure task for which

$$
\omega_{\mathrm{NC}}=\frac56 \lt 1=\omega_{\mathrm{stab}}.
$$

A single qubit wins every round using only stabilizer states, Clifford unitaries and Pauli measurements. The noncontextual bound holds in every operational theory, irrespective of dimension. We give an eight-state classical model attaining it.

### Methods

Alice receives an axis $i$ from $X,Y,Z$ and a sign $s=\pm1$. Bob receives a Pauli $P$ from $I,X,Y,Z$ and a bit $f$. All four choices are uniform and independent. One system passes from Alice to Bob to Charlie. They share no randomness.

Alice prepares the eigenstate of $\sigma_i$ with eigenvalue $s$. Bob applies $P$ and, if $f=1$, follows it by the Hadamard $H$. Write

$$
H^f P\sigma_i P^\dagger (H^f)^\dagger=\eta\sigma_z.
$$

The referee tells Charlie only $z$. To win he must return $s\eta$. He simply measures $\sigma_z$. For instance, if Alice receives $(Z,+)$ and Bob applies $X$ followed by $H$, Charlie is asked about $X$ and should answer $-$.

We require that averaging over $s$ hide Alice's axis and averaging over $P$ hide Bob's bit. Alice's average is $I/2$. Both of Bob's averages are the completely depolarizing channel, even when tested with an ancilla.

How does the product of three signs enter a task in which Charlie is asked for only one? Choose one input sign for each axis. A Pauli preserves the product of the three required answers and the Hadamard reverses it. Thus any pair of Pauli labels, one from each branch, gives opposite answers on at least one question.

At a fixed outgoing hidden state the two error probabilities on that question add to one. Let $g$ be the minimum, over Paulis in the first branch, of the sum of its three errors. In the second branch this sum is at least $1-g$ for every Pauli. In a noncontextual model we can integrate $g$ and $1-g$ against the same averaged transition kernel, obtaining one. The bound holds for every choice of signs. Minimizing separately on each axis and using Alice's common average gives $6(1-\omega)\geq 1$.

For equality, Alice sends a triple of signs with the prescribed sign on her axis and two independent fair signs elsewhere. Bob updates the triple by the rule above. If $f=1$, he also reverses the outgoing $X$ sign. This restores the product, so both averages are uniform on the same four triples. Charlie reads the requested entry and errs precisely when $f=1$ and $i=Z$.

I asked OpenAI Codex to find a protocol and look for counterexamples. Codex developed the proof, wrote the paper and this summary, formalized the argument in Lean 4 and checked all 48 rounds in Python. I make no claim of independent human verification.

### Links

[Paper](OpenContexts45.pdf) · [Lean proof](OpenContexts45.lean#L135-L155) · [Verification notes](Verification.md) · [Check log](verification.txt)
