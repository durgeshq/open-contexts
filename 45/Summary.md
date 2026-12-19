### Results

This proposed solution to Problem 45 is entirely AI-generated.

We use the Pauli and Hadamard equivalence of Lillystone, Wallman and Emerson to give a prepare–transform–measure task for which

$$
\omega_{\mathrm{NC}}=\frac{5}{6} \lt 1=\omega_{\mathrm{stab}}.
$$

A single qubit wins every round using only stabilizer states, Clifford unitaries and Pauli measurements. The noncontextual bound holds in every operational theory, irrespective of dimension. An eight-state classical strategy attains it.

### Methods

Alice receives a Pauli axis $i$ and a sign $s=\pm1$. Bob receives a Pauli $P$ from $I,X,Y,Z$ and a bit $f$. All four choices are uniform and independent. One system passes from Alice to Bob to Charlie. They share no randomness.

Alice prepares the eigenstate of $\sigma_i$ with eigenvalue $s$. Bob applies $P$ and, if $f=1$, follows it by the Hadamard $H$. Write

$$
H^f P\sigma_i P^\dagger (H^f)^\dagger=\eta\sigma_z,
$$

where $z$ is the resulting axis and $\eta=\pm1$. The referee tells Charlie only $z$. To win, he must return $s\eta$. Measuring $\sigma_z$ gives precisely this answer.

If Alice receives $(X,+)$ and Bob does nothing, Charlie is asked about $X$ and should answer $+$. If Alice receives $(Z,+)$ and Bob applies $X$ followed by $H$, Charlie gets the same question. This time he should answer $-$, since $XZX=-Z$ and $HZH=X$.

We require that averaging over $s$ hide Alice's axis and averaging over $P$ hide Bob's bit. For the qubit these averages are $I/2$ and the completely depolarizing channel, respectively. The channel identity holds even with an ancilla.

Why consider three signs when Charlie is asked for only one? Choose one input sign for each axis and arrange the three required answers in the order $X,Y,Z$. A Pauli changes either two signs or none. The Hadamard interchanges $X$ and $Z$ and changes the sign of $Y$. Thus for any two Pauli labels, one for each value of $f$, the products are opposite. Some question must require opposite answers.

Fix the hidden state reaching Charlie. On that question the two error probabilities add to one. Let $D_{f,P}$ be the sum of the three error probabilities. We have $D_{0,P}+D_{1,Q}\geq 1$ for every $P,Q$.

Bob's individual transition kernels may differ. Noncontextuality equates their averages over the Paulis for the two values of $f$. Put $g=\min_P D_{0,P}$. Each sum for $f=0$ is at least $g$ and each sum for $f=1$ is at least $1-g$. Integrating both bounds against the same averaged kernel gives a sum of one for every incoming hidden state.

This holds for every choice of signs. We may therefore minimize over the sign on each axis separately and use Alice's common average preparation. We have summed over three axes and two values of $f$. Dividing by six gives an average error of at least $1/6$.

For equality, Alice sends a triple of signs with the prescribed sign on her axis and two independent fair signs elsewhere. Bob updates the triple by the rule above. If $f=1$, he also reverses the outgoing $X$ sign. This restores the product, so for each input triple both averages are uniform on the same four triples. Charlie reads the requested entry and errs precisely when $f=1$ and $i=Z$.

I asked OpenAI Codex to look for counterexamples. Codex developed the protocol and proof, wrote the paper and this summary, formalized the argument in Lean 4 and checked all 48 rounds in Python. I make no claim of independent human verification.

### Links

[Paper](OpenContexts45.pdf) · [Lean proof](OpenContexts45.lean#L135-L155) · [Verification notes](Verification.md) · [Check log](verification.txt)
