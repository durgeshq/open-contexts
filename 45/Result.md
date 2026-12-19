## A parity-oblivious task for a single qubit

**This proposed solution is entirely AI-generated.** OpenAI Codex developed the argument, wrote the paper and produced the Lean proofs and Python checks. No independent human verification is claimed.

Conjugating $X,Y,Z$ by a Pauli changes either two of their signs or none of them. Conjugating by the Hadamard interchanges $X$ and $Z$ and changes the sign of $Y$. Thus the first operation preserves the product of the three signs and the second reverses it. How can we use this observation of [Lillystone, Wallman and Emerson](https://doi.org/10.1103/PhysRevLett.122.140405) if Charlie is asked for only one sign?

**Proposition.** There is a task with the Pauli and Hadamard equivalence of [Problem 45](https://www.open-contexts.com/problems/protocols-powered-by-transformation-contextuality) in which one stabilizer qubit wins with probability one. Every noncontextual strategy in any operational theory, irrespective of dimension, wins with probability at most $5/6$. An eight-state classical register attains the bound.

### The task

Alice is given an axis $i\in\lbrace X,Y,Z\rbrace$ and a sign $s\in\lbrace +1,-1\rbrace$. Bob is given a bit $f$ and a label $P\in\lbrace I,X,Y,Z\rbrace$. All four choices are uniform and independent. Alice passes one system to Bob who, in turn, passes it to Charlie. They share no randomness and pass no other information.

Write $\sigma_i$ for the Pauli on axis $i$. Let $a_i(P)$ be the sign given by $P\sigma_iP^\dagger=a_i(P)\sigma_i$. We have

$$
\begin{array}{c|rrr}
P & X&Y&Z\\
\hline
I &+&+&+\\
X &+&-&-\\
Y &-&+&-\\
Z &-&-&+
\end{array}
$$

Put $r=s\thinspace{}a_i(P)$. Each entry in the following table is a pair $(z,t)$. The referee gives Charlie just $z$. Charlie wins if he returns $t$. Let $\omega$ be his probability of winning, averaged over the 48 inputs.

$$
\begin{array}{c|ccc}
&i=X&i=Y&i=Z\\
\hline
f=0 &(X,r)&(Y,r)&(Z,r)\\
f=1 &(Z,r)&(Y,-r)&(X,r)
\end{array}
$$

**Example 1.1.** Suppose Alice is given $(X,+)$ and Bob $(0,I)$. Charlie is asked about $X$ and should answer $+$. Now give Alice $(Z,+)$ and Bob $(1,X)$. Notice that Charlie is again asked about $X$. This time he should answer $-$, since $XZX=-Z$ and $HZH=X$.

Write $A_{i,s}$ for Alice's preparation and $T_{f,P}$ for Bob's transformation. We require

$$
\begin{aligned}
\tfrac12(A_{X,+}+A_{X,-})&\simeq\tfrac12(A_{Y,+}+A_{Y,-})
\simeq\tfrac12(A_{Z,+}+A_{Z,-}),\\
\tfrac14\sum_P T_{0,P}&\simeq\tfrac14\sum_P T_{1,P}.
\end{aligned}
$$

Here $\simeq$ denotes operational equivalence. Write $B_i$ for the average of Alice's two preparations on axis $i$. Hiding the two predicates $i=X$ and $i=Y$ separately gives $B_X\simeq (B_Y+B_Z)/2$ and $B_Y\simeq (B_X+B_Z)/2$. These two equations say precisely that the three averages agree.

Bob's condition hides $f$ on averaging over $P$, even in the presence of an ancilla.

### A single qubit suffices

Alice prepares the eigenstate of $\sigma_i$ with eigenvalue $s$. Bob applies $P$ and, if $f=1$, follows it by $H$. Charlie measures $\sigma_z$. For each entry $(z,t)$ of the table,

$$
H^fP\thinspace{}\frac{I+s\sigma_i}{2}\thinspace{}P^\dagger(H^f)^\dagger=\frac{I+t\sigma_z}{2}.
$$

Thus Charlie always wins. Alice's average is $I/2$. Averaging over the Paulis fixes $I$ and annihilates $X,Y,Z$. Applied to the qubit of a joint state $R$, this gives $(I/2)\otimes\operatorname{Tr}_{\mathrm{qubit}}R$, unchanged by conjugation on the qubit by $H$. We have used only stabilizer states, Clifford unitaries and Pauli measurements.

### The noncontextual bound

Let $u$ and $v$ be the hidden states before and after Bob acts in a generalized-noncontextual model. Write $\mu_{i,s}$ for Alice's probability law and $K_{f,P}$ for Bob's transition kernel. Since randomization is represented by taking mixtures, the two operational equivalences give

$$
\tfrac12(\mu_{i,+}+\mu_{i,-})=\mu,\qquad
\tfrac14\sum_P K_{f,P}(\cdot\mid u)=K(\cdot\mid u),
$$

where the averages are independent of $i$ and $f$, respectively. No restriction is placed on the size of either space.

**Lemma 3.1.** Choose three signs $s_X,s_Y,s_Z$, one for each possible input axis. For any pair $P,Q$ there is a question on which $(0,P)$ and $(1,Q)$ require opposite answers.

**Proof.** Arrange the required answers in Charlie's order $X,Y,Z$. Their products are $s_Xs_Ys_Z$ and $-s_Xs_Ys_Z$. Indeed, each Pauli row has product $+1$ and the interchange of two entries preserves the product. The minus sign on $Y$ reverses it. Thus the triples differ in at least one place.

Fix $v$. On the question in the lemma, if Charlie answers $+$ with probability $p$, the two errors add to $(1-p)+p=1$. Let $e_{i,s,f,P}(v)$ be the error probability and put $D_{f,P}(v)=\sum_i e_{i,s_i,f,P}(v)$. We have

$$
D_{0,P}(v)+D_{1,Q}(v)\geq 1 \qquad\text{for all } P,Q.
$$

**Averaging over Bob's inputs.** The individual kernels may differ. Put $g(v)=\min_P D_{0,P}(v)$. Then $D_{0,P}\geq g$ for every $P$, and $D_{1,Q}\geq 1-g$ for every $Q$. We can now use the common average at each $u$ to obtain

$$
\frac14\sum_{f,P}\int D_{f,P}(v)\thinspace{}K_{f,P}(dv\mid u)
\geq\int g(v)\thinspace{}K(dv\mid u)+\int(1-g(v))\thinspace{}K(dv\mid u)=1.
$$

**Averaging over Alice's inputs.** Put

$$
L_{i,s}(u)=\tfrac14\sum_{f,P}\int e_{i,s,f,P}(v)\thinspace{}K_{f,P}(dv\mid u).
$$

We have just shown that $\sum_i L_{i,s_i}(u)\geq 1$ for every choice of signs. Taking $m_i(u)=\min_s L_{i,s}(u)$ gives $\sum_i m_i(u)\geq 1$. We still have to average over the three axes and the two values of $f$. Hence

$$
6(1-\omega)=\sum_i\tfrac12\sum_s\int L_{i,s}(u)\thinspace{}\mu_{i,s}(du)
\geq\sum_i\int m_i(u)\thinspace{}\mu(du)\geq 1.
$$

Thus $\omega\leq 5/6$. The three signs in Lemma 3.1 index possible inputs to Alice. We have made no assumption that a hidden state assigns values to all three observables.

### Attaining the bound

Alice sends a triple $u$ of signs, setting $u_i=s$ and choosing the other two signs by tossing two fair coins. Averaging over $s$ makes the triple uniform for every axis.

Bob multiplies the entries by the row for $P$. If $f=1$, he interchanges $X$ and $Z$, negates $Y$ and then **negates the outgoing $X$ entry**. Charlie reads the requested entry. The last negation gives an incorrect answer precisely when $f=1$ and $i=Z$. This occurs with probability $1/6$.

Why the last negation? For a fixed input triple the four Pauli rows give precisely the four triples with the same product as the input, each once. The interchange and the two negations permute these same four triples. Thus the two averages agree on every input. We may take the full classical theory of an eight-valued register. Its states, stochastic maps and effects give a noncontextual model and the score is $5/6$.

**Example 4.1.** Take $u=(+,+,+)$. For $f=0$ the possible outputs are the four rows of the first table. For $f=1$ and $P=I$ the Hadamard rule gives $(+,-,+)$. Changing the first sign gives $(-,-,+)$, precisely the row for $Z$.

If we omit this last negation, Charlie always wins. The two averages then have disjoint supports for each input triple. This is where the condition on Bob enters.

### Why impose the condition on Alice?

Without it Alice could send $(i,s)$ itself. Bob could then pick a triple uniformly from the four having the required sign at the requested position. For fixed $(i,s)$ and $f$, exactly two Paulis require each sign. Averaging over $P$ therefore gives the uniform distribution on all eight triples for either bit. Charlie would always win and Bob would still satisfy his condition.

### A remark on Charlie's question

Does the referee give away Bob's bit? Each question has probability $1/3$ for either bit. Given $z$ and $f$ there is a unique possible input axis $i$. The sign and the Pauli are still uniform and independent. Averaging over the sign gives the same preparation for all $i$, and averaging over the Pauli gives the same transformation for either bit. Thus even the system together with the question gives Charlie no information about $f$.

We may equally well give Bob three independent fair bits. Use the first two to label $P$ and the parity of all three for $f$. Each pair $(f,P)$ occurs exactly once.

### Verification

In the [Lean proof](https://github.com/durgeshq/open-contexts/tree/main/45), `ParityGame.solution` uses the same distribution of questions for the qubit and for the stochastic models. The theorem `operational_supremum` explains why any additional operational identities leave the optimum unchanged provided the eight-state register is still allowed.

The passage from operational equivalence to equality of the corresponding mixtures of measures and kernels is the noncontextuality assumption. The formal proof starts with these conditional laws. All minima used in the proof are over finite sets of bounded measurable functions. In particular, the integrals exist even when the spaces of hidden states are infinite.

### Acknowledgements

The question is due to [Roberto Baldijão, Lorenzo Catani and Ricardo Faleiro](https://www.open-contexts.com/contribution/45). We use [Spekkens' definition of noncontextuality](https://doi.org/10.1103/PhysRevA.71.052108) and the observation of [Lillystone, Wallman and Emerson](https://doi.org/10.1103/PhysRevLett.122.140405).
