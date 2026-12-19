## A parity-oblivious task for a single qubit

Consider the three Pauli observables $X,Y,Z$. Conjugating these by a Pauli either leaves all three unchanged or changes the signs of precisely two of them. Conjugating them by the Hadamard, on the other hand, interchanges $X$ and $Z$ and changes the sign of $Y$.

Suppose we are given a sign for each of $X,Y,Z$. In the first case the product of the three signs is preserved. In the second case it is reversed. This is the observation of [Lillystone, Wallman and Emerson](https://doi.org/10.1103/PhysRevLett.122.140405) that we shall use. The point is that Charlie will be asked for just **one** of the three signs.

**Proposition.** The equivalence proposed in [Problem 45](https://www.open-contexts.com/problems/protocols-powered-by-transformation-contextuality) gives a task for which

$$
\omega_{\mathrm{NC}}=\frac56,\qquad \omega_{\mathrm{stab}}=1.
$$

### The task

Alice is given an axis $i\in\{X,Y,Z\}$ and a sign $s\in\{+1,-1\}$. Bob is given a bit $f$ and a label $P\in\{I,X,Y,Z\}$. All four choices are uniform and independent. One system is passed from Alice to Bob and then to Charlie. The parties share no randomness.

Write $\sigma_i$ for the Pauli on axis $i$. Let $a_i(P)$ be the sign determined by $P\sigma_iP^\dagger=a_i(P)\sigma_i$. The following table gives the three signs in the order $X,Y,Z$.

$$
\begin{array}{c|rrr}
P & X&Y&Z\\ \hline
I &+&+&+\\
X &+&-&-\\
Y &-&+&-\\
Z &-&-&+
\end{array}
$$

Put $r=s\,a_i(P)$. Each entry of the following table is a pair $(z,t)$. The referee gives Charlie the question $z$ and accepts his answer precisely when it is $t$. This specifies the conditional distribution of $z$ and the winning rule on all 48 rounds.

$$
\begin{array}{c|ccc}
 &i=X&i=Y&i=Z\\ \hline
f=0 &(X,r)&(Y,r)&(Z,r)\\
f=1 &(Z,r)&(Y,-r)&(X,r)
\end{array}
$$

**Example 1.1.** Suppose Charlie is asked about $X$. If Bob is given $(0,I)$, Alice must have been asked about $X$. If Bob is given $(1,X)$, Alice must have been asked about $Z$. In the first case Charlie should return Alice's sign, and in the second he should reverse it. Notice that he is told only $X$. Each question occurs with probability $1/3$ for either bit.

We impose two requirements. Write $A_{i,s}$ for Alice's preparation and $T_{f,P}$ for Bob's transformation.

$$
\begin{aligned}
\tfrac12(A_{X,+}+A_{X,-})&\simeq\tfrac12(A_{Y,+}+A_{Y,-})
\simeq\tfrac12(A_{Z,+}+A_{Z,-}),\\
\tfrac14\sum_P T_{0,P}&\simeq\tfrac14\sum_P T_{1,P}.
\end{aligned}
$$

Write $B_i$ for the average over Alice's sign. Hiding the two binary predicates $i=X$ and $i=Y$ separately gives $B_X\simeq (B_Y+B_Z)/2$ and $B_Y\simeq (B_X+B_Z)/2$, which force all three averages to agree. Conversely, if these agree, both predicates are hidden.

The second requirement says that no experiment on Bob's device, even with an ancilla, can reveal $f$ when $P$ is averaged out. The referee's choice of question is allowed to depend on both inputs.

### A single qubit suffices

Alice prepares the eigenstate of $\sigma_i$ with eigenvalue $s$, Bob applies $H^fP$, and Charlie measures $\sigma_z$. For each entry $(z,t)$ in the table we have

$$
H^fP\,\frac{I+s\sigma_i}{2}\,P^\dagger (H^f)^\dagger
=\frac{I+t\sigma_z}{2}.
$$

Hence Charlie always answers correctly. Alice's sign average is $I/2$. Averaging over the four Paulis fixes $I$ and annihilates $X,Y,Z$. On a joint state $R$ of qubit and ancilla, the average therefore gives $(I/2)\otimes\operatorname{Tr}_{\mathrm{qubit}}R$, which is unchanged by applying $H$ to the qubit. This uses only stabilizer states, Clifford unitaries and Pauli measurements.

### The noncontextual bound

Consider a generalized-noncontextual model in any operational theory. Let $u$ and $v$ be the hidden states before and after Bob acts. Since random mixtures are represented by the corresponding mixtures of probability laws, our two equivalences give

$$
\tfrac12(\mu_{i,+}+\mu_{i,-})=\mu,\qquad
\tfrac14\sum_P K_{f,P}(\cdot\mid u)=K(\cdot\mid u).
$$

Here $\mu_{i,s}$ represents Alice's preparation and $K_{f,P}$ represents Bob's transformation. The averages are independent of $i$ and $f$, respectively.

**Lemma 3.1.** Fix an outgoing state $v$ and choose three signs $s_X,s_Y,s_Z$, one for each of Alice's axes. For each pair $P,Q$, some question requires opposite answers for $(0,P)$ and $(1,Q)$.

**Proof.** Arrange the three answers in Charlie's order $X,Y,Z$. Their products are $s_Xs_Ys_Z$ and $-s_Xs_Ys_Z$. Indeed every Pauli row has product $+1$, the interchange preserves the product and the extra minus reverses it.

Hence the triples differ in at least one place. Given $v$ and this question, if Charlie answers $+$ with probability $p$, the errors add to $(1-p)+p=1$. Writing $D_{f,P}(v)$ for the sum of the three error probabilities, we have

$$
D_{0,P}(v)+D_{1,Q}(v)\geq 1 \quad\text{for every }P,Q.
$$

**Averaging over Bob's inputs.** The individual transformations can give different laws for $v$. Only their averages agree. Put $g(v)=\min_P D_{0,P}(v)$. Then $D_{0,P}(v)\geq g(v)$ and $D_{1,Q}(v)\geq 1-g(v)$. At any fixed $u$, the two sums of errors, each averaged over its Pauli label, therefore add to at least

$$
\int g(v)K(dv\mid u)+\int(1-g(v))K(dv\mid u)=1.
$$

**Averaging over Alice's inputs.** Let $e_{i,s,f,P}(v)$ be the probability of an incorrect answer at $v$. For each $(i,s)$ put

$$
L_{i,s}(u)=\tfrac14\sum_{f,P}\int e_{i,s,f,P}(v)\,K_{f,P}(dv\mid u).
$$

We have just shown that $\sum_i L_{i,s_i}(u)\geq 1$ for **every** choice of signs. Choosing the better sign separately for each axis gives $\sum_i m_i(u)\geq 1$, where $m_i(u)=\min_s L_{i,s}(u)$. Hence

$$
6(1-\omega)=\sum_i\tfrac12\sum_s\int L_{i,s}(u)\,\mu_{i,s}(du)
\geq\sum_i\int m_i(u)\,\mu(du)\geq 1.
$$

The factor six counts the three axes and the two values of $f$. Thus $\omega\leq 5/6$. The signs in Lemma 3.1 index Alice's possible inputs. We used no simultaneous assignment of values to Pauli observables.

### Attaining the bound

Alice sends a triple $u$ of signs, setting $u_i=s$ and choosing the other two signs by tossing two fair coins. Forgetting $s$ makes the triple uniform for every axis.

Bob multiplies the entries by the row for $P$. If $f=1$, he also interchanges $X$ and $Z$, negates $Y$ and then **negates the outgoing $X$ entry**. Charlie reads the requested entry. The last negation causes an error precisely for $f=1$ and $i=Z$, with probability $1/6$.

Why the last negation? For each input triple the four Pauli rows give precisely the four triples with the same product as the input, each once. The interchange and two negations permute these same four triples. Thus Bob's two averages agree on every input. This is an ordinary classical register, with all stochastic maps and readouts available, so equality of the maps is operational equality and the register itself gives a noncontextual model.

Omit the last negation and Charlie always wins. The two averages then have disjoint supports for each input triple. Thus the transformation equivalence is essential.

### Why impose the condition on Alice?

Without it Alice could send $(i,s)$ itself. Bob could then send a triple chosen uniformly from the four having the desired sign at the requested position. For fixed $(i,s)$ and $f$, exactly two of the four Paulis require each sign. Averaging over $P$ therefore gives the uniform distribution on all eight triples for either bit. Charlie would always be correct, even though Bob still satisfies the required equivalence. Thus the two constraints play different roles, and both are needed for this task.

### A remark on Charlie's question

Does the referee give away Bob's bit by choosing the question as above? Fix his question $z$. For each value of $f$ there is precisely one possible input axis $i$. Averaging over $s$ gives the same preparation $B_i$ in either case. Averaging over $P$ then gives the same transformation. Thus even the system together with the question gives Charlie no information about $f$.

### Acknowledgements

The question is due to [Roberto Baldijão, Lorenzo Catani and Ricardo Faleiro](https://www.open-contexts.com/contribution/45). We have used [Spekkens' definition of noncontextuality](https://doi.org/10.1103/PhysRevA.71.052108) and the parity argument of [Lillystone, Wallman and Emerson](https://doi.org/10.1103/PhysRevLett.122.140405).
