## A cyclic test for transformation contextuality in dimensions two and higher

**This proposed solution is entirely AI-generated.** OpenAI Codex developed the argument, wrote the paper and produced the Lean proofs and Python checks. No independent human verification is claimed.

Suppose we are given two lists of transformations, each labeled $0,1,2$. The two lists have the same average. We apply one of the six transformations to a fixed state and make one of two measurements. We choose both uniformly and independently. Can we recover the label?

We would like both measurements to return the label $a$, with one exception. On the first list we ask $M_1$ for $a-1$ modulo three. Thus the required answers are

$$
\begin{array}{c|cc}
& T_{0,a}&T_{1,a}\\
\hline
M_0&a&a\\
M_1&a-1&a
\end{array}
$$

A qutrit gives the correct answer with probability $(4+2\sqrt{3})/9$. A qubit can do no better than $2/3$ and a noncontextual model can do no better than $3/4$. We shall see why it is useful to change just one entry.

### The general case

Fix $d\geq 2$ and put $m=\max\lbrace 2,\lceil d/2\rceil\rbrace$. We use one preparation, $md$ transformations $T_{i,a}$ and $m$ measurements $M_y$ with $d$ outcomes each. Here $0\leq i,y\lt m$ and $a\in\mathbb Z_d$. Apart from normalization, the only identities we impose are

$$
\frac1d\sum_a T_{i,a}=\frac1d\sum_a T_{0,a} \qquad (0\leq i\lt m).
$$

For $T_{i,a}$ ask either $M_i$ or $M_{i-1}$, with subscripts taken modulo $m$. Ask for $a$ in both cases, except that for $T_{0,a}$ and $M_{m-1}$ we ask for $a-1$ modulo $d$. Let $W$ be the average probability of success on these $2md$ equally likely tests.

**Proposition 1.1.** The inequality $W\leq 1-1/(2m)$ is a witness of dimension $d$ for [Problem 15](https://www.open-contexts.com/problems/transformation-contextuality-in-higher-dimensions), with the lists of preparations and effects kept fixed in condition (ii). See Remark 3.1.

**Proof.** Let $\mu_{i,a}$ be the law of the hidden state after applying $T_{i,a}$. In a noncontextual model the identities hold for the stochastic maps. Applying them to the same input law gives $\frac1d\sum_a\mu_{i,a}=\mu$, independent of $i$.

Fix an outgoing state $v$ and choose one label $a_i$ from each list. For $0\leq y\lt m-1$, measurement $M_y$ is asked for both $a_y$ and $a_{y+1}$. The last measurement is asked for $a_{m-1}$ and $a_0-1$. Agreement everywhere would give

$$
a_0=a_1=\cdots=a_{m-1}=a_0-1.
$$

This is impossible. On a measurement with two distinct requested answers the probabilities of these answers add to at most one. Hence the two errors add to at least one.

Write $L_{i,a}(v)$ for the sum of the errors on the two questions about $T_{i,a}$. As we may choose each $a_i$ separately, $\sum_i\min_a L_{i,a}(v)\geq 1$. Integrating gives

$$
2m(1-W)=\sum_i\frac1d\sum_a\int L_{i,a}\thinspace{}d\mu_{i,a}
\ \geq\ \int\sum_i\min_a L_{i,a}\thinspace{}d\mu\ \geq\ 1.
$$

The bound is attained. Let $T_{i,a}$ write $a$ on a classical register and let every measurement read it. Averaging over any list writes a uniform label. Only the comparison of $T_{0,a}$ with $M_{m-1}$ fails.

### A quantum realization

We first explain the choice of $m$. In dimension $k$, fix a list and one of its two measurements. Write $\rho_a$ for the output state and $E_b$ for the measurement effects. The requested answers form a permutation $\sigma$ of the $d$ outcomes. As $\rho_a$ is positive and has trace one, $\rho_a\leq I$. Thus

$$
\frac1d\sum_a\operatorname{Tr}(E_{\sigma(a)}\rho_a)
\leq\frac1d\sum_b\operatorname{Tr}(E_b)=\frac{k}{d}.
$$

Indeed, in an eigenbasis of $\rho_a$ each diagonal entry of $E_{\sigma(a)}$ is nonnegative and is multiplied by an eigenvalue of $\rho_a$ lying between zero and one.

Averaging gives $W\leq k/d$. We chose $m$ so that $d\leq 2m$. Thus for $k\lt d$ we have $k/d\leq 1-1/d\leq 1-1/(2m)$. Notice that we have not used the transformation identities in this argument.

**The construction.** For $t\in\mathbb R$ put

$$
|F_t\rangle=\frac1{\sqrt d}\sum_{j=0}^{d-1}e^{2\pi\mathrm{i}jt/d}|j\rangle,\qquad
U_t|j\rangle=e^{2\pi\mathrm{i}jt/d}|j\rangle .
$$

We go from $|F_a\rangle$ to $|F_{a+1}\rangle$ in $m$ equal steps in the parameter $t$. We put the measurement vectors at the midpoints of these steps. We translate all the parameters of the transformations and measurements by $c=1/(4m)$ to avoid the identity gate.

Start with $|F_0\rangle$. For $T_{i,a}$ use conjugation by $U_{a+c+i/m}$. This gives $|F_{a+c+i/m}\rangle$. For $M_y$ use the orthonormal basis

$$
\left\lbrace |F_{b+c+(y+1/2)/m}\rangle\ \middle|\ b\in\mathbb Z_d\right\rbrace.
$$

Indeed, for fixed $y$ we have applied the same diagonal unitary to all the vectors of the Fourier basis.

**Checking the identities.** Apply the average of list $i$ to an arbitrary matrix $A$. Its $(j,k)$ entry becomes

$$
A_{jk}\thinspace{}e^{2\pi\mathrm{i}(j-k)(c+i/m)/d}
\frac1d\sum_{a=0}^{d-1}e^{2\pi\mathrm{i}(j-k)a/d}.
$$

For $j=k$ we get $A_{jj}$. For $j\ne k$ the sum of the roots of unity vanishes. Hence each list averages to the same dephasing channel.

**Computing the score.** Subtract the parameter of the required basis vector from that of the output state. For $M_i$ the difference is $-1/(2m)$ and for $M_{i-1}$ it is $1/(2m)$. On closing the cycle the latter equality follows from

$$
a+c-\left(a-1+c+\frac{m-1+1/2}{m}\right)=\frac1{2m}.
$$

This also covers $a=0$ since $F_{t+d}=F_t$. Put $x=\pi/(2m)$. Both signs give the same squared inner product. Summing the geometric progression gives

$$
W=\left|\frac1d\sum_{j=0}^{d-1}e^{2\mathrm{i}jx/d}\right|^2
=\left(\frac{\sin x}{d\sin(x/d)}\right)^2
\geq\left(\frac{\sin x}{x}\right)^2
\geq 1-\frac{x^2}{3} \gt  1-\frac1{2m}.
$$

For the equality we used $|e^{2\mathrm{i}u}-1|=2|\sin u|$. As $0\lt x\leq\pi/4$, we have $0\lt d\sin(x/d)\leq x$ and $\sin x/x\geq 1-x^2/6\gt 0$. Squaring the latter bound gives at least $1-x^2/3$. Finally $x^2/3\lt 1/(2m)$ since $\pi^2\lt 12\leq 6m$. This proves condition (i).

### The role of the transformations

It remains to check condition (ii). Notice the quantifier in the question. After deleting the transformation identities we must give a noncontextual model for **every** violating table. In fact, we can do this for every table of conditional probabilities.

Let $p(b\mid i,a,y)$ be such a table. Take a classical register with $md$ possible values and start it in a fixed state. For $T_{i,a}$ overwrite the register with $(i,a)$. On reading $(i,a)$, the measurement $M_y$ returns $b$ with probability $p(b\mid i,a,y)$. There is just one preparation and the readouts are normalized. This reproduces the whole table, including the entries which do not occur in $W$.

Why could we not have used this model in the first place? Averaging over $a$ writes a uniformly chosen pair from list $i$. We can read off $i$ with certainty. The averages of the transformations are therefore different. This proves (ii) and completes the proof of Proposition 1.1.

**Remark 3.1.** Which preparations are retained? In (ii) we have deleted the identities among transformations and kept the single preparation with which we started. The background to the problem also mentions the induced prepare-and-measure experiments. Suppose we include each $T_{i,a}(\rho)$ as a preparation in its own right and retain the equality of their list averages. Then we still have the common law $\mu$ used in the proof of Proposition 1.1. The very same inequality holds for these preparations. Consequently every violating table is preparation contextual in this enlarged experiment. Our construction fails this stronger requirement.

### Returning to the example

For $d=3$ we have $m=2$. Subtract the common offset $c$. The two lists give the vectors at $a$ and $a+1/2$. For each list the correct vector of $M_0$ is at $a+1/4$. For the second list the correct vector of $M_1$ is at $a+3/4$. For the first list its label is $a-1$ and hence the vector is at

$$
(a-1)+\frac34=a-\frac14.
$$

For example, on $T_{0,0}$ the required outcome of $M_1$ is $2$. Thus in all four cases the two parameters differ by $1/4$ up to sign and modulo three. Substitution gives

$$
\frac23 \lt \frac34 \lt
\left(\frac{\sin(\pi/4)}{3\sin(\pi/12)}\right)^2
=\frac{4+2\sqrt3}{9}\simeq 0.829345 .
$$

**Remark 4.1.** Dimension one is exceptional. There is just one normalized state and one channel. A single classical state with the scalar effects as response probabilities respects all the linear identities and reproduces every such experiment.

### Verification

In the [Lean proof](https://github.com/durgeshq/open-contexts/tree/main/15), `CycleWitness.solution` states both conditions with explicit quantum channels and classical transition kernels. The theorem `retained_preparations` gives the bound in Remark 3.1. The qutrit calculation and the one-dimensional case are checked separately.

### Acknowledgements

The question is due to [Rafael Wagner](https://www.open-contexts.com/contribution/15). We follow the framework of [Schmid, Baldijão, Selby, Sainz and Spekkens](https://quantum-journal.org/papers/q-2026-10-27-2250/). The choice of phases adapts the chained correlations of [Barrett, Kent and Pironio](https://arxiv.org/abs/quant-ph/0605182) to transformations and measurements on one system.
