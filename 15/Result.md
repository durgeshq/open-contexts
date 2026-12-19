## A cyclic test for transformation contextuality in dimensions two and higher

**This proposed solution was generated entirely by AI.** OpenAI Codex developed the argument, wrote this account and produced the Lean proofs and Python checks. No independent human verification is claimed.

Suppose we have two lists of transformations $T_{0,a}$ and $T_{1,a}$, each indexed by $a=0,1,2$. We are told that the averages of the two lists are equal. Apply one of the transformations to a fixed state and make one of two measurements.

We would like both measurements to tell us $a$, with one exception. On the first list we ask the second measurement for $a-1$ modulo three. Thus the required answers are

$$
\begin{array}{c|cc}
& T_{0,a}&T_{1,a}\\ \hline
M_0&a&a\\
M_1&a-1&a
\end{array}
$$

We shall see that a qutrit gives the correct answer with probability $(4+2\sqrt{3})/9$, whereas a noncontextual model can do no better than $3/4$ and a qubit can do no better than $2/3$.

### The general case

Fix $d\geq 2$ and put $m=\max\{2,\lceil d/2\rceil\}$. We use one preparation, $md$ transformations $T_{i,a}$ and $m$ measurements $M_y$ with $d$ outcomes each. Here $0\leq i,y<m$ and $a\in\mathbb Z_d$. Apart from normalization, the only identities we impose are

$$
\frac1d\sum_a T_{i,a}=\frac1d\sum_a T_{0,a} \qquad (0\leq i<m).
$$

For $T_{i,a}$ ask either $M_i$ or $M_{i-1}$, with the subscript taken modulo $m$. In both cases the answer should be $a$, with just one exception. For $T_{0,a}$ and $M_{m-1}$ it should be $a-1$. Denote by $W$ the average probability of success on these $2md$ equally likely tests.

**Proposition 1.1.** The inequality $W\leq 1-1/(2m)$ is a transformation-contextuality witness of dimension $d$ in the sense of [Problem 15](https://www.open-contexts.com/problems/transformation-contextuality-in-higher-dimensions).

**Proof.** Let $\mu_{i,a}$ be the distribution of the hidden state after applying $T_{i,a}$. The transformation identities hold for the stochastic maps in a noncontextual model. Applying the maps to the same input distribution gives $\frac1d\sum_a\mu_{i,a}=\mu$, independent of $i$. The individual $\mu_{i,a}$ need not agree.

Fix an outgoing state $v$ and for each $i$ choose a label $a_i$. Measurement $M_0$ is asked for $a_0$ and $a_1$, and so on around the cycle. If both requests agree at every measurement, we have

$$
a_0=a_1=\cdots=a_{m-1}=a_0-1.
$$

This is impossible. At any measurement with two distinct requested answers the two error probabilities add to at least one. Indeed, the probabilities of the two answers add to at most one.

Write $L_{i,a}(v)$ for the sum of the errors on the two questions about $T_{i,a}$. We may choose each $a_i$ to minimize its own summand. Thus $\sum_i\min_a L_{i,a}(v)\geq 1$, whence

$$
2m(1-W)=\sum_i\frac1d\sum_a\int L_{i,a}\,d\mu_{i,a}
\ \geq\ \int\sum_i\min_a L_{i,a}\,d\mu\ \geq\ 1.
$$

The bound is attained. Let $T_{i,a}$ write $a$ on a classical register and let every measurement read it. The uniform mixture always writes a uniform label. Only the last comparison fails.

### A quantum realization

We first explain the choice of $m$. In dimension $k$, fix a transformation list and one of its two questions. Write $\rho_a$ for the output state and $E_b$ for the measurement effects. The correct answers are a permutation $\sigma$ of the $d$ outcomes. Since each $\rho_a$ is positive and has trace one, $\rho_a\leq I$. Hence

$$
\frac1d\sum_a\operatorname{Tr}(E_{\sigma(a)}\rho_a)
\leq\frac1d\sum_b\operatorname{Tr}(E_b)=\frac{k}{d}.
$$

To see the inequality, take an eigenbasis of $\rho_a$. Each diagonal entry of $E_{\sigma(a)}$ is nonnegative and is multiplied by an eigenvalue of $\rho_a$ lying between zero and one.

Averaging gives the same bound on $W$. If $k<d$, then $k/d\leq 1-1/d\leq 1-1/(2m)$, as $d\leq 2m$. Notice that this argument does not use the transformation identities.

**The construction.** For $t\in\mathbb R$, put

$$
|F_t\rangle=\frac1{\sqrt d}\sum_{j=0}^{d-1}e^{2\pi\mathrm{i}jt/d}|j\rangle,
\qquad U_t|j\rangle=e^{2\pi\mathrm{i}jt/d}|j\rangle .
$$

Consider two consecutive Fourier vectors $|F_a\rangle$ and $|F_{a+1}\rangle$. We shall go from one to the other in $m$ steps, measuring halfway between successive steps. Put $c=1/(4m)$. This common offset just avoids including the identity gate.

Start with $|F_0\rangle$. For $T_{i,a}$ use conjugation by $U_{a+c+i/m}$. The resulting state is $|F_{a+c+i/m}\rangle$. For $M_y$ use the orthonormal basis

$$
\left\{|F_{b+c+(y+1/2)/m}\rangle\ \middle|\ b\in\mathbb Z_d\right\}.
$$

Indeed, for each fixed offset the vectors are obtained from the Fourier basis by a common diagonal unitary.

**Checking the identities.** Apply the average of list $i$ to a matrix $A$. Its $(j,k)$ entry becomes

$$
A_{jk}\,e^{2\pi\mathrm{i}(j-k)(c+i/m)/d}
\frac1d\sum_{a=0}^{d-1}e^{2\pi\mathrm{i}(j-k)a/d}.
$$

This is $A_{jj}$ if $j=k$ and zero otherwise. Thus every list averages to the same dephasing channel on all inputs.

**Computing the score.** Subtract the label of the correct basis vector from the label of the output state. For $M_i$ the difference is $-1/(2m)$. For $M_{i-1}$ it is $1/(2m)$. On closing the cycle this follows from

$$
a+c-\left(a-1+c+\frac{m-1+1/2}{m}\right)=\frac1{2m}.
$$

This calculation also covers $a=0$ since $F_{t+d}=F_t$. Put $x=\pi/(2m)$. Summing the geometric progression gives, on every test,

$$
W=\left|\frac1d\sum_{j=0}^{d-1}e^{2\mathrm{i}jx/d}\right|^2
=\left(\frac{\sin x}{d\sin(x/d)}\right)^2
\geq\left(\frac{\sin x}{x}\right)^2
\geq 1-\frac{x^2}{3} > 1-\frac1{2m}.
$$

For the equality we used $|e^{2\mathrm{i}u}-1|=2|\sin u|$. For the inequalities, $d\sin(x/d)\leq x$ and $\sin x\geq x-x^3/6$. As $0<x\leq\pi/4$, we can square $1-x^2/6$ to get the stated lower bound. Finally $x^2/3<1/(2m)$ since $\pi^2<6m$. This proves condition (i).

### The role of the transformations

It remains to check condition (ii). Notice the quantifier in the question. On deleting the transformation identities we must give a noncontextual model for **every** violating table. We can in fact do this for every table.

Let $p(b\mid i,a,y)$ be a table of conditional probabilities. Take a classical register with $md$ possible values. Start it in a fixed state. For $T_{i,a}$ overwrite the register with $(i,a)$. On reading $(i,a)$, measurement $M_y$ returns $b$ with probability $p(b\mid i,a,y)$. The readouts are normalized, there is just one preparation, and the table is reproduced entry by entry.

Why could we not have used this model in the first place? Averaging over $a$ now writes a uniformly chosen pair from list $i$. One can read off $i$ with certainty, contradicting the required equality of the mixtures. This proves (ii) and completes the proof of Proposition 1.1.

**Remark 3.1.** We have kept the lists in the question fixed when deleting the transformation identities. Suppose instead we make $T_{i,a}(\rho)$ a new preparation for each $(i,a)$ and require the $m$ averages of these preparations to remain equal. The same argument with the minimum of the errors applies to these new preparations. In that experiment the violating table is preparation contextual. The conclusion therefore depends on which identities one retains.

### Returning to the example

For $d=3$ we have $m=2$. Subtracting the common offset $c$, the two transformations with label $a$ give the vectors at $a$ and $a+1/2$. The first measurement tests $a+1/4$. The second tests $a+3/4$ on the second list. On the first list its correct answer is $a-1$, and hence it tests

$$
(a-1)+\frac34=a-\frac14.
$$

Thus in each case the distance between the two labels is $1/4$ modulo three. Substituting in the expression for $W$ gives

$$
\frac23 < \frac34 <
\left(\frac{\sin(\pi/4)}{3\sin(\pi/12)}\right)^2
=\frac{4+2\sqrt3}{9}\simeq 0.829345 .
$$

**Remark 4.1.** Dimension one is exceptional. There is only one normalized state and one channel on it. A single classical state with the scalar effects as response probabilities respects all the linear identities and reproduces every such experiment.

### Acknowledgements

The problem is due to [Rafael Wagner](https://www.open-contexts.com/contribution/15). We use the framework of [Schmid, Baldijão, Selby, Sainz and Spekkens](https://quantum-journal.org/papers/q-2026-10-27-2250/). The choice of phases adapts the chained correlations of [Barrett, Kent and Pironio](https://arxiv.org/abs/quant-ph/0605182). Here the two lists of phases are implemented by transformations and measurements on one system.
