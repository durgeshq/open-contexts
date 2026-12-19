### Results

This proposed solution to Problem 15 is entirely AI-generated.

We give, for each $d\geq 2$, a noncontextuality inequality which can be violated in dimension $d$ and in no smaller dimension. In dimension one, a single classical state suffices.

For example, our inequality for $d=3$ is $W\leq 3/4$, $W$ being the probability of success. A qubit, in fact, satisfies the stronger inequality $W\leq 2/3$, whereas our qutrit gives $W=(4+2\sqrt{3})/9$.

In verifying condition (ii) we retain our one preparation and the given effects. Our examples fail the stronger requirement discussed in Remark 3.1.

### Methods

Consider the two collections of transformations $T_{0,a}$ and $T_{1,a}$ ($a=0,1,2$) having the same average. On applying $T_{0,a}$ we would like the measurements $M_0$ and $M_1$ to give $a$ and $a-1$, respectively (modulo three). On applying $T_{1,a}$ we would like both to give $a$.

Notice that for $T_{0,a}$ and $T_{1,b}$ the required answers agree for $M_0$ precisely when $a=b$ and for $M_1$ precisely when $a-1=b$.

More generally, we have $m$ collections of $d$ transformations each, with

$$
\frac1d\sum_a T_{i,a}=\frac1d\sum_a T_{0,a}.
$$

The measurements associated with $T_{i,a}$ are $M_i$ and $M_{i-1}$ (subscripts taken modulo $m$). Both are to give $a$ except that $M_{m-1}$ on $T_{0,a}$ is to give $a-1$ modulo $d$. The $2md$ tests are equally likely. If we choose one label $a_i$ from each collection, agreement would force

$$
a_0=a_1=\cdots=a_{m-1}=a_0-1.
$$

At a given hidden state the probabilities of two distinct outcomes of a measurement add to at most one. Thus the sum of the $2m$ errors is at least one. As the labels were arbitrary, we may minimize separately over each $a_i$. In a noncontextual model the collections induce the same average distribution of hidden states. Integrating the minima gives $2m(1-W)\geq 1$.

We attain the bound by simply recording $a$ and returning it. Had we recorded $(i,a)$, we could distinguish the collections even after averaging over $a$.

For a given collection and associated measurement, each outcome is required precisely once as $a$ varies. As each output state satisfies $\rho_a\leq I$, summing the traces of the effects gives $W\leq k/d$ in dimension $k$. Thus, taking $m=\max\lbrace 2,\lceil d/2\rceil\rbrace$, we have $W\leq 1-1/(2m)$ for $k\lt d$.

In dimension $d$ we adapt the phases of Barrett, Kent and Pironio. Writing

$$
|F_t\rangle=\frac1{\sqrt d}\sum_{j=0}^{d-1}e^{2\pi\mathrm{i}jt/d}|j\rangle,
$$

we take $|F_0\rangle$ as our preparation. For $T_{i,a}$ we use the diagonal unitary taking it to $|F_{a+c+i/m}\rangle$, where $c=1/(4m)$. Each collection averages to the dephasing channel. Increasing the parameter $a+c+i/m$ by $1/(2m)$ gives the basis for $M_i$. Thus, putting $x=\pi/(2m)$, we obtain

$$
W=\left(\frac{\sin x}{d\sin(x/d)}\right)^2\gt 1-\frac1{2m}.
$$

We now return to (ii). On removing the transformation identities we may record $(i,a)$. Taking $p(b\mid i,a,y)$ as the response of $M_y$ gives a noncontextual model for every table.

If, however, we regard the transformed states as preparations in their own right and retain the equality of their averages, the same proof gives the inequality for these preparations. Every violation is then preparation contextual.

OpenAI Codex developed the proof, formalized it in Lean 4, ran the Python checks and wrote the paper and this summary. I make no claim of independent human verification.

### Links

[Paper](OpenContexts15.pdf) · [Lean proof](OpenContexts15.lean#L75-L100) · [Verification notes](Verification.md) · [Check log](verification.txt)
