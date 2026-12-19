### Results

This proposed solution to Problem 15 is entirely AI-generated.

For each $d\geq 2$ we give a noncontextuality inequality which can be violated in dimension $d$ and in no smaller dimension. For $d=3$, a qubit scores at most $2/3$, the noncontextual bound is $3/4$ and our qutrit scores $(4+2\sqrt{3})/9$. A single classical state suffices in dimension one.

For condition (ii) we delete the transformation identities and keep the preparation and effect lists fixed. Every conditional probability table then has a noncontextual model. If the transformed states are included as preparations and their equal averages retained, our construction fails this stronger test.

### Methods

Take two lists of three transformations with the same average. Label the transformations in each list $0,1,2$. Apply one transformation to a fixed state and measure $M_0$ or $M_1$. Both ask for the label $a$, except that on the first list $M_1$ asks for $a-1$ modulo three. Thus for label $0$ on this list the required answers are $0$ and $2$.

In general take $m=\max\lbrace 2,\lceil d/2\rceil\rbrace$ lists of $d$ transformations with the same average. For $T_{i,a}$ in list $i$, ask $M_i$ or $M_{i-1}$, with subscripts modulo $m$. The answer is $a$ except for $T_{0,a}$ and $M_{m-1}$, when it is $a-1$ modulo $d$. Let $W$ be the average success probability on the $2md$ equally likely tests.

Why ask for $a-1$? Fix an outgoing hidden state and choose a label $a_i$ from each list. Agreement everywhere would give

$$
a_0=a_1=\cdots=a_{m-1}=a_0-1.
$$

Some measurement requires two distinct answers. The two error probabilities add to at least one. Since the labels were arbitrary, we may minimize the sum of errors on each list separately. Noncontextuality gives a common average distribution of hidden states. Integrating the minima gives $2m(1-W)\geq 1$. A register which stores and returns $a$ attains the bound.

Why this choice of $m$? Fix a list and one of its two measurements, with effects $E_b$. Each outcome is requested once as $a$ varies. In dimension $k$, each output state satisfies $\rho_a\leq I$. Averaging and using $k\lt d\leq 2m$ gives

$$
W\leq \frac1d\sum_b\operatorname{Tr}(E_b)=\frac{k}{d}\leq 1-\frac1d\leq 1-\frac1{2m}.
$$

We adapt the phases of Barrett, Kent and Pironio. Put $c=1/(4m)$ and write

$$
|F_t\rangle=\frac1{\sqrt d}\sum_{j=0}^{d-1}e^{2\pi\mathrm{i}jt/d}|j\rangle.
$$

Starting with $|F_0\rangle$, we apply a diagonal unitary to obtain $|F_{a+c+i/m}\rangle$. Averaging over $a$ cancels all off-diagonal entries, giving the same dephasing channel for each list. For outcome $b$ of $M_y$ use the vector $|F_{b+c+(y+1/2)/m}\rangle$. For each correct answer the parameters differ by $\pm 1/(2m)$ modulo $d$. Summing the geometric progression with $x=\pi/(2m)$ gives

$$
W=\left(\frac{\sin x}{d\sin(x/d)}\right)^2
\geq 1-\frac{x^2}{3}\gt 1-\frac1{2m}.
$$

After deleting the transformation identities, $T_{i,a}$ writes $(i,a)$ on a register and $M_y$ returns $b$ with probability $p(b\mid i,a,y)$. This reproduces the entire table. Retaining the preparation identities in Remark 3.1 restores the common distribution above. Every violation is then preparation contextual.

I asked OpenAI Codex to check both conditions and look for counterexamples. Codex developed the proof, formalized it in Lean 4, checked dimensions 2 through 32 in Python and wrote the paper and this summary. I make no claim of independent human verification.

### Links

[Paper](OpenContexts15.pdf) · [Lean proof](OpenContexts15.lean#L75-L100) · [Verification notes](Verification.md) · [Check log](verification.txt)
