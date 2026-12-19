# Checking the argument for Problem 15

**The argument, paper and checks are entirely AI-generated.** OpenAI Codex carried out the work. The checks below make the proposed solution reproducible. Independent human review is still needed.

[Problem statement](https://www.open-contexts.com/problems/transformation-contextuality-in-higher-dimensions) · [Paper](OpenContexts15.pdf) · [Lean theorem](OpenContexts15.lean#L75-L88) · [Build instructions](README.md#checking-the-proof) · [Log](verification.txt)

The statement updated on 9 December 2026 asks for two things. The noncontextuality inequality must first be violated in dimension $d$. Every violating table must have a noncontextual model when the transformation identities are deleted. We use a single preparation, $md$ transformations, $m$ measurements and $d$ outcomes. Where condition (ii) is concerned, the choice of which identities survive matters.

## Which identities survive?

Each of the $m$ lists of $d$ transformations has the same average. We impose no other identities apart from normalization. In condition (ii) we remove the common-average requirement from this specified scenario. The preparation and effect lists are unchanged.

For any conditional table $p$, use a classical register with $md$ possible values. The transformation writes $(i,a)$. At that state the response to $y$ is the row $p(\cdot\mid i,a,y)$. The [finite model](ClassicalModels.lean#L25-L45) checks every entry. The [kernel construction](Channels.lean#L96-L119) gives an input distribution, a stochastic update for every input register and normalized measurement responses. The register reveals the list. Consequently it would violate the deleted identity.

The background to [Problem 15](https://www.open-contexts.com/problems/transformation-contextuality-in-higher-dimensions) also refers to induced prepare-and-measure fragments. If one makes the outputs $T_{i,a}(\rho)$ into preparations and retains their common average after deletion, the same proof of the inequality goes through. [retained_preparations](OpenContexts15.lean#L89-L100) proves precisely this bound. Thus a violation would already be preparation contextual in that enlarged scenario. **The construction does not meet this stronger reading.** This distinction is stated in [Remark 3.1](Result.md#the-role-of-the-transformations).

## Is the score the same throughout?

[The score](Game.lean#L16-L34) uses $n=m-1$. The first measurement for $T_{i,a}$ asks for $a$. The other has index $i-1$ modulo $m$. Only at $i=0$ does the required answer change to $a-1$ modulo $d$. In particular the [permutation](Construction.lean#L16-L30) takes zero to $d-1$. There are $2md$ equally likely tests. Unused indices in an infinite array are irrelevant by [score_congr](Channels.lean#L69-L77).

For $d=3$ the closing comparison asks for $2$ on label $0$. Replacing $-1$ by $+1$ here gives the wrong answer. A two-outcome example would miss this error, since $-1=1$ modulo two. The [qutrit theorem](OpenContexts15.lean#L102-L120) checks the shift, the bound $3/4$ and the exact value $(4+2\sqrt 3)/9$.

## The noncontextual bound

The [model](Kernels.lean#L16-L26) uses arbitrary measurable spaces for the input and output states. It represents the transformation identities by equality of the sums of the kernels at each input. [propagated](Kernels.lean#L31-L43) applies these equalities to the common input law. The resulting output laws have the same sum over each list. That sum has mass $d$.

The pointwise argument in [Cycle.lean](Cycle.lean) holds for *every* tuple of labels. We may therefore pick a minimizing label separately for each list. These minima are over finitely many bounded measurable functions. There is no need to condition on a hidden state of probability zero. Integrating gives total loss at least $d$. Dividing by $2md$ gives the bound $1-1/(2m)$. [The attaining register](ClassicalModels.lean#L12-L23) writes just the label, forgetting the list.

## Which quantum strategies are covered?

The definition [InQ](Channels.lean#L50-L66) uses one density matrix, a channel for each $(i,a)$ and a measurement for each $y$. It requires equality of the averages as maps on every matrix. The [channel definition](Channels.lean#L16-L46) asks for complex linearity, trace preservation and positivity on every finite matrix amplification. Unitary conjugations satisfy all these conditions.

- [Dimension.lean](Dimension.lean) proves the bound for arbitrary mixed states and positive operator-valued measurements. Each requested outcome occurs once in a block of $d$ tests. Since $\rho_a\leq I$, summing the traces gives at most $k$. [quantum_bound](Channels.lean#L79-L94) applies this to any table in the $k$-dimensional quantum set.
- [Advantage.lean](Advantage.lean) proves that $k/d\leq 1-1/(2m)$ for every $k<d$. For even $d\geq4$ and $k=d-1$ there is equality between these two upper bounds. This suffices since a violation is strict.
- [Waves.lean](Waves.lean) checks the input, unitaries, measurements, averaged channel and Born probabilities. [Phase.lean](Phase.lean) evaluates the geometric sum. [Construction.lean](Construction.lean) checks the parameter on both questions, including label zero on the closing comparison.
- [solution](OpenContexts15.lean#L75-L88) combines the sharp classical bound, the existence of a violating quantum table, the exclusion of smaller dimensions and the model after deletion. [OneDimension.lean](OneDimension.lean) treats the remaining case by reducing states and channels to their unique scalar values. A linear identity is preserved on taking the real part of the trace.

## Reproducing the checks

The [log](verification.txt) records 37 named results and the replay of all twelve project modules. The [export script](../verify_kernels.py) checks the selected theorems and their dependencies with six programs. The operational interpretation of condition (ii) remains a question for the reader.

The [Python checks](check.py) enumerate the trials by measurement. They check the scored entries, dephasing, the classical writer and the model after deletion in dimensions 2 through 32. Exhaustive label enumeration and the numerical test of the optional rank argument below run through dimension 8. The optional linear programs optimize distributions on deterministic answer strings for dimensions 2 through 6, both with and without the common output law.

## Are extra identities needed?

The theorem uses only the identities specified in the paper. One may ask whether the chosen channels or the effects satisfy further linear identities. We give a perturbation which removes all additional dependencies within each list of procedures while preserving the strict violation. This optional argument is separate from the Lean proof.

Write $j$ for a computational coordinate. Use the phases

$$
\exp\left(\frac{2\pi\mathrm{i}j}{d}\left(a+c+\frac{u}{m}\right)
          +\mathrm{i}\epsilon u j^2\right)
$$

with $u=i$ for the transformations and $u=y+\delta$ for the tests, replacing $a$ with the outcome $b$ for the latter. The original construction has $\epsilon=0$ and $\delta=1/2$. For each fixed $u$, the vectors still form a Fourier basis translated by a common diagonal unitary. The channel averages are unchanged.

Index the rows of the probability matrix by $(i,a)$ and its columns by $(y,b)$. Both counts are $md$. The equal list averages and measurement normalizations bound the rank by $1+m(d-1)$. We can attain this rank while retaining the strict violation.

At $\delta=0$ the probability matrix is the Gram matrix of the rank-one projectors in the Hilbert–Schmidt inner product. Fourier transforming the label $a$ splits their span into disjoint matrix diagonals $j-\ell=r$ modulo $d$. The zero diagonal contributes one dimension. On a nonzero diagonal the $m$ rows are, up to a nonzero factor in each column, the powers $0,\ldots,m-1$ of the $d$ numbers

$$
z_{j\ell}=\exp\left(\frac{2\pi\mathrm{i}(j-\ell)}{dm}
                    +\mathrm{i}\epsilon(j^2-\ell^2)\right).
$$

For a fixed residue $r$ between $1$ and $d-1$, the signed difference $j-\ell$ is either $r$ or $r-d$. The values of $(j-\ell)(j+\ell)$ are distinct within each group, and the two groups have opposite signs. Hence any pair of nodes agrees only for an isolated set of values of $\epsilon$. Choose $\epsilon$ arbitrarily small avoiding all such coincidences. Each nonzero diagonal then has rank $m$ by the Vandermonde determinant, since $m\leq d$.

By continuity choose this $\epsilon$ small enough that there is still a violation at $\delta=1/2$. Some minor of order $1+m(d-1)$ is nonzero at $\delta=0$. Its determinant is real analytic in $\delta$, so it cannot vanish on an interval around $1/2$. Pick $\delta$ there with a nonzero minor and a strict violation. Any linear identity among the channels would induce a row identity, and any identity among effects a column identity. The only dependencies left are precisely the $m-1$ already accounted for on each side. This perturbation does not remove the common averages of the composite preparations.
