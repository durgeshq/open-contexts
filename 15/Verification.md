# Checking Problem 15

[Problem](https://www.open-contexts.com/problems/transformation-contextuality-in-higher-dimensions) · [Paper](OpenContexts15.pdf) · [Lean theorem](OpenContexts15.lean) · [Build instructions](README.md)

The statement checked here is the one updated on 9 December 2026. It specifies finite lists of preparations, transformations, measurements and outcomes, together with three lists of linear identities. In our case the numbers are $1,md,m,d$. There is one input, the usual measurement normalizations and a common average of the $d$ channels in each list.

## Where to start a human review

OpenAI Codex proposed the argument, wrote the manuscript and the code, and ran the checks. No independent human endorsement is claimed.

1. Read [the statement of the witness](OpenContexts15.lean#L37-L49) alongside [the score](Game.lean#L16-L34). Trace the closing question for label zero in [the permutation](Construction.lean#L16-L24).
2. Compare [the noncontextual model](Kernels.lean#L16-L26) with [the model after deletion](ClassicalModels.lean#L29-L40). After deletion the register may reveal the list. The validity of this step depends on the precise meaning of condition (ii).
3. In [the quantum realisation](OpenContexts15.lean#L19-L29), check that the very same input is used for every gate and that the averaged maps agree on every matrix. The lower-dimensional bound allows even more freedom. It uses [arbitrary states and POVMs](Dimension.lean#L15-L23).

The [log](verification.txt) reports axiom dependencies for 27 named results. These counts refer to the declarations explicitly checked for axioms. The optional rank argument below is separate from the formalisation.

## What the main theorem says

For each integer $d\geq 2$, `CycleWitness.witness` proves the following statements together.

1. Every noncontextual model satisfies the bound.
2. A classical register attains it.
3. Any $k$-dimensional strategy with $k<d$ also satisfies it, even if the output of every channel can be chosen separately.
4. Our table is realized by a fixed state, unitary conjugations with equal averages on all matrices, and projective measurements in dimension $d$.
5. The table strictly violates the bound.
6. After removal of the channel identities, every conditional probability table has a model with a finite classical register.

The proof compares the same linear functional in all cases. In the code `n` is the last index $m-1$, and `last d` computes this index. The two trials for $T_{i,a}$ ask $M_i$ for $a$ and $M_{i-1}$ for $a$, except that $i=0$ changes the latter answer to $a-1$. Thus each list contributes $2d$ tests. The function `score` divides by $2(n+1)d$. The shift is the permutation `previous`. In particular `previous` sends zero to $d-1$.

| File | What to check |
| --- | --- |
| [Kernels.lean](Kernels.lean) | `Model` uses one probability law, Markov kernels, and normalized measurable readouts. `propagated` applies the equality of kernel sums to the common input. `observed_eq` shows that extending the list by repetition outside the experiment changes no observed probability. |
| [Cycle.lean](Cycle.lean) | `one_error` follows the requested labels along the chain. `min_sum` allows an independent minimum at each list. `total_cost` integrates against the common sum of output measures, whose mass is $d$. |
| [Game.lean](Game.lean) | `score_eq` equates the mean success and one minus the mean error. `dimension_limit` averages the state discrimination bound over all questions. |
| [ClassicalModels.lean](ClassicalModels.lean) | `attained` uses the normalized writer from `Kernels.lean`. `deletion` exhibits both the deterministic update and normalized readout for an arbitrary table. |
| [Dimension.lean](Dimension.lean) | `trace_bound` diagonalizes a positive trace-one state. `edge_bound` then sums over the permuted effects of a POVM, with no assumption about their ranks. |
| [Phase.lean](Phase.lean) | `orthogonal` evaluates the zero sums of roots of unity. `amplitude` evaluates the nonzero geometric sum using the chord length on the unit circle. |
| [Waves.lean](Waves.lean) | `dephasing` evaluates each matrix entry. `unitary`, `input`, `measurement`, `projective`, `output` and `overlap` check the quantum devices and the Born probabilities. |
| [Construction.lean](Construction.lean) | `offset_second` checks the closing question including $a=0$. `successes` and `quantum_score` compute the score of the stated devices. |
| [Advantage.lean](Advantage.lean) | `threshold` gives both inequalities for the selected $m$. In the last strict step $\pi^2<12\leq 6m$. |
| [OpenContexts15.lean](OpenContexts15.lean) | `Realized` lists the physical conditions. `realization` supplies the matrices. `witness` combines the six statements. |

## Three possible objections

**What if the hidden state spaces are infinite?** Both spaces have arbitrary measurable structures. The proof takes a minimum over the $d$ labels of a channel list. These finite minima are measurable. The proof uses no conditional density of the label given a hidden state.

**Does the dimension bound require sharp measurements, a pure input or commutativity?** None of these is needed. For each group of $d$ tests every outcome occurs exactly once as the requested answer. Positivity and normalization give the bound $k/d$ even if a different mixed state is supplied on every test in the group. When $d$ is even and at least four, the upper bound at $k=d-1$ equals the noncontextual bound. This suffices because violation is strict.

**Which identities survive deletion?** The problem asks for a model relative to the listed scenario with the transformation identities deleted. On this reading the input list still has one entry and the effects still obey normalization. Writing $(i,a)$ and reading out the row of the table respects both. If all the outputs $T_{i,a}(\rho)$ are added as preparations and their equal mixtures are imposed *even after deletion*, the common output law is still required. The same cycle then proves preparation contextuality. This construction does not settle that stronger question.

## Are extra identities needed?

No. The main theorem is relative to the specified lists. The following optional observation shows that even accidental linear relations among the channels or among the effects can be avoided. It is a separate analytic argument, outside the Lean theorem.

Write $j$ for a computational coordinate. Use the phases

$$
\exp\left(\frac{2\pi\mathrm{i}j}{d}\left(a+c+\frac{u}{m}\right)
          +\mathrm{i}\epsilon u j^2\right)
$$

with $u=i$ for the transformations and $u=y+\delta$ for the tests, replacing $a$ with the outcome $b$ for the latter. The original construction has $\epsilon=0$ and $\delta=1/2$. Each list is still a common diagonal unitary times a Fourier basis. The channel averages are unchanged.

There are $md$ rows and $md$ columns of the probability matrix. The equal list averages and measurement normalizations bound the rank by $1+m(d-1)$. We can attain this rank while retaining the strict violation.

At $\delta=0$ the probability matrix is the Gram matrix of the rank-one projectors in the Hilbert–Schmidt inner product. Fourier transforming the label $a$ splits their span into disjoint matrix diagonals $j-\ell=r$ modulo $d$. The zero diagonal contributes one dimension. On a nonzero diagonal the $m$ rows are, up to a nonzero factor in each column, the powers $0,\ldots,m-1$ of the $d$ numbers

$$
z_{j\ell}=\exp\left(\frac{2\pi\mathrm{i}(j-\ell)}{dm}
                    +\mathrm{i}\epsilon(j^2-\ell^2)\right).
$$

For a fixed residue $r$ between $1$ and $d-1$, the signed difference $j-\ell$ is either $r$ or $r-d$. The values of $(j-\ell)(j+\ell)$ are distinct within each group, and the two groups have opposite signs. Hence any pair of nodes agrees only for an isolated set of values of $\epsilon$. Choose $\epsilon$ arbitrarily small avoiding all such coincidences. Each nonzero diagonal then has rank $m$ by the Vandermonde determinant, since $m\leq d$.

By continuity choose this $\epsilon$ small enough that there is still a violation at $\delta=1/2$. Some minor of order $1+m(d-1)$ is nonzero at $\delta=0$. Its determinant is real analytic in $\delta$, so it cannot vanish on an interval around $1/2$. Pick $\delta$ there with a nonzero minor and a strict violation. Any linear identity among the channels would induce a row identity, and any identity among effects a column identity. The only dependencies left are precisely the $m-1$ already accounted for on each side. This perturbation does not remove the common averages of the composite preparations.

## Scope of the checks

The [log](verification.txt) lists the axiom dependencies and module replays. The kernel replay checks declarations against their imports. It is not an independent human review. The [Python tests](check.py) enumerate by measurement instead of by channel. They check the scored entries, dephasing, the writer and the model after deletion for dimensions 2 through 32. Exhaustive label enumeration and a numerical check of the optional rank observation run through dimension 8. The general inequalities are proved analytically and in Lean.

The dimension-one remark in the paper is separate from the theorem for $d\geq 2$. No priority claim or acceptance by OpenContexts is implied.
