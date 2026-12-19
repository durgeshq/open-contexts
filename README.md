# OpenContexts contributions

**Both proposed solutions are entirely AI-generated.** I asked OpenAI Codex to look for solutions, try to find counterexamples and check the proofs against the questions as stated. Codex developed the arguments, wrote the papers and summaries, and produced the Lean proofs and Python checks. I make no claim of independent human verification.

## [45. A parity-oblivious task for a single qubit](45/)

Alice is given a sign on one of the three axes $X,Y,Z$. Bob transforms the system she sends him. Charlie is asked about one axis. How is he to know whether to return Alice's sign or its opposite?

A single stabilizer qubit suffices. The best probability of success in a noncontextual model is $5/6$. We give a classical model on eight states which attains this bound.

[Problem 45](https://www.open-contexts.com/problems/protocols-powered-by-transformation-contextuality) · [Summary](45/Summary.md) · [Paper](45/OpenContexts45.pdf) · [Read online](45/Result.md) · [Lean theorem](45/OpenContexts45.lean#L135) · [Verification](45/Verification.md)

## [15. A cyclic test for transformation contextuality](15/)

Suppose we have two lists of three transformations with the same average. How well can we recover a label if we change the required answer in just one of four comparisons? A qubit succeeds with probability at most $2/3$, a noncontextual model with probability at most $3/4$, and a qutrit with probability $(4+2\sqrt{3})/9$.

The construction works for all $d\geq 2$. It uses condition (ii) with the preparation and measurement lists fixed. [Remark 3.1](15/Result.md#the-role-of-the-transformations) explains why the conclusion changes if we retain the mixture identities of the transformed states as preparations.

[Problem 15](https://www.open-contexts.com/problems/transformation-contextuality-in-higher-dimensions) · [Summary](15/Summary.md) · [Paper](15/OpenContexts15.pdf) · [Read online](15/Result.md) · [Lean theorem](15/OpenContexts15.lean#L75) · [Verification](15/Verification.md)

Each folder is a separate Lean project. The [instructions for 45](45/#checking-the-proof) and [instructions for 15](15/#checking-the-proof) explain how to reproduce the checks. Each paper is available in PDF, Markdown and LaTeX.
