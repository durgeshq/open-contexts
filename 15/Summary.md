This is a fully AI-generated candidate solution to Problem 15. OpenAI Codex did the research, wrote this account and formalised the proof in Lean 4.

### Result

Suppose we have two lists of three transformations with the same average. We apply one transformation to a fixed state and ask one of two questions. The first asks for the label $a$ of the transformation. The second also asks for $a$, except that on the first list it asks for $a-1$ modulo three.

We show that a qubit succeeds with probability at most $2/3$ and a noncontextual model with probability at most $3/4$. A qutrit succeeds with probability $(4+2\sqrt{3})/9$.

The construction works for every $d\geq 2$. For $m=\max\{2,\lceil d/2\rceil\}$ lists of $d$ transformations, the tight noncontextual bound is $1-1/(2m)$. A system of dimension $k$ scores at most $k/d$. The Fourier construction in dimension $d$ exceeds the noncontextual bound, whereas no smaller dimension can do so.

### Scope and method

For condition (ii) we keep the preparation and measurement lists fixed. Once the transformation identities are deleted, a classical register can record the list and the label and reproduce any table. If one adds the transformed states as new preparations and keeps their mixture identities, the same argument gives preparation contextuality. This distinction is explained in Remark 3.1.

Codex formalised the main result and ran the numerical and exhaustive checks. I am sharing this as a partial result for review. I make no claim of having independently verified the proof or its formalisation.
