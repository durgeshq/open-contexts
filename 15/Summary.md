This proposed solution to Problem 15 is entirely AI-generated. OpenAI Codex developed the argument, wrote the paper and this summary, and carried out the Lean and Python checks.

### The test

Take two lists of three transformations with the same average. We apply one transformation to a fixed state and make one of two measurements. Both ask for the label $a$, except that on the first list the second asks for $a-1$ modulo three.

A qubit succeeds with probability at most $2/3$ and a noncontextual model with probability at most $3/4$. A qutrit succeeds with probability $(4+2\sqrt{3})/9$.

For each $d\geq 2$ we use $m=\max\lbrace 2,\lceil d/2\rceil\rbrace$ lists of $d$ transformations. Going once around the cycle forces at least one disagreement. This gives the tight noncontextual bound $1-1/(2m)$. A system of dimension $k$ scores at most $k/d$. Adapting the phases of Barrett, Kent and Pironio gives a violation in dimension $d$. No smaller dimension suffices.

### Condition (ii) and checks

We delete the transformation identities and keep the preparation and effect lists fixed. A classical register can then record the list and label and reproduce every table. If the transformed states are added as preparations and their equal averages retained, every violation is preparation contextual. Our construction fails this stronger requirement. See Remark 3.1.

I asked Codex to check the proof against the question. Lean checks both the deletion and the bound when the averages are retained. I make no claim of independent human verification.
