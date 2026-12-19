# OpenContexts contributions

**Both proposed solutions were generated entirely by AI.** OpenAI Codex developed the arguments, wrote the papers and summaries, and produced the Lean proofs and Python checks. I asked Codex to look for counterexamples and to check each argument against the question as stated. I make no claim of independent human verification.

Each numbered folder corresponds to a problem on [OpenContexts](https://www.open-contexts.com/).

| Problem | Paper | Proof and checks |
| --- | --- | --- |
| [45 · Protocols powered by transformation contextuality](45/) | [A parity-oblivious task for a single qubit](45/OpenContexts45.pdf) | [Read online](45/Result.md) · [Lean](45/OpenContexts45.lean) · [Verification](45/Verification.md) |
| [15 · Transformation contextuality in arbitrarily high dimensions](15/) | [A cyclic test for transformation contextuality in dimensions two and higher](15/OpenContexts15.pdf) | [Read online](15/Result.md) · [Lean](15/OpenContexts15.lean) · [Verification](15/Verification.md) |

## 45. What can one qubit do?

Charlie is asked about $X$. Should he return the sign Alice was given for $X$, or the opposite of the sign she was given for $Z$? Both cases occur. We show how a single stabilizer qubit allows him to give the correct answer every time. The best a noncontextual model can do is $5/6$. [Summary](45/Summary.md)

## 15. When do we need a qutrit?

Two lists of three transformations have the same average. What can we learn about a label in a list by asking one of two questions? For the test in the paper, a qubit scores at most $2/3$ and a noncontextual model at most $3/4$. A qutrit scores about $0.829345$. The construction extends to every dimension from two upwards. [Remark 3.1](15/Result.md#the-role-of-the-transformations) explains which identities are removed in the second condition of the problem. [Summary](15/Summary.md)

## Checking a contribution

Open the numbered folder and follow its README. Each folder is a separate Lean project with pinned dependencies. The verification notes explain the mathematical assumptions and which claims are formalized.

The [OpenContexts contribution guide](https://www.open-contexts.com/contribute) explains how to submit a result or comment on one.
