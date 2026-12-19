# OpenContexts contributions

These are proposed solutions to problems on [OpenContexts](https://www.open-contexts.com/). Each folder contains the statement we address, a proof, the Lean sources and instructions for checking them.

| Problem | Paper | Proof and checks |
| --- | --- | --- |
| [45 · Protocols powered by transformation contextuality](45/) | [A parity-oblivious task for a single qubit](45/OpenContexts45.pdf) | [Read online](45/Result.md) · [Lean](45/OpenContexts45.lean) · [Verification](45/Verification.md) |
| [15 · Transformation contextuality in arbitrarily high dimensions](15/) | [A cyclic test for transformation contextuality in dimensions two and higher](15/OpenContexts15.pdf) | [Read online](15/Result.md) · [Lean](15/OpenContexts15.lean) · [Verification](15/Verification.md) |

## 45. What can one qubit do?

Charlie receives a system and a question about one of three signs. How can we use the fact that Bob's gate changes the product of the three signs if Charlie is asked for just one of them? The choice of question lets a qubit win every round. For a noncontextual model the best possible score is $5/6$.

## 15. When do we need a qutrit?

Two lists of three transformations have the same average. What can we learn about a label in a list by asking one of two questions? For the test in the paper, a qubit scores at most $2/3$ and a noncontextual model at most $3/4$. A qutrit scores about $0.829345$. The construction extends to every dimension from two upwards. [Remark 3.1](15/Result.md#the-role-of-the-transformations) explains exactly which identities are removed in the second condition of the problem.

## Checking a contribution

Open the numbered folder and follow its README. Each folder is a separate Lean project with pinned dependencies. The verification notes explain the mathematical assumptions and which claims are formalized.

AI was used to develop the arguments, write the manuscripts and produce the verification code. Each contribution includes a disclosure. The [OpenContexts review process](https://www.open-contexts.com/contribute) determines the status of a proposed solution.
