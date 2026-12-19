This proposed solution to Problem 45 is entirely AI-generated. OpenAI Codex developed the protocol and proof, wrote the paper and this summary, and carried out the Lean and Python checks.

### The task

Suppose Charlie is asked about $X$. Alice may have been given $(X,+)$ and Bob the identity. Charlie should then answer $+$. If Alice was given $(Z,+)$ and Bob applied $X$ followed by a Hadamard, Charlie should answer $-$. How is Charlie to distinguish these two cases?

He simply measures $X$. We show that measuring the Pauli asked for works in every round. One system passes from Alice to Bob to Charlie and they share no randomness. The referee chooses the question using Alice's axis and Bob's bit.

Averaging over Alice's sign hides her axis. Averaging over Bob's Pauli hides whether he applied the Hadamard. We show that a single stabilizer qubit wins with probability one. Every noncontextual strategy, irrespective of dimension, wins with probability at most $5/6$. Eight classical states suffice to attain the bound.

### Proof and checks

As Lillystone, Wallman and Emerson observed, a Pauli preserves the product of three signs and a Hadamard reverses it. Hence the answers disagree on at least one question. How do we use this when individual gates can have different output laws? We take a minimum over the Pauli label before using the equality of the two averages.

I asked Codex to look for errors in the proof and its formalization. Reversing Bob's gates, for instance, spoils eight of the 48 rounds. I make no claim of independent human verification.
