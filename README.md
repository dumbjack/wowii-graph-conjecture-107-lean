# Written on the Wall II — Conjecture 107 Disproof in Lean 4

Formalization of the disproof of **Written on the Wall II, Conjecture 107** (`WrittenOnTheWallII.GraphConjecture107.conjecture107`) from [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture107.lean) in Lean 4 (`v4.36.0`).

## Statement

WOWII Conjecture 107 claimed that for every nontrivial finite connected simple graph $G$,

$$\alpha(G) \le \max_v \mathrm{dist}_{\mathrm{even}}(v) \cdot \left\lceil \tfrac{1}{2} \, \mathrm{dist}_{\mathrm{avg}}(B, V) \right\rceil,$$

where $\alpha(G)$ is the independence number, $\mathrm{dist}_{\mathrm{even}}(v)$ is the number of vertices at even distance from $v$ (including $v$), $B$ is the periphery (vertices of maximum eccentricity), and $\mathrm{dist}_{\mathrm{avg}}(B, V)$ is the average positive distance over ordered pairs in $B \times V$.

The theorem `WrittenOnTheWallII.GraphConjecture107.conjecture107` proves the negation of this claim.

## Counterexample & Proof Overview

Take the $10$-vertex graph on `Fin 10` with the $15$ edges `0-6, 1-6, 2-7, 2-8, 2-9, 3-7, 3-8, 3-9, 4-7, 4-8, 4-9, 5-9, 6-7, 6-8, 6-9`:

- **Exact distance matrix**: Certified via $1$-Lipschitzness along edges (lower bound) and geodesic step existence (upper bound), yielding connectivity, $\mathrm{diam}(G) = 3$, and the periphery $B = \{0, 1, 2, 3, 4, 5, 7, 8\}$.
- **Even-distance counts**: Every vertex $v \in \mathrm{Fin}\,10$ has $\mathrm{dist}_{\mathrm{even}}(v) = 5$, so $\max_v \mathrm{dist}_{\mathrm{even}}(v) = 5$.
- **Average periphery distance**: Over the $72$ positive-distance pairs in $B \times V$, the distances sum to $144$, giving $\mathrm{dist}_{\mathrm{avg}}(B, V) = 2$ and $\lceil 2/2 \rceil = 1$.
- **Independence number**: $\{0, 1, 2, 3, 4, 5\}$ is an independent set of size $6$, so $\alpha(G) \ge 6 > 5 \cdot 1$.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build` compiles `Solution` with 0 errors, 0 warnings, and 0 `sorry`
- **Axioms**: `propext`, `Classical.choice`, `Quot.sound` only
- **Statement fidelity**: `set_option pp.all true` output for `SimpleGraph.maxEccentricityVertices`, `SimpleGraph.distEven`, and `WrittenOnTheWallII.GraphConjecture107.conjecture107` matches `Challenge.lean` identically

## References

- E. DeLaViña, *Written on the Wall II: Conjectures of Graffiti.pc*, Conjecture 107: https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html
- `google-deepmind/formal-conjectures`: https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture107.lean

## Contributions and license

- Project lead: 洪浩淼 (Hong Haomiao)
- License: Apache-2.0

Hong Haomiao directed the project and maintains the repository. Gemini Neon generated and debugged the Lean proofs. Codex reviewed the metadata, recompiled the Lean files and checked the target signatures and axioms. The intentional placeholders in `Challenge.lean` specify the comparison targets.
