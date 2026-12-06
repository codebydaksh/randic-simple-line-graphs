# X02 · Lean proof of the strict lower bound for r ≥ 4

codebydaksh · 6 December 2026

For a nonempty finite simple graph G without isolated vertices or an induced star with r leaves, with integer r ≥ 4, the modified Randić index is strictly greater than 2|V(G)|/r². Connectedness is unnecessary. GlobalBound.lean proves the original X02.LowerBoundGoal and prints the axioms of X02.global_capped_lower_bound and X02.lowerBoundGoal_proved.

## Reproduce

Use Lean 4.35.0 and the dependency revisions in lake-manifest.json. In a checkout with the pinned mathlib dependencies available, run this command in the directory containing lakefile.toml:

    lake build +GlobalBound:olean

The first module defines the finite graph assumptions, modified index and capped weights. MotzkinStraus proves the weighted clique inequality. Neighbourhood applies it to the complement on the open neighbourhood. ClosedEdge bounds the actual edge weight in each closed neighbourhood. GlobalBound sums those estimates and counts the same quantity by edges.

The logs record the successful individual module runs with mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679. The package configuration groups those same sources into one portable project. The final two axiom reports list propext, Classical.choice and Quot.sound. The warnings in the logs concern style and deprecated names.

## Scope and citation

The manuscript is X02 v0.2, https://doi.org/10.5281/zenodo.24853015. This supplement records subsequent formal verification. The r = 3 endpoint, the connected cascade construction, the limiting upper bound and hence the exact infimum still require separate Lean proofs. The manuscript gives the analytical arguments. Human review and external independent review of sharpness remain pending.

Please credit codebydaksh and link to https://github.com/codebydaksh/randic-simple-line-graphs. Verify file integrity with sha256sum -c SHA256SUMS.txt.

## Endpoint and sharpness lemmas

EndpointCascade.lean proves the support-neighbour adjacency lemma for claw-free graphs and the outer limit of the explicit fixed-depth expression. These were checked after archive revision 0.2.1. They are intermediate results toward the endpoint and the cascade theorem. Build this module with `lake build +EndpointCascade:olean`.

LeafAndCascade.lean verifies the strict claw-free bound at minimum degree two, the weighted support-clique identity, the affine block identification over prime-power residue rings, and the two-stage witness conditional on graph-level fixed-depth convergence. Build with `lake build +LeafAndCascade:olean`.
