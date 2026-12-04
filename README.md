# A Counterexample to the Quarter-Order Randić Bound for Simple Line Graphs

Author/Developer: `codebydaksh`  
Version: v1.0.0 (2026-12-04) — preliminary research note; human review pending.

This note gives a negative answer to the **second** question of Problem 3.5 of [Aleksandar Ilić, arXiv:2612.04870v1](https://arxiv.org/abs/2612.04870v1). The construction directly adapts Ilić's multigraph examples to simple bipartite roots. For k=576, s=329474, r=1728, the exact normalized Randić index is 2683/10752 < 1/4. An infinite family and an asymptotic upper bound are included. No claim is made about the exact infimum, minimal counterexample size, or first discovery.

## Files
- `manuscript.pdf`: self-contained mathematical note (PDF upload pending).
- `manuscript.tex`: LaTeX source.
- `verify.py`: standard-library Python exact arithmetic and small explicit incidence checks.
- `verification.log`: replay output.
- `SHA256SUMS.txt`: integrity manifest (excluding itself; includes the prepared PDF).

## Reproduce
Run `python3 verify.py` (no external dependencies). The huge witness is encoded by its integer parameters, not materialized. To compile the paper, run `pdflatex manuscript.tex` twice with a standard LaTeX installation.

## Status and attribution
The proof passed an independent AI review and exact replay; human review and full priority clearance are pending. The public note is not peer-reviewed. ChatGPT assisted with construction, proof, code and drafting; Claude independently checked the proof and suggested a sharper family threshold. Credit Ilić's Construction 3.1 and Remark 3.4(a,b), and Zhang and Wu's 2022 antecedent. No priority guarantee is made. Private referee correspondence is not included.

Suggested citation: codebydaksh (2026), *A Counterexample to the Quarter-Order Randić Bound for Simple Line Graphs*, preliminary research note, v1.0.0, 4 December 2026.

## Follow-up: Track X01 M04 R02 (4 December 2026)

[The Sharp Randić Bound for Connected Claw-Free Graphs](Track_X01_M04_R02/Track_X01_M04_R02_README.md) gives the unrestricted strict bound R′(G) > 2|V(G)|/9 and exact infima 2/9 for all three indices, addressing Problem 3.5(1). Preliminary AI-reviewed research note; human review and comprehensive priority clearance pending. The M01 manuscript and reproducibility files are unchanged.

## Consolidated preprint v0.2

[The sharp constant 2/9 for Randić-type indices of claw-free graphs](Track_X01_Preprint_v0.2/Track_X01_Preprint_v0.2_README.md) combines the two research notes in one preliminary preprint, with source, exact certificates, verification log and checksum manifest. Human review and comprehensive priority clearance remain pending. The M01 and M04 manuscript sources and verification files are preserved. The original M01 checksum manifest describes the original release snapshot, before the root README was extended.
