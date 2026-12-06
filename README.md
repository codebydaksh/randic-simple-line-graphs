# The sharp constant 2/9 for Randić-type indices of claw-free graphs

The principal manuscript is the [consolidated preprint, version 0.2](Track_X01_Preprint_v0.2/Track_X01_Preprint_v0.2.pdf), published on 4 December 2026. It gives the strict lower bound for the modified Randić index on connected claw-free graphs and proves that the normalized infimum for each of the three indices is 2/9. Human expert review and comprehensive priority clearance remain pending.

[Zenodo record and reproducibility archive](https://zenodo.org/records/24841398) · [Version DOI](https://doi.org/10.5281/zenodo.24841398) · [All versions](https://doi.org/10.5281/zenodo.24841397)

## Follow-up on induced-star-free graphs

On 5 December 2026, codebydaksh published [X02 v0.2 on Zenodo](https://doi.org/10.5281/zenodo.24853015), addressing Problem 2 of X01. The preprint gives the common sharp infimum 2/r² for the three normalized indices on graphs excluding an induced star with r leaves. Its supplement includes eight checked Lean lemmas from the lower-bound argument. Human review and independent review of the sharpness construction remain pending.

On 6 December 2026, the [Lean supplement](Track_X02_Lean/README.md) formalized the full strict modified Randić lower bound for r ≥ 4. The [versioned archive](https://doi.org/10.5281/zenodo.24887235) includes the checked sources and build logs. The r = 3 endpoint and cascade sharpness remain separate formal milestones.

## Citation

codebydaksh (2026). *The sharp constant 2/9 for Randić-type indices of claw-free graphs*. Version 0.2. Zenodo. https://doi.org/10.5281/zenodo.24841398

When using the proof or research, please credit codebydaksh, cite the version DOI and link to [this repository](https://github.com/codebydaksh/randic-simple-line-graphs). The [replay instructions](Track_X01_Preprint_v0.2/Track_X01_Preprint_v0.2_README.md) accompany the preprint. Historical manifests describe their original snapshots. The root README has since been updated.

## Historical M01 note

A Counterexample to the Quarter-Order Randić Bound for Simple Line Graphs

Author/Developer: `codebydaksh`  
Version: v1.0.0 (2026-12-04) — preliminary research note; human review pending.

This note gives a negative answer to the **second** question of Problem 3.5 of [Aleksandar Ilić, arXiv:2612.04870v1](https://arxiv.org/abs/2612.04870v1). The construction directly adapts Ilić's multigraph examples to simple bipartite roots. For k=576, s=329474, r=1728, the exact normalized Randić index is 2683/10752 < 1/4. An infinite family and an asymptotic upper bound are included. No claim is made about the exact infimum, minimal counterexample size, or first discovery.

## Files
- `manuscript.pdf`: self-contained mathematical note.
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
