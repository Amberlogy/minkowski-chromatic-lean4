# Five-Colour Lower Bounds for Regular Polygon Minkowski Planes (Lean 4 + Verified SAT)

Lean 4 formalisations, exact unit-distance graphs, and verification instructions accompanying the preprint:

> **King Tat Wong**, *The chromatic number of the Minkowski plane with a regular 14-, 16-, 18-, 20-, 22- or 24-gon as unit ball is at least five*, arXiv:2611.35035 [math.CO, math.MG], Nov 2026 (submitted to *Discrete & Computational Geometry*).

## Main Result

Let $P_{2n}$ denote the regular $2n$-gon centred at the origin in $\mathbb{R}^2$. This repository provides finite unit-distance graphs proving:

$$\chi(\mathbb{R}^2, P_{2n}) \ge 5 \quad \text{for } 2n \in \{14, 16, 18, 20, 22, 24\},$$

resolving six open cases of Problem 5.1 of Exoo, Fisher, and Ismailescu (2021). Combined with Gehér's upper bound ($\chi \le 6$ for $2n \le 22$) and Chilakamarri's upper bound ($\chi \le 7$ for $2n = 24$), this yields:

- $\chi(\mathbb{R}^2, P_{2n}) \in \{5, 6\}$ for $2n \in \{14, 16, 18, 20, 22\}$
- $5 \le \chi(\mathbb{R}^2, P_{24}) \le 7$

| $2n$ | Vertices | Edges | $\|U\|$ | $\|U+U\|$ | 4-core | Lean 4 Theorems | CNF Emitter | Bound |
| :---: | :---: | :---: | :---: | :---: | :---: | :--- | :--- | :---: |
| **14** | 225 | 1,176 | 42 | 841 | 841 | `P14.edge_unit`, `P14.chi_P14_ge_five` | `lake exe emit_cnf_p14` | $\{5, 6\}$ |
| **16** | 960 | 5,248 | 80 | 3,073 | 2,753 | `P16.edge_unit`, `P16.chi_P16_ge_five` | `lake exe emit_cnf_p16` | $\{5, 6\}$ |
| **18** | 612 | 3,042 | 54 | 1,405 | 1,369 | `P18.edge_unit`, `P18.chi_P18_ge_five` | `lake exe emit_cnf` | $\{5, 6\}$ |
| **20** | 1,861 | 11,615 | 140 | 9,501 | 8,441 | `P20.edge_unit`, `P20.chi_P20_ge_five` | `lake exe emit_cnf_multi` | $\{5, 6\}$ |
| **22** | 5,577 | 40,603 | 154 | 11,529 | 10,847 | `P22.edge_unit`, `P22.chi_P22_ge_five` | `lake exe emit_cnf_p22` | $\{5, 6\}$ |
| **22 (alt)** | 6,517 | 42,394 | 154 | 11,529 | 10,055 | `P22b.edge_unit`, `P22b.chi_P22b_ge_five` | `lake exe emit_cnf_p22b` | $\{5, 6\}$ |
| **24** | 1,296 | 8,616 | 168 | 13,609 | 13,609 | `P24.edge_unit`, `P24.chi_P24_ge_five` | `lake exe emit_cnf_multi` | $[5, 7]$ |

*Note: The 6,517-vertex graph (`P22b`) is a secondary certified graph in the 22-gon norm, not the primary graph named in Theorem 1.*

## Zero-Trust Verification Architecture

Every claim rests on a language-model-independent verification chain meeting at the DIMACS CNF files:

1. **Exact Geometry in Lean 4:** For every graph above, Lean 4 formally proves that every recorded edge has exact $P_{2n}$-norm $1$ (`edge_unit`) and that unsatisfiability of the corresponding 4-colouring CNF implies $\chi(\mathbb{R}^2, P_{2n}) \ge 5$ (`chi_P*_ge_five`). All theorems depend solely on Lean's three standard axioms: `propext`, `Classical.choice`, and `Quot.sound`.
2. **Independent Edge Checkers:** All edges are additionally confirmed by three code-disjoint checkers (exact arithmetic in $\mathbb{Z}[\alpha]$, sector-coordinate algebraic signs, and decimal interval arithmetic backed by hand-proved cyclotomic separation lemmas).
3. **Byte-Exact CNF Bridge & Verified SAT (`cake_lpr`):** Each `lake exe emit_cnf*` target reproduces the hashed DIMACS CNF file byte for byte. Unsatisfiability is produced by **CaDiCaL**, checked by **`drat-trim`** and **`lrat-check`**, and formally verified by **`cake_lpr`** (handling LRAT proofs up to 18.8 GB for the un-broken 16-gon encoding, 16.9 GB for the 24-gon, and 54.2 GB for the secondary 22-gon).

## Repository Contents & Permanent Zenodo Archives

Due to GitHub's 100 MB file-size limit, this repository hosts the lightweight **Lean 4 source packages** (`P14`–`P24` and `P22b`), unit-distance graph files (`graphs/`), and documentation (`README.txt`).

All multi-gigabyte **DRAT and LRAT proof certificates**, CNF files, and SHA-256 manifests are permanently archived on Zenodo:

- **14-, 18-, 20-, 22-, and 24-gon certificates & all Lean 4 sources:** [doi:10.5281/zenodo.24458454](https://doi.org/10.5281/zenodo.24458454)
- **16-gon graph, CNF, DRAT, and LRAT certificates (triangle & single-unit encodings):** [doi:10.5281/zenodo.24458031](https://doi.org/10.5281/zenodo.24458031)

## Author & Links

- **King Tat Wong** — Independent Mathematical Researcher, Hong Kong
- **ORCID:** [0009-0003-4009-3619](https://orcid.org/0009-0003-4009-3619)
- **Preprint:** [arXiv:2611.35035](https://arxiv.org/abs/2611.35035)
- **License:** MIT License (code & Lean sources); CC-BY 4.0 (Zenodo certificate archives)
