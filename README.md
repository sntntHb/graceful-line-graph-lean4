# Minimal Connected Counterexample to the Graceful Line-Graph Converse (FORM-21600 / arXiv:2602.05059 Problem 2) in Pure Lean 4

[![Verify Lean 4](https://github.com/sntntHb/graceful-line-graph-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/graceful-line-graph-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24805221.svg)](https://doi.org/10.5281/zenodo.24805221)

Machine-checked negative resolution in **pure Lean 4 (`v4.36.0`) core** (zero external imports, complete kernel-verified proofs with no placeholders or compiled-evaluation shortcuts, standard axioms only) of **Open Problem 2** from A. Kulkarni, M. Chakraborty, and J. Bagga, *Evaluating Large Language Models on Solved and Unsolved Problems in Graph Theory: Implications for Computing Education* ([arXiv:2602.05059](https://arxiv.org/abs/2602.05059), Section 2.1; Unsolved Science `FORM-21600`).

- **Version DOI (`v1.0.0`):** [10.5281/zenodo.24805221](https://doi.org/10.5281/zenodo.24805221)
- **Concept DOI (all versions):** [10.5281/zenodo.24805220](https://doi.org/10.5281/zenodo.24805220)

## Problem Statement

From Section 2.1 of [arXiv:2602.05059](https://arxiv.org/abs/2602.05059):

> For a finite simple graph $`G = (V, E)`$, its *line graph* $`L(G)`$ has vertex set $`E`$ with two vertices adjacent whenever the corresponding edges of $`G`$ share an endpoint. A graph $`H`$ with $`m`$ edges is *graceful* if there is an injection $`f : V(H) \to \{0, 1, \dots, m\}`$ such that the induced edge labels $`\{|f(u) - f(v)| : uv \in E(H)\}`$ equal $`\{1, 2, \dots, m\}`$.
>
> **Problem 2 (Open):** *If $`L(G)`$ is graceful, is $`G`$ graceful?*

## Main Results

**Answer:** **No**, even for finite, simple, $`2`$-connected graphs.

1. **Minimal Connected Counterexample (`form_21600_problem_2_disproof`):**
   Let $`G = \overline{K_2} + 2K_2`$ be the $`2`$-connected simple graph on $`n = 6`$ vertices $`\{0, 1, 2, 3, 4, 5\}`$ with $`m = 10`$ edges:
   $$E(G) = \{(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,5),(3,4)\}.$$
   - **Connectivity (`counterexampleG_connected`):** $`G`$ is connected (indeed $`2`$-connected, degree sequence $`(3,3,3,3,4,4)`$).
   - **Non-gracefulness of $`G`$ (`counterexampleG_not_graceful`):** By normalizing any putative graceful labeling via the automorphism group of $`G`$ ($`0 \leftrightarrow 1`$, $`2 \leftrightarrow 5`$, $`3 \leftrightarrow 4`$, $`(2,5) \leftrightarrow (3,4)`$) and complement symmetry ($`x \mapsto 10 - x`$), we reduce to $`1{,}343`$ canonical leaf checks and verify unconditionally in the Lean 4 kernel that no graceful labeling of $`G`$ exists.
   - **Gracefulness of $`L(G)`$ (`lineGraph_counterexampleG_graceful`):** The line graph $`L(G)`$ has $`10`$ vertices and $`24`$ edges, and admits the explicit graceful labeling (indexed in the edge order of $`E(G)`$ above):
     $$f_L = [22, 20, 15, 4, 0, 24, 23, 10, 19, 3] \in \{0, 1, \dots, 24\}^{10},$$
     whose $`24`$ edge differences cover $`\{1, 2, \dots, 24\}`$ bijectively.

2. **Eulerian Line-Graph Parity Invariance (`rosa_parity_obstruction`, `eulerian_lineGraph_parity_invariant`, `no_rosa_eulerian_counterexample`):**
   Why is $`n = 6`$ the minimum possible order of a connected counterexample?
   - We formalize **Rosa's Parity Theorem**: any even-degree simple graph $`H`$ with $`|E(H)| \equiv 1 \text{ or } 2 \pmod{4}`$ is not graceful.
   - Using the exact handshaking formula $`2|E(L(G))| = \sum_{v \in V(G)} d_G(v)(d_G(v)-1)`$ and the congruence $`2k(2k-1) \equiv 2k \pmod{8}`$, we prove for **every** even-degree simple graph $`G`$ that $`L(G)`$ also has all degrees even and satisfies
     $$|E(L(G))| \equiv |E(G)| \pmod{4}.$$
   - Consequently, no Eulerian graph failing Rosa's parity condition (including all $`28`$ labeled non-graceful connected graphs on $`n \le 5`$ vertices: $`C_5`$, the bowtie $`F_2`$, and $`K_5`$) can ever have a graceful line graph.
   - Exhaustive verification in [`verify_all.py`](verify_all.py) over all $`772`$ labeled connected graphs on $`n \le 5`$ vertices confirms that $`n = 6`$ is the exact minimum order of a connected counterexample.

## Limitations & Scope

- This work resolves Open Problem 2 (*"If $`L(G)`$ is graceful, is $`G`$ graceful?"*) in [arXiv:2602.05059](https://arxiv.org/abs/2602.05059) by exhibiting and formally verifying a minimal connected ($`2`$-connected) counterexample and proving the general Eulerian parity obstruction.
- Full classification of all graphs $`G`$ with graceful $`L(G)`$ remains open and is outside the scope of this refutation.
- The LaTeX write-up [`graceful_line_graph.tex`](graceful_line_graph.tex) accompanies [`GracefulLineGraph.lean`](GracefulLineGraph.lean).

## Reproduction

Run the pure-stdlib Python verifier and Lean 4 (`v4.36.0`) kernel check:

```bash
python verify_all.py
lean GracefulLineGraph.lean
```

Or with the Unsolved Science formal verifier (inside `Okidoki9903/unsolved-science`):

```bash
python tools/lean_check.py --require-compile --require-kernel-recheck path/to/GracefulLineGraph.lean
```

## References

- A. Kulkarni, M. Chakraborty, and J. Bagga, *Evaluating Large Language Models on Solved and Unsolved Problems in Graph Theory: Implications for Computing Education*, [arXiv:2602.05059](https://arxiv.org/abs/2602.05059) (2026), Section 2.1, Problem 2.
- A. Rosa, *On certain valuations of the vertices of a graph*, Theory of Graphs (Internat. Symposium, Rome, July 1966), Gordon and Breach (1967), 349–355.
- J. A. Gallian, *A Dynamic Survey of Graph Labeling*, Electronic Journal of Combinatorics (DS6).
- Unsolved Science `FORM-21600`: https://unsolvedscience.org
