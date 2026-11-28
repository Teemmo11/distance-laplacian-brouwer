# On the Distance Laplacian Analog of Brouwer's Conjecture

Zhou, Wang, and Chai proposed that for each connected graph $G$, the sum
$U_r(G)$ of the $r$ largest distance Laplacian eigenvalues is at most
$W(G)+\binom{r+2}{3}$, where $W(G)$ is the Wiener index. Huang established
sufficient order bounds for graphs of bounded diameter and graphs of large
maximum degree. [Zhou, Wang, and Chai (2025)](https://doi.org/10.1007/s40314-025-03095-0) ·
[Huang (2026)](https://doi.org/10.3934/math.20261314)

[Paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Bibliography](paper/references.bib)

## Results

1. Every path $P_n$ with $n\ge4$ violates the inequality for some $r$.
2. For diameter at most $D\ge2$, the paper gives a sufficient order bound
   of order $D^{3/2}$. The minimum threshold is $6$ at $D=2$, and its
   growth with $D$ remains open.
3. For maximum degree $\Delta(G)=n-2$, the exact threshold is $8$, with
   the seven-vertex broom $B(3,4)$ as a counterexample. For general
   $\Delta(G)=n-k$, the paper gives a sufficient bound of order $k^{3/2}$.
4. Every cycle $C_n$ with $n\ge3$ satisfies the inequality for all $r$.
   The paper characterizes equality as $(n,r)=(4,2)$.

## Lean formalization

- **Unconditional in Lean** — the path violations, the cycle inequalities,
  the exact broom certificate, the diameter algebraic bound, the
  vertex-cover lemmas, and the underlying spectral inequalities.
- **Explicit Brouwer hypothesis** — `theorem2_bounded_diameter` assumes
  `BrouwerInequality` for the relevant distance-threshold graphs. The theorem
  `theorem3_delta_n_minus_2_upper` assumes it on the distance-at-least-two
  graph. The paper invokes the ordinary Laplacian result for these premises.
  [Kothari and Tudose (2026)](https://arxiv.org/abs/2606.12197)

The path excess asymptotic, the general maximum-degree asymptotic bound,
and the cycle equality characterization are results of the paper.

## Reproduction

Install Elan, Git, and PowerShell 7. The Lean 4.20.0 toolchain and Mathlib
revisions are pinned in [lean-toolchain](lean-toolchain) and
[lake-manifest.json](lake-manifest.json). From the repository root:

```sh
lake exe cache get
lake build
pwsh -NoProfile -File scripts/audit.ps1
pwsh -NoProfile -File scripts/final_verify.ps1
pwsh -NoProfile -File scripts/rational_certs.ps1
pwsh -NoProfile -File scripts/frontier_search.ps1
```

The release build completed without warnings. The source scan found no
proof placeholders or custom axiom declarations. Each of the ten declarations
in [Audit.lean](DistanceLaplacianBrouwer/Audit.lean) depends only on
`propext`, `Classical.choice`, and `Quot.sound`. GitHub Actions runs the
Lean build and audit on pushes and pull requests.

The scripts reproduce the finite numerical checks, generate integer
Rayleigh certificate vectors, and search selected families of bounded-diameter
graphs for counterexamples.

Build the paper with a full TeX Live installation:

```sh
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

Citation metadata is in [CITATION.cff](CITATION.cff). The code, Lean
formalization, and scripts carry the [MIT License](LICENSE). Copyright in the
manuscript source and PDF is reserved by Teemmo.
