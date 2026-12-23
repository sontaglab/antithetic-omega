# ω-limit sets of antithetic integral feedback around a linear cascade

Claim: for every number n ≥ 1 of stages and all positive parameters, every ω-limit set in the
nonnegative orthant of the antithetic integral feedback loop around a cascade of n stable
first-order stages, measured at the last stage, is either the equilibrium or a nonconstant periodic
orbit. The case n = 2 is the 4-d antithetic system.

The paper gives two proofs.

- For every n: in the coordinates (L, x₁, …, xₙ₊₁), with L = α₈x₁ − α₂xₙ₊₂, the closed loop is a
  monotone cyclic feedback system with negative feedback. The Poincaré–Bendixson theorem of
  Mallet-Paret and Smith (1990), including its determinant condition, then gives the result.
- For n = 2: an argument based on strong 2-cooperativity and a spectral lemma. This is the proof
  formalized in Lean.

| Folder | Contents |
|---|---|
| `paper/` | LaTeX paper (`antithetic_omega.tex`) and compiled PDF |
| `lean/` | Lean 4 + Mathlib formalization of the second proof (n = 2); see `lean/README.md` for what is proved vs. assumed |
| `numerics/` | Python scripts for the numerical checks for n = 2 (numpy, scipy, mpmath) |
| `notes/` | Original Markdown write-up of the n = 2 argument |

Build the Lean project:

```bash
cd lean && lake build && lake env lean AxiomsCheck.lean
```

Compile the paper:

```bash
cd paper && pdflatex antithetic_omega.tex && pdflatex antithetic_omega.tex
```
