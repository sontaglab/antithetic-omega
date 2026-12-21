# ω-limit sets of the 4-d antithetic integral feedback system

Claim: for all positive parameters, every ω-limit set of the 4-d antithetic system in the
nonnegative orthant is either the equilibrium or a nonconstant periodic orbit.

| Folder | Contents |
|---|---|
| `paper/` | LaTeX paper (`antithetic_omega.tex`) and compiled PDF |
| `lean/` | Lean 4 + Mathlib formalization; see `lean/README.md` for what is proved vs. assumed |
| `numerics/` | Python scripts for the numerical checks (numpy, scipy, mpmath) |
| `notes/` | Original Markdown write-up of the argument |

Build the Lean project:

```bash
cd lean && lake build && lake env lean AxiomsCheck.lean
```

Compile the paper:

```bash
cd paper && pdflatex antithetic_omega.tex && pdflatex antithetic_omega.tex
```
