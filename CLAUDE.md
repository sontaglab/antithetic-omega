# Notes for Claude Code

This repository holds the note "Every ω-limit set of antithetic integral feedback around a
linear cascade is the equilibrium or a periodic orbit" (E. D. Sontag), its Lean formalization
and numerics. This file summarizes the state of the work so that a new session can pick it up.

## State of the paper (December 23, 2026)

- `paper/antithetic_omega.tex` is the current version, and `paper/antithetic_omega.pdf` is its
  compiled PDF. Earlier versions are in the git history.
- Theorem 1 covers an antithetic controller around a cascade of any length n ≥ 1, measured at
  the last stage (system (1)). The four-dimensional system (2) is the case n = 2, with
  (k₁, d₁, k₂, d₂) = (α₃, α₄, α₅, α₆).
- First proof, for every n (Sections 2 and 3):
  - Proposition 2 gives boundedness and an eventual lower bound on x₁. The bound on x₁ via
    the controller difference L follows Khammash's note (Section 2.1 there); the auxiliary
    function bounding x_{n+2} is that of Wafi, de Oliveira and Sontag.
  - In the coordinates (L, x₁, …, x_{n+1}), with L = α₈x₁ − α₂x_{n+2}, the loop is a monotone
    cyclic feedback system with Δ = −1 on R × (0, ∞) × Rⁿ.
  - The Main Theorem of Mallet-Paret and Smith (J. Dynam. Differential Equations 2 (1990)
    367–421, p. 369) allows homoclinic or heteroclinic sets only at equilibria with
    Δ det(−Df) ≥ 0. Here det(−DF(ê)) = α₂α₇e₁∏kⱼ > 0, so they are excluded for every n,
    whether or not ê is hyperbolic. Other pages cited: Lemma 3.10 (p. 395, nonhyperbolic case
    on p. 398), Theorem 4.1(a) (p. 408), Remarks 4.1–4.2 (p. 409), Proposition 1.1
    (p. 373), Theorem 2.6 (p. 378).
- Second proof, for n = 2 only (Sections 4 to 6; its consequences are in Section 7): the
  original argument via strong 2-cooperativity and the spectral lemma (Lemma 12,
  Corollary 14). This is the proof that `lean/` formalizes; the first proof is not formalized.
- Khammash's note ("Equilibria, periodic orbits, and tori in antithetic integral feedback",
  manuscript, December 22, 2026) was written after a preliminary version of this note was sent
  to him. The paper credits it with simplifying the boundedness criterion, giving a simple proof
  for n > 2, and presenting a counterexample to generalizations to other positive linear
  systems.

## Conventions

- Build the paper: `cd paper && pdflatex antithetic_omega.tex` three times. Check the log for
  errors, overfull boxes and undefined references, and commit the PDF together with the .tex.
- LaTeX layout: 11pt, Times (`mathptmx`), `microtype`, 1 in margins,
  `\parskip=5pt plus 1pt minus 1pt`, `\parindent0pt`.
- Theorem-like environments share one counter and are numbered globally (Theorem 1,
  Proposition 2, ...), not by section.
- Writing: no em-dashes. Avoid "is worth recording" and similar phrases, "breaks" in the sense
  of an argument failing, "lives" in the figurative sense, and "carry the argument" and similar
  phrases.
- Prefer displayed equations to long inline formulas, for reading clarity.
- When proposing edits to a .tex file, give exact line numbers and the exact LaTeX to replace or
  insert.
- Build the Lean project with `cd lean && lake build && lake env lean AxiomsCheck.lean`.
