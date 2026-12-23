# AntitheticOmega — Lean 4 verification of the ω-limit dichotomy

This is a Lean 4 + Mathlib formalization of the argument in `../notes/omega_limit_dichotomy.md`, which is the second proof in the paper in `../paper/` (Sections 4 to 6 there). The paper's first proof, via the Poincaré–Bendixson theorem of Mallet-Paret and Smith, covers cascades of any length and is not formalized here. The argument concerns the 4-dimensional antithetic system

```
ẋ₁ = α₁ − α₂ x₁ x₄,   ẋ₂ = α₃ x₁ − α₄ x₂,   ẋ₃ = α₅ x₂ − α₆ x₃,   ẋ₄ = α₇ x₃ − α₈ x₁ x₄
```

It holds for all αᵢ > 0.

## The result

```lean
theorem Antithetic.omega_dichotomy (C : CitedFacts P S) {p : V4} (hp : p ∈ Orth) :
    omega S p = {eqm P} ∨ IsPeriodicOrbit S (omega S p)
```

In words: for every initial condition in the closed orthant, the ω-limit set is either the single point `{e}` or a nonconstant periodic orbit.

The theorem is proved **relative to** `C : CitedFacts P S`. This structure bundles textbook and literature theorems that are stated for this system but not formalized here; see the table below. They enter as ordinary hypotheses, not as Lean `axiom`s.

`lake env lean AxiomsCheck.lean` prints the following for the main theorem and every lemma it uses:

```
[propext, Classical.choice, Quot.sound]
```

These are Lean's three standard axioms. There is no `sorryAx` and no `native_decide` (`Lean.ofReduceBool`). The finite sign-pattern checks use `decide +kernel`, which the kernel checks.

## What is machine-checked

### `SignVariation.lean`: sign-variation combinatorics on ℝ⁴

- Definitions of `sMinus` (s⁻) and `sPlus` (s⁺), and of `P2m = {s⁻ ≤ 1}` and `P2p = {s⁺ ≤ 1}`.
- `s⁻ ≤ s⁺`, invariance under scaling, and the duality `sMinus_D : s⁻(Dx) + s⁺(x) = 3` with `D = diag(1,−1,1,−1)`.
- `{s⁻ ≥ k}` is open, `P2p` is open, `P2m` is closed, and `P2p ⊆ interior P2m`.
- `no_three_dim`: every subspace of dimension ≥ 3 contains a nonzero vector with s⁻ ≥ 2. The proof uses the explicit plane `{(a+b, −a, a−b, b)}`.

### `LemmaS.lean`: the abstract cone lemmas

- `cone_estimate`: CDC Lemma 2, in a general form. If Q is an open cone and ker T \ {0} ⊆ Q, then c‖x‖ ≤ ‖Tx‖ for x ∉ Q.
- `lemmaS`: Lemma S, via the Cantor-intersection argument. A closed cone K that is mapped into its interior and contains no subspace of dimension > dim E_top meets a dominated invariant subspace E_bot only in 0.
- `corollaryS`: for the linearization,
  - E₃ \ {0} ⊆ {s⁻ ≥ 2};
  - E₁ \ {0} ⊆ P²₊.

  Part 1 is the fact that the CDC proof of Prop. 3 uses without proof.

### `System.lean`: the algebra of the vector field

- Explicit formula for the equilibrium; `e > 0`; uniqueness of the equilibrium in all of ℝ⁴.
- The Jacobian, and the exact secant identity `f(x) − f(e) = J((x+e)/2)(x−e)`.
- `secant_pattern`: on the orthant, the secant matrix has the strongly 2-cooperative sign pattern.
- The Taylor identity `f(e+z) = J(e)z + g(z)`, with `‖g(z)‖ ≤ (α₂+α₈)‖z‖²`.
- The cyclic Mallet-Paret–Smith form.

### `Main.lean`: the dynamics

- Basic facts about ω-limit sets.
- Lyapunov stability of e together with e ∈ ω gives ω = {e}.
- A comparison lemma for `u' ≤ −2μu + K u√u`.
- **Case I**: if s⁻ ≥ 2 forever, then x(t) → e. This uses the Lyapunov form on E₃, the cone estimate and Corollary S(2).
- **Case II**: if s⁻ ≤ 1 at some time, then ω = {e}. This uses WM, Butler–McGehee tangency, Corollary S(1) and the cone estimate.
- `omega_eq_singleton` and `omega_dichotomy`.

## What is assumed (`structure CitedFacts` in `Main.lean`)

| Field | Content | Source / why it holds for this system |
|---|---|---|
| `wm` | If s⁻(x(t₀) − e) ≤ 1 and x(t₀) ≠ e, then s⁺(x(t) − e) ≤ 1 for all t > t₀ | Weiss–Margaliot, strong 2-cooperativity, applied to `ż = J((x+e)/2) z`. The identity (`secant`) and the sign pattern (`secant_pattern`) are proved here. |
| `Φ`, `Φ_add`, `Φ_zero`, `Φ_gen` | The linear flow `Φ t = exp(t J(e))` | Definition. `Φ_gen` only identifies Φ; the proof does not use it. |
| `Φ_wm` | WM for the constant matrix J(e) | Weiss–Margaliot. |
| `E1`, `E3`, `disj`, `dim1`, `dim3`, `inv1`, `inv3` | Real generalized eigenspaces of {λ₁,λ₂} and {λ₃,λ₄} | Linear algebra. The split needs Re λ₂ > Re λ₃: J(e)^[2] is Metzler and irreducible (CDC Lemma 3), plus Perron–Frobenius. |
| `domB`, `domF` | Backward and forward exponential dominance between E₁ and E₃ | The same spectral gap, plus Jordan-form estimates. |
| `M`, `μ`, `lyap`, `kerM` | A Lyapunov form on E₃: `M = L∘π₃` with ⟪M J z, M z⟫ ≤ −μ‖Mz‖² | Re λ₃, Re λ₄ < 0. All characteristic coefficients are positive and tr J(e) < 0. |
| `π1`, `kerπ1` | The spectral projection onto E₁ along E₃ | Linear algebra. |
| `localStructure` | If e is not stable, e ∈ ω(p) and ω(p) ≠ {e}, then ω(p) contains r ≠ e whose orbit tends to e tangent to E₃ | Butler–McGehee, plus one of two cases. **Re λ₁ > 0:** stable manifold theorem; λ₁ is then non-real, so E^u = E₁. **Re λ₁ = 0:** center-manifold reduction, a repelling weak focus, and the Pliss reduction principle. |
| `prop2` | If e ∉ ω(p), then ω(p) is a nonconstant periodic orbit | CDC 2025 Prop. 2 (Poincaré–Bendixson for strongly 2-cooperative systems), with boundedness from SCL 2026 Thm. 1. |

`Semiflow P` packages one more assumption: existence of a forward flow on the orthant, with forward invariance, the semigroup law, the ODE, continuity, and the fact that e is fixed. It is the solution map of the ODE, which SCL 2026 shows is global and bounded.

Every field is a true statement about the actual system, so the hypotheses are not vacuous. The formalization covers the paper-specific reasoning. It does not cover general spectral theory or the invariant-manifold theorems, which are not in Mathlib in usable form.

## Building

The project is pinned to Lean `v4.37.1` and Mathlib tag `v4.37.1`.

```bash
lake build
```

```bash
lake env lean AxiomsCheck.lean
```

If the Mathlib cache (`lake exe cache get`) is unreachable, `lake build` compiles the needed part of Mathlib from source. That is about 5,300 jobs.

## Layout

```
AntitheticOmega/Imports.lean        Mathlib imports
AntitheticOmega/SignVariation.lean  s⁻, s⁺, duality, topology, no 3-dim subspace in P²₋
AntitheticOmega/LemmaS.lean         cone estimate, Lemma S, Corollary S
AntitheticOmega/System.lean         the vector field, equilibrium, Jacobian, secant/Taylor identities
AntitheticOmega/Main.lean           Semiflow, CitedFacts, Case I, Case II, main theorem
AxiomsCheck.lean                    #print axioms for the main results
```
