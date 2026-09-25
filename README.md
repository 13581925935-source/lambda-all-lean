# Λ_all Structure Theory — Lean 4 Formalization

Machine-verified algebraic core of the Λ_all lattice structure for the Kida-flow
Navier–Stokes regularity program. **Pure Lean 4 core + omega** — no Mathlib
dependency, builds in seconds.

Author: Michael Chin (ORCID 0009-0003-3677-2635)
Part of the research project "Navier–Stokes existence and smoothness:
symmetry, self-frustration, and computer-assisted evidence".

## Build

```bash
lake build        # Lean 4.34.0 (see lean-toolchain)
```

## Modules

| File | Content | Main theorems |
|------|---------|---------------|
| `LambdaAll.lean` | Λ_o / Λ_e / Λ_all lattices: parity arithmetic and closure | `lamAll_add_lamAll` (closure), `lamO_disj_lamE` (disjointness), `five_odds_no_zero_sum` (5-fold parity selection rule) |
| `LambdaAll2.lean` | Finitely-supported Fourier coefficients `FC`, convolution, real-support parity | `five_mul_zero_mode_eq_zero` (**S₄ = 0, algebraic core**: five Λ_o-supported factors have zero zero-mode), `three_mul_zero_mode_eq_zero` |
| `KidaPeak.lean` | Kida peak-point exact algebra (Gaussian integers, ×24 scaling) | `kida_peak_closed_form` (24∇u(x\*) = 24σ·L pure antisymmetric, u(x\*) = 0, 8ω(x\*) = (0,0,−16σ)), `kida_peak_S_zero` — verified by `decide` |
| `S4Factorize.lean` | Parity factorization: 2ⁿ-selection expansion, uniform parity propagation, disjoint-support distributivity, finite-sum Fubini | `prod_expansion`, `S4_factorize_structure` (surviving terms carry ≥1 even factor), `S4_zero_of_even_zero` (Theorem 1 re-derived via factorization) |

## Axiom audit

`#print axioms` on all main theorems: `[propext, Classical.choice, Quot.sound]`
or fewer (`KidaPeak` theorems: `propext` (+ `Quot.sound`) only; `prod_expansion`
does not use `Classical.choice`). **No `sorry`, no custom axioms.**

## Mathematical scope (honest boundary)

These files verify the **algebraic core** of the Λ_all structure theory:

1. Mode closure and the 5-fold parity selection rule (odd+odd+odd+odd+odd ≠ 0);
2. Vanishing of the vortex-stretching quartic integral S₄ for purely odd
   (Λ_o-supported) spectral data — finite-truncation form of Theorem 1 of the
   companion analysis paper;
3. Exact Kida peak-point identities (S = 0 at all 8 peak vorticity locations);
4. The parity factorization: in the 2⁵-term multilinear expansion of the
   S₄ integrand for ω = ω_o + ω_e, all odd-parity terms vanish structurally
   and every surviving term contains at least one ω_e factor (the combinatorial
   skeleton of the estimate |S₄| ≤ C‖ω‖∞⁴‖ω_e‖∞/‖ω‖₄⁴).

**Not formalized here** (documented in file headers): the analytic bridge
(torus integral = zero-mode Fourier coefficient; Fourier orthogonality),
norms and Hölder inequalities, and any statement about general initial data.
These results do not constitute progress on the Clay millennium problem.

## Relation to DNS findings

W56 forced-DNS experiments showed that floating-point roundoff seeds
mixed-parity modes which amplify exponentially above |ω| ≈ 150–180
(an "unstable invariant"): the algebraic idealization verified here is the
exact-arithmetic statement that roundoff breaks. Regularity is unaffected —
see the companion DNS reports.

## Citation context

Companion analysis paper: "Spectral self-frustration in the Kida flow"
(Paper 2, 27 pp., submission to Nonlinearity). The formalization tags along
as an independently checkable appendix; commit hash to be fixed in the data
availability statement upon publication.
