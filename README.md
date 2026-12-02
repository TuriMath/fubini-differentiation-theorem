# Fubini's theorem on differentiation

Let `I ⊆ ℝ` be an interval and `fₖ : I → ℝ` increasing functions such that `s(x) = ∑ₖ fₖ(x)` exists for all `x ∈ I`. Then for almost every `x ∈ I` all the `fₖ` and `s` are differentiable at `x`, and `s′(x) = ∑ₖ fₖ′(x)`.

**Source:** Wikipedia, "Fubini's theorem on differentiation", after F. Jones, *Lebesgue Integration on Euclidean Space* (2001), pp. 527–529; G. Fubini (1915).
**Status:** verified, Tier 3.

## What is checked

`Theorems/FubiniDifferentiation/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

`A` was proved directly. The core is on a compact `[a,b]`: the tails `rₙ = s − ∑_{k<n} fₖ` are monotone. At almost every interior `x`, the partial sums of `fₖ′` are bounded by `s′`, and the defect `L = s′ − ∑ fₖ′` satisfies `0 ≤ L ≤ rₙ′` a.e. Mathlib's integral bound for monotone derivatives gives `∫L ≤ rₙ(b) − rₙ(a) → 0`, so `L = 0` a.e. A general interval follows by a countable cover with rational endpoints.

Main Mathlib lemmas: `MonotoneOn.ae_differentiableWithinAt_of_mem`, `MonotoneOn.intervalIntegrable_deriv`, `MonotoneOn.intervalIntegral_deriv_mem_uIcc`, `HasDerivWithinAt.nonneg_of_monotoneOn`, `aemeasurable_of_tendsto_metrizable_ae`, `integral_eq_zero_iff_of_nonneg_ae`, `summable_of_sum_range_le`, `hasSum_le`.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
