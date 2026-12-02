import Mathlib

/-!
# Fubini's theorem on differentiation — statement A (Noether)

Source (Wikipedia, "Fubini's theorem on differentiation", after F. Jones, *Lebesgue Integration
on Euclidean Space*, pp. 527–529; G. Fubini 1915):

> Assume `I ⊆ ℝ` is an interval and that for every natural number `k`, `f_k : I → ℝ` is an
> increasing function. If `s(x) := ∑_{k=1}^∞ f_k(x)` exists for all `x ∈ I`, then for almost any
> `x ∈ I`, the derivatives exist and are related as `s'(x) = ∑_{k=1}^∞ f_k'(x)`.
-/

namespace TuriMath.FubiniDifferentiation.A

open MeasureTheory

/-- Fubini's theorem on differentiation.

Mapping from the source to the Lean, one line each:
* "`I ⊆ ℝ` is an interval" — `I : Set ℝ` with `I.OrdConnected`: exactly the order-convex subsets
  of `ℝ`, i.e. every interval (open, closed, half-open, bounded, unbounded; degenerate ones too).
* "for every natural number `k`, `f_k : I → ℝ`" — `f : ℕ → ℝ → ℝ`; only the values on `I` enter the
  hypotheses. Indexing from `0` instead of `1` (issue note: makes no difference).
* "`f_k` is increasing" — `MonotoneOn (f k) I` (non-decreasing on `I`, per the issue note).
* "`s(x) := ∑ f_k(x)` exists for all `x ∈ I`" — `∀ x ∈ I, Summable (fun k => f k x)`;
  `s` is then the real sum `fun y => ∑' k, f k y`.
* "for almost any `x ∈ I`" — `∀ᵐ x, x ∈ I → …` for Lebesgue measure `volume` on `ℝ`.
* "the derivatives exist" — there are reals `d k` and `D` with `HasDerivAt (f k) (d k) x` for every
  `k` and `HasDerivAt s D x` (two-sided derivatives; a.e. point of `I` is interior, so only values
  on `I` matter and one-sided derivatives at endpoints are irrelevant).
* "`s'(x) = ∑ f_k'(x)`" — `HasSum d D`: the series of derivatives converges, with sum `s'(x)`.

Choice: `HasDerivAt` with existential derivative values rather than `deriv`, so that existence and
the value are both stated explicitly and no junk value of `deriv` can make the claim vacuous. -/
def Statement : Prop :=
  ∀ (I : Set ℝ) (f : ℕ → ℝ → ℝ),
    I.OrdConnected →
    (∀ k, MonotoneOn (f k) I) →
    (∀ x ∈ I, Summable (fun k => f k x)) →
    ∀ᵐ x, x ∈ I →
      ∃ (d : ℕ → ℝ) (D : ℝ),
        (∀ k, HasDerivAt (f k) (d k) x) ∧
        HasDerivAt (fun y => ∑' k, f k y) D x ∧
        HasSum d D

/-! ## Sanity section: the hypotheses can all hold at once -/

/-- A nondegenerate interval with nonzero increasing terms: `I = [0, 1]`, `f_k(x) = x / 2^k`. -/
example :
    let I : Set ℝ := Set.Icc 0 1
    let f : ℕ → ℝ → ℝ := fun k x => x * (1 / 2 : ℝ) ^ k
    I.OrdConnected ∧ (∀ k, MonotoneOn (f k) I) ∧ (∀ x ∈ I, Summable (fun k => f k x)) := by
  intro I f
  refine ⟨Set.ordConnected_Icc, fun k => ?_, fun x _ => ?_⟩
  · intro a _ b _ hab
    exact mul_le_mul_of_nonneg_right hab (by positivity)
  · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left x

/-- The whole real line with the zero functions. -/
example :
    let I : Set ℝ := Set.univ
    let f : ℕ → ℝ → ℝ := fun _ _ => 0
    I.OrdConnected ∧ (∀ k, MonotoneOn (f k) I) ∧ (∀ x ∈ I, Summable (fun k => f k x)) := by
  intro I f
  exact ⟨Set.ordConnected_univ, fun _ => monotoneOn_const, fun _ _ => summable_zero⟩

end TuriMath.FubiniDifferentiation.A
