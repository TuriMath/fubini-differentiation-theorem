import Mathlib

/-!
# Fubini's theorem on differentiation: statement B (Gauss)

Source (Wikipedia, "Fubini's theorem on differentiation", after F. Jones, *Lebesgue Integration on
Euclidean Space*, pp. 527–529; G. Fubini 1915):

> Assume `I ⊆ ℝ` is an interval and that for every natural number `k`, `f_k : I → ℝ` is an increasing
> function. If `s(x) := ∑_{k=1}^∞ f_k(x)` exists for all `x ∈ I`, then for almost any `x ∈ I`, the
> derivatives exist and are related as `s'(x) = ∑_{k=1}^∞ f_k'(x)`.

## Mapping, one line per part of the quote

* "`I ⊆ ℝ` is an interval"            ↦ `I : Set ℝ` with `∀ a ∈ I, ∀ b ∈ I, ∀ c, a ≤ c → c ≤ b → c ∈ I`
  (any interval: open, closed, half-open, bounded or not, also empty or a point).
* "for every natural number `k`, `f_k : I → ℝ`" ↦ `f : ℕ → ℝ → ℝ`; only the values on `I` enter the
  hypotheses, values off `I` are arbitrary. Indexing from `k = 0` instead of `1` (issue note).
* "`f_k` is an increasing function"   ↦ `∀ k, ∀ x ∈ I, ∀ y ∈ I, x ≤ y → f k x ≤ f k y` (non-decreasing).
* "`s(x) := ∑ f_k(x)` exists for all `x ∈ I`" ↦ a function `s : ℝ → ℝ` with the partial sums
  `∑_{k<n} f k x` tending to `s x` as `n → ∞`, for every `x ∈ I`. This is ordinary (partial-sum)
  convergence of the series, as in the source; it is deliberately NOT Mathlib's `Summable`, which over
  `ℝ` means absolute convergence and would be a stronger hypothesis.
* "for almost any `x ∈ I`"             ↦ `∀ᵐ x ∂volume, x ∈ I → …` (Lebesgue measure on `ℝ`).
* "the derivatives exist"             ↦ `HasDerivAt s D x` and `HasDerivAt (f k) (d k) x` for every `k`
  (two-sided derivatives; endpoints of `I` are a null set, so this loses nothing).
* "`s'(x) = ∑ f_k'(x)`"                ↦ the partial sums `∑_{k<n} d k` tend to `D`.
-/

namespace TuriMath.FubiniDifferentiation.B

open Filter Topology MeasureTheory Finset

/-- Fubini's theorem on differentiation, elementary phrasing. -/
def Statement : Prop :=
  ∀ (I : Set ℝ) (f : ℕ → ℝ → ℝ) (s : ℝ → ℝ),
    -- `I` is an interval
    (∀ a ∈ I, ∀ b ∈ I, ∀ c : ℝ, a ≤ c → c ≤ b → c ∈ I) →
    -- every `f k` is increasing (non-decreasing) on `I`
    (∀ k : ℕ, ∀ x ∈ I, ∀ y ∈ I, x ≤ y → f k x ≤ f k y) →
    -- the series `∑ f k x` converges to `s x` at every `x ∈ I`
    (∀ x ∈ I, Tendsto (fun n : ℕ => ∑ k ∈ range n, f k x) atTop (𝓝 (s x))) →
    -- conclusion: for almost every `x ∈ I` ...
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ I →
      ∃ (D : ℝ) (d : ℕ → ℝ),
        HasDerivAt s D x ∧
        (∀ k : ℕ, HasDerivAt (f k) (d k) x) ∧
        Tendsto (fun n : ℕ => ∑ k ∈ range n, d k) atTop (𝓝 D)

/-! ## Sanity section: the hypotheses can all hold at once -/

/-- Trivial instance: `I = ℝ`, all `f k = 0`, `s = 0`. -/
example :
    let I : Set ℝ := Set.univ
    let f : ℕ → ℝ → ℝ := fun _ _ => 0
    let s : ℝ → ℝ := fun _ => 0
    (∀ a ∈ I, ∀ b ∈ I, ∀ c : ℝ, a ≤ c → c ≤ b → c ∈ I) ∧
    (∀ k : ℕ, ∀ x ∈ I, ∀ y ∈ I, x ≤ y → f k x ≤ f k y) ∧
    (∀ x ∈ I, Tendsto (fun n : ℕ => ∑ k ∈ range n, f k x) atTop (𝓝 (s x))) := by
  refine ⟨fun _ _ _ _ _ _ _ => Set.mem_univ _, fun _ _ _ _ _ _ => le_rfl, fun x _ => ?_⟩
  simp

/-- A non-trivial instance: `I = [0, 1]`, `f k x = x / 2 / 2^k` (increasing), `s x = x`. -/
example :
    let I : Set ℝ := Set.Icc 0 1
    let f : ℕ → ℝ → ℝ := fun k x => x / 2 / 2 ^ k
    let s : ℝ → ℝ := fun x => x
    (∀ a ∈ I, ∀ b ∈ I, ∀ c : ℝ, a ≤ c → c ≤ b → c ∈ I) ∧
    (∀ k : ℕ, ∀ x ∈ I, ∀ y ∈ I, x ≤ y → f k x ≤ f k y) ∧
    (∀ x ∈ I, Tendsto (fun n : ℕ => ∑ k ∈ range n, f k x) atTop (𝓝 (s x))) := by
  refine ⟨fun a ha b hb c hac hcb => ⟨ha.1.trans hac, hcb.trans hb.2⟩, fun k x _ y _ hxy => ?_,
    fun x _ => (hasSum_geometric_two' x).tendsto_sum_nat⟩
  show x / 2 / 2 ^ k ≤ y / 2 / 2 ^ k
  gcongr

/-- The hypotheses allow conditional (non-absolute) convergence: constant functions
`f k x = (-1)^k / (2k+1)` on `I = ℝ` are increasing, and their series is Leibniz's series for `π/4`. -/
example :
    let I : Set ℝ := Set.univ
    let f : ℕ → ℝ → ℝ := fun k _ => (-1 : ℝ) ^ k / (2 * k + 1)
    let s : ℝ → ℝ := fun _ => Real.pi / 4
    (∀ a ∈ I, ∀ b ∈ I, ∀ c : ℝ, a ≤ c → c ≤ b → c ∈ I) ∧
    (∀ k : ℕ, ∀ x ∈ I, ∀ y ∈ I, x ≤ y → f k x ≤ f k y) ∧
    (∀ x ∈ I, Tendsto (fun n : ℕ => ∑ k ∈ range n, f k x) atTop (𝓝 (s x))) :=
  ⟨fun _ _ _ _ _ _ _ => Set.mem_univ _, fun _ _ _ _ _ _ => le_rfl,
    fun _ _ => Real.tendsto_sum_pi_div_four⟩

/-- ... and that series is not absolutely convergent, so `Summable` would have been a stronger
hypothesis than the source's. -/
example : ¬ Summable (fun k : ℕ => (-1 : ℝ) ^ k / (2 * k + 1)) := by
  intro h
  have h1 : Summable (fun k : ℕ => (1 : ℝ) / (2 * k + 1)) := by
    refine h.abs.congr fun k => ?_
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow]
    congr 1
    exact abs_of_pos (by positivity)
  have h2 : Summable (fun k : ℕ => (1 : ℝ) / (2 * ((k : ℝ) + 1))) :=
    h1.of_nonneg_of_le (fun k => by positivity) fun k => by
      gcongr
      linarith
  have h3 : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) := by
    refine (h2.mul_left 2).congr fun k => ?_
    field_simp
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by simpa using h3))

/-! ## Concrete checks of the conclusion on the instance `f k x = x / 2 / 2^k`, `s x = x` -/

/-- At `x = 1/2` (inside `[0, 1]`): `s' = 1`, `f_k' = 1/2/2^k`, and `∑ 1/2/2^k = 1`, as the theorem
predicts. -/
example :
    ∃ (D : ℝ) (d : ℕ → ℝ),
      HasDerivAt (fun x : ℝ => x) D (1 / 2) ∧
      (∀ k : ℕ, HasDerivAt (fun x : ℝ => x / 2 / 2 ^ k) (d k) (1 / 2)) ∧
      Tendsto (fun n : ℕ => ∑ k ∈ range n, d k) atTop (𝓝 D) := by
  refine ⟨1, fun k => 1 / 2 / 2 ^ k, hasDerivAt_id _, fun k => ?_,
    (hasSum_geometric_two' 1).tendsto_sum_nat⟩
  exact ((hasDerivAt_id _).div_const 2).div_const _

/-- The first two partial sums of the derivative series: `1/2` and `1/2 + 1/4 = 3/4`, climbing to `1`. -/
example : ∑ k ∈ range 2, (1 : ℝ) / 2 / 2 ^ k = 3 / 4 := by norm_num [Finset.sum_range_succ]

end TuriMath.FubiniDifferentiation.B
