import Theorems.FubiniDifferentiation.A
import Theorems.FubiniDifferentiation.Equiv

/-!
# Fubini's theorem on differentiation: proof (Euler)

Core lemma on a compact interval `[a, b]`: write `r n = S - ∑_{k<n} g k` (monotone). At a.e. interior
`x` all `g k` and `S` are differentiable, so `d k = (g k)'(x) ≥ 0` have partial sums bounded by `S'(x)`
and sum to some `D ≤ S'(x)`. The defect `L = S' - D` satisfies `0 ≤ L ≤ (r n)'` a.e. for all `n`, so
`∫ L ≤ ∫ (r n)' ≤ r n b - r n a → 0` (Mathlib's `MonotoneOn.intervalIntegral_deriv_mem_uIcc`),
hence `L = 0` a.e. The theorem on a general interval follows by a countable cover.
-/

namespace TuriMath.FubiniDifferentiation

open Filter Topology MeasureTheory Finset Set

theorem core (a b : ℝ) (hab : a < b) (g : ℕ → ℝ → ℝ) (S : ℝ → ℝ)
    (hmono : ∀ k, MonotoneOn (g k) (Icc a b))
    (hsum : ∀ y ∈ Icc a b, HasSum (fun k => g k y) (S y)) :
    ∀ᵐ x : ℝ, x ∈ Ioo a b → ∃ (d : ℕ → ℝ) (D : ℝ),
      (∀ k, HasDerivAt (g k) (d k) x) ∧ HasDerivAt S D x ∧ HasSum d D := by
  -- tails
  set r : ℕ → ℝ → ℝ := fun n y => S y - ∑ k ∈ range n, g k y with hr
  have hSmono : MonotoneOn S (Icc a b) := fun x hx y hy hxy =>
    hasSum_le (fun k => hmono k hx hy hxy) (hsum x hx) (hsum y hy)
  have hrmono : ∀ n, MonotoneOn (r n) (Icc a b) := fun n x hx y hy hxy => by
    have h1 := (hasSum_nat_add_iff' n).2 (hsum x hx)
    have h2 := (hasSum_nat_add_iff' n).2 (hsum y hy)
    exact hasSum_le (fun k => hmono (k + n) hx hy hxy) h1 h2
  have hIcc : ∀ x ∈ Ioo a b, Icc a b ∈ 𝓝 x := fun x hx => Icc_mem_nhds hx.1 hx.2
  have hint : interior (Icc a b) = Ioo a b := interior_Icc
  -- a.e. differentiability
  have hdiff : ∀ᵐ x : ℝ, x ∈ Ioo a b → DifferentiableAt ℝ S x ∧ ∀ k, DifferentiableAt ℝ (g k) x := by
    have h1 := hSmono.ae_differentiableWithinAt_of_mem
    have h2 : ∀ᵐ x : ℝ, ∀ k, x ∈ Icc a b → DifferentiableWithinAt ℝ (g k) (Icc a b) x :=
      ae_all_iff.2 fun k => (hmono k).ae_differentiableWithinAt_of_mem
    filter_upwards [h1, h2] with x hx1 hx2 hx
    exact ⟨(hx1 (Ioo_subset_Icc_self hx)).differentiableAt (hIcc x hx),
      fun k => (hx2 k (Ioo_subset_Icc_self hx)).differentiableAt (hIcc x hx)⟩
  -- the derivative of `r n`
  have hrd : ∀ x ∈ Ioo a b, (∀ k, DifferentiableAt ℝ (g k) x) → DifferentiableAt ℝ S x →
      ∀ n, HasDerivAt (r n) (deriv S x - ∑ k ∈ range n, deriv (g k) x) x := by
    intro x hx hg hS n
    exact hS.hasDerivAt.sub (HasDerivAt.fun_sum fun k _ => (hg k).hasDerivAt)
  have hdnn : ∀ x ∈ Ioo a b, (∀ k, DifferentiableAt ℝ (g k) x) → ∀ k, 0 ≤ deriv (g k) x :=
    fun x hx hg k => deriv_nonneg_of_interior (hint ▸ hx) (hg k).hasDerivAt (hmono k)
  have hrnn : ∀ x ∈ Ioo a b, (∀ k, DifferentiableAt ℝ (g k) x) → DifferentiableAt ℝ S x →
      ∀ n, ∑ k ∈ range n, deriv (g k) x ≤ deriv S x := by
    intro x hx hg hS n
    have := deriv_nonneg_of_interior (hint ▸ hx) (hrd x hx hg hS n) (hrmono n)
    linarith
  -- the defect
  set L : ℝ → ℝ := fun x => deriv S x - ∑' k, deriv (g k) x with hL
  have hsumd : ∀ x ∈ Ioo a b, (∀ k, DifferentiableAt ℝ (g k) x) → DifferentiableAt ℝ S x →
      HasSum (fun k => deriv (g k) x) (∑' k, deriv (g k) x) := by
    intro x hx hg hS
    exact (summable_of_sum_range_le (fun k => hdnn x hx hg k) (hrnn x hx hg hS)).hasSum
  have hL0 : ∀ᵐ x : ℝ, x ∈ Ioo a b → 0 ≤ L x := by
    filter_upwards [hdiff] with x hx hxI
    obtain ⟨hS, hg⟩ := hx hxI
    have := (hsumd x hxI hg hS)
    simp only [hL]
    linarith [Real.tsum_le_of_sum_range_le (fun k => hdnn x hxI hg k) (hrnn x hxI hg hS)]
  have hLn : ∀ᵐ x : ℝ, x ∈ Ioo a b → ∀ n, L x ≤ deriv (r n) x := by
    filter_upwards [hdiff] with x hx hxI n
    obtain ⟨hS, hg⟩ := hx hxI
    rw [(hrd x hxI hg hS n).deriv]
    have := sum_le_hasSum (range n) (fun k _ => hdnn x hxI hg k) (hsumd x hxI hg hS)
    simp only [hL]
    linarith
  have hLlim : ∀ᵐ x : ℝ, x ∈ Ioo a b → Tendsto (fun n => deriv (r n) x) atTop (𝓝 (L x)) := by
    filter_upwards [hdiff] with x hx hxI
    obtain ⟨hS, hg⟩ := hx hxI
    have h := (hsumd x hxI hg hS).tendsto_sum_nat
    have h' := (tendsto_const_nhds (x := deriv S x)).sub h
    refine h'.congr fun n => ?_
    rw [(hrd x hxI hg hS n).deriv]
  -- integrate
  set μ : Measure ℝ := volume.restrict (Ioo a b) with hμ
  have hLim : ∀ᵐ x ∂μ, Tendsto (fun n => deriv (r n) x) atTop (𝓝 (L x)) :=
    (ae_restrict_iff' measurableSet_Ioo).2 hLlim
  have hL0μ : 0 ≤ᵐ[μ] L := (ae_restrict_iff' measurableSet_Ioo).2 hL0
  have hLnμ : ∀ᵐ x ∂μ, ∀ n, L x ≤ deriv (r n) x := (ae_restrict_iff' measurableSet_Ioo).2 hLn
  have hrIcc : ∀ n, MonotoneOn (r n) (uIcc a b) := fun n => by
    rw [uIcc_of_le hab.le]; exact hrmono n
  have hrInt : ∀ n, Integrable (deriv (r n)) μ := fun n =>
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).1 (hrIcc n).intervalIntegrable_deriv
  have hLmeas : AEMeasurable L μ :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (measurable_deriv (r n)).aemeasurable) hLim
  have hLint : Integrable L μ := by
    refine (hrInt 0).mono' hLmeas.aestronglyMeasurable ?_
    filter_upwards [hL0μ, hLnμ] with x h1 h2
    rw [Real.norm_of_nonneg h1]; exact h2 0
  have hIle : ∀ n, ∫ x, L x ∂μ ≤ r n b - r n a := fun n => by
    have h1 : ∫ x, L x ∂μ ≤ ∫ x, deriv (r n) x ∂μ :=
      integral_mono_ae hLint (hrInt n) (by filter_upwards [hLnμ] with x h using h n)
    have h2 := (hrIcc n).intervalIntegral_deriv_mem_uIcc
    rw [Set.uIcc_of_le (by have := hrmono n (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab.le; linarith),
      Set.mem_Icc] at h2
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo] at h2
    exact h1.trans h2.2
  have hlim0 : Tendsto (fun n => r n b - r n a) atTop (𝓝 0) := by
    have hb := (hsum b (right_mem_Icc.2 hab.le)).tendsto_sum_nat
    have ha := (hsum a (left_mem_Icc.2 hab.le)).tendsto_sum_nat
    have := ((tendsto_const_nhds (x := S b)).sub hb).sub ((tendsto_const_nhds (x := S a)).sub ha)
    simpa using this
  have hI0 : ∫ x, L x ∂μ ≤ 0 := ge_of_tendsto' hlim0 hIle
  have hI0' : ∫ x, L x ∂μ = 0 := le_antisymm hI0 (integral_nonneg_of_ae hL0μ)
  have hLz : L =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hL0μ hLint).1 hI0'
  have hLz' : ∀ᵐ x : ℝ, x ∈ Ioo a b → L x = 0 := (ae_restrict_iff' measurableSet_Ioo).1 hLz
  filter_upwards [hdiff, hLz'] with x hx hz hxI
  obtain ⟨hS, hg⟩ := hx hxI
  refine ⟨fun k => deriv (g k) x, deriv S x, fun k => (hg k).hasDerivAt, hS.hasDerivAt, ?_⟩
  have h := hsumd x hxI hg hS
  have : ∑' k, deriv (g k) x = deriv S x := by have := hz hxI; simp only [hL] at this; linarith
  rwa [this] at h

theorem main : A.Statement := by
  intro I f hoc hmono hsum
  have hfr : ∀ᵐ x : ℝ, x ∉ frontier I :=
    measure_eq_zero_iff_ae_notMem.1 (hoc.convex.addHaar_frontier volume)
  have key : ∀ p : ℚ × ℚ, ∀ᵐ x : ℝ, x ∈ Ioo (p.1 : ℝ) p.2 → Icc (p.1 : ℝ) p.2 ⊆ I →
      ∃ (d : ℕ → ℝ) (D : ℝ), (∀ k, HasDerivAt (f k) (d k) x) ∧
        HasDerivAt (fun y => ∑' k, f k y) D x ∧ HasSum d D := by
    intro p
    by_cases hab : (p.1 : ℝ) < p.2
    swap
    · exact Eventually.of_forall fun x hx => absurd (hx.1.trans hx.2) hab
    by_cases hsub : Icc (p.1 : ℝ) p.2 ⊆ I
    swap
    · exact Eventually.of_forall fun x _ h => absurd h hsub
    have := core p.1 p.2 hab f (fun y => ∑' k, f k y) (fun k => (hmono k).mono hsub)
      (fun y hy => (hsum y (hsub hy)).hasSum)
    filter_upwards [this] with x hx hxI _
    exact hx hxI
  filter_upwards [hfr, ae_all_iff.2 key] with x hxf hall hxI
  have hint := mem_interior_of_ae hxf hxI
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - ε < x by linarith)
  obtain ⟨q', hq1', hq2'⟩ := exists_rat_btwn (show x < x + ε by linarith)
  refine hall (q, q') ⟨hq2, hq1'⟩ fun y hy => hball ?_
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hy.1, hy.2]

end TuriMath.FubiniDifferentiation
