import Theorems.FubiniDifferentiation.A
import Theorems.FubiniDifferentiation.B

/-!
# Fubini's theorem on differentiation: A ↔ B (Euler)

A assumes `Summable` (absolute convergence) pointwise, B assumes mere convergence of partial sums.
So B ⇒ A is direct, and A ⇒ B reduces the conditionally convergent case to the nonnegative one by
subtracting `f k q` (for rational `q ∈ I`) and applying A on `I ∩ (q, ∞)`.
-/

namespace TuriMath.FubiniDifferentiation

open Filter Topology MeasureTheory Finset Set

lemma mem_interior_of_ae {I : Set ℝ} {x : ℝ} (hx : x ∉ frontier I) (hxI : x ∈ I) :
    x ∈ interior I := by
  by_contra h
  exact hx ⟨subset_closure hxI, h⟩

lemma deriv_nonneg_of_interior {I : Set ℝ} {x : ℝ} {g : ℝ → ℝ} {g' : ℝ}
    (hx : x ∈ interior I) (hd : HasDerivAt g g' x) (hg : MonotoneOn g I) : 0 ≤ g' := by
  refine (hd.hasDerivWithinAt (s := I)).nonneg_of_monotoneOn ?_ hg
  rw [accPt_principal_iff_nhdsWithin]
  have h1 : I ∈ 𝓝 x := mem_interior_iff_mem_nhds.1 hx
  have : 𝓝[I \ {x}] x = 𝓝[≠] x := by
    have : I \ {x} = I ∩ {x}ᶜ := rfl
    rw [this, nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds h1)]
  rw [this]; infer_instance

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA I f s hI hmono hconv
    have hoc : I.OrdConnected := ⟨fun a ha b hb c hc => hI a ha b hb c hc.1 hc.2⟩
    have hfr : ∀ᵐ x : ℝ, x ∉ frontier I :=
      measure_eq_zero_iff_ae_notMem.1 (hoc.convex.addHaar_frontier volume)
    have hq : ∀ q : ℚ, ∀ᵐ x : ℝ, (q : ℝ) ∈ I → x ∈ I → (q : ℝ) < x →
        ∃ (D : ℝ) (d : ℕ → ℝ), HasDerivAt s D x ∧ (∀ k, HasDerivAt (f k) (d k) x) ∧
          Tendsto (fun n : ℕ => ∑ k ∈ range n, d k) atTop (𝓝 D) := by
      intro q
      by_cases hqI : (q : ℝ) ∈ I
      swap
      · exact Filter.Eventually.of_forall fun x h => absurd h hqI
      set J : Set ℝ := I ∩ Ioi (q : ℝ) with hJ
      have hJoc : J.OrdConnected := hoc.inter ordConnected_Ioi
      set g : ℕ → ℝ → ℝ := fun k y => f k y - f k q with hg
      have hgmono : ∀ k, MonotoneOn (g k) J := fun k a ha b hb hab => by
        simp only [hg]; linarith [hmono k _ ha.1 _ hb.1 hab]
      have hgnn : ∀ y ∈ J, ∀ k, 0 ≤ g k y := fun y hy k => by
        simp only [hg]; linarith [hmono k _ hqI _ hy.1 hy.2.le]
      have hgsum : ∀ y ∈ J, HasSum (fun k => g k y) (s y - s q) := by
        intro y hy
        rw [hasSum_iff_tendsto_nat_of_nonneg (hgnn y hy)]
        have := (hconv y hy.1).sub (hconv q hqI)
        refine this.congr fun n => ?_
        simp only [hg, Finset.sum_sub_distrib]
      have key := hA J g hJoc hgmono (fun y hy => (hgsum y hy).summable)
      filter_upwards [key, hfr] with x hx hxf hqI' hxI hqx
      obtain ⟨d, D, hd, hDs, hsum⟩ := hx ⟨hxI, hqx⟩
      refine ⟨D, d, ?_, fun k => ?_, hsum.tendsto_sum_nat⟩
      · have hint := mem_interior_of_ae hxf hxI
        have hJn : J ∈ 𝓝 x :=
          Filter.inter_mem (mem_interior_iff_mem_nhds.1 hint) (Ioi_mem_nhds hqx)
        have h2 := hDs.add_const (s q)
        refine h2.congr_of_eventuallyEq ?_
        filter_upwards [hJn] with y hy
        have := (hgsum y hy).tsum_eq
        linarith
      · have := (hd k).add_const (f k q)
        simpa [hg] using this
    filter_upwards [hfr, ae_all_iff.2 hq] with x hxf hall hxI
    have hint := mem_interior_of_ae hxf hxI
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - ε < x by linarith)
    have hqI : (q : ℝ) ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    exact hall q hqI hxI hq2
  · intro hB I f hI hmono hsum
    have hfr : ∀ᵐ x : ℝ, x ∉ frontier I :=
      measure_eq_zero_iff_ae_notMem.1 (hI.convex.addHaar_frontier volume)
    have := hB I f (fun y => ∑' k, f k y) (fun a ha b hb c h1 h2 => hI.out ha hb ⟨h1, h2⟩)
      (fun k x hx y hy hxy => hmono k hx hy hxy) (fun x hx => (hsum x hx).hasSum.tendsto_sum_nat)
    filter_upwards [this, hfr] with x hx hxf hxI
    obtain ⟨D, d, h1, h2, h3⟩ := hx hxI
    have hint := mem_interior_of_ae hxf hxI
    have hnn : ∀ k, 0 ≤ d k := fun k => deriv_nonneg_of_interior hint (h2 k) (hmono k)
    refine ⟨d, D, h2, h1, ?_⟩
    exact (hasSum_iff_tendsto_nat_of_nonneg hnn D).2 h3

end TuriMath.FubiniDifferentiation
