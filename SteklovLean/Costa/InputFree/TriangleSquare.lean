module

public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.OpenMapping
public import SteklovLean.Costa.HalfPeriodPositivity
public import SteklovLean.Costa.InputFree.LineInequality
public import SteklovLean.Costa.InputFree.TriangleMap
public import SteklovLean.Costa.PlanarPole

@[expose] public section

/-!
# The function `℘'²` on the fundamental triangle

It is injective, its values avoid the closed first quadrant, and every value with negative
imaginary part and every value in the open second quadrant is attained.
-/

noncomputable section
namespace SteklovLean.Costa
open Complex Set Metric Filter Topology
open scoped ComplexConjugate

/-- `℘'²`. -/
def costaSquare (z : ℂ) : ℂ := wpPrime z ^ 2

theorem costaSquare_eq {z : ℂ} (hz : z ∉ squareLattice) :
    costaSquare z = 4 * wp z ^ 3 - 4 * (e₁.re : ℂ) ^ 2 * wp z := by
  rw [costaSquare, wpPrime_sq_article z hz, ← e₁_eq_ofReal]

theorem costaSquare_re {z : ℂ} (hz : z ∉ squareLattice) : (costaSquare z).re =
    4 * (wp z).re * ((wp z).re ^ 2 - 3 * (wp z).im ^ 2 - e₁.re ^ 2) := by
  rw [costaSquare_eq hz]; simp [pow_succ]; ring

theorem costaSquare_im {z : ℂ} (hz : z ∉ squareLattice) : (costaSquare z).im =
    4 * (wp z).im * (3 * (wp z).re ^ 2 - (wp z).im ^ 2 - e₁.re ^ 2) := by
  rw [costaSquare_eq hz]; simp [pow_succ]; ring

theorem costaSquare_injOn : InjOn costaSquare costaTriangle := by
  intro z hz w hw h
  rw [costaSquare_eq (costaTriangle_regular hz), costaSquare_eq (costaTriangle_regular hw)] at h
  exact wp_injOn_costaTriangle hz hw
    (InputFree.cubic_injOn_quadrant e₁.re (wp_quadrant hz) (wp_quadrant hw) h)

/-- The values avoid the closed first quadrant. -/
theorem costaSquare_re_neg {z : ℂ} (hz : z ∈ costaTriangle) (h : 0 ≤ (costaSquare z).im) :
    (costaSquare z).re < 0 := by
  have hr := costaTriangle_regular hz
  obtain ⟨h1, h2⟩ := wp_quadrant hz
  rw [costaSquare_im hr] at h
  rw [costaSquare_re hr]
  have he := e₁_re_pos
  have h3 : 3 * (wp z).re ^ 2 - (wp z).im ^ 2 - e₁.re ^ 2 ≤ 0 := by
    by_contra h4
    exact absurd h (not_le.mpr (by nlinarith [mul_pos_of_neg_of_neg h2 (neg_lt_zero.mpr (not_le.mp h4))]))
  refine mul_neg_of_pos_of_neg (by linarith) ?_
  nlinarith [sq_pos_of_neg h2, sq_pos_of_pos he]

theorem costaSquare_ne_zero {z : ℂ} (hz : z ∈ costaTriangle) : costaSquare z ≠ 0 := by
  intro h
  have := costaSquare_re_neg hz (by rw [h]; simp)
  rw [h] at this
  simp at this

theorem analyticOnNhd_costaSquare : AnalyticOnNhd ℂ costaSquare squareLatticeᶜ := fun z hz =>
  (squarePeriods.analyticOnNhd_derivWeierstrassP z hz).pow 2

theorem isOpen_costaSquare_image : IsOpen (costaSquare '' costaTriangle) := by
  have ha : AnalyticOnNhd ℂ costaSquare costaTriangle :=
    analyticOnNhd_costaSquare.mono fun _ h => costaTriangle_regular h
  rcases ha.is_constant_or_isOpen convex_costaTriangle.isPreconnected with ⟨w, h⟩ | h
  · have h1 : (⟨1/4, 1/8⟩ : ℂ) ∈ costaTriangle := by constructor <;> norm_num
    have h2 : (⟨1/4, 1/16⟩ : ℂ) ∈ costaTriangle := by constructor <;> norm_num
    have := congrArg im (costaSquare_injOn h1 h2 ((h _ h1).trans (h _ h2).symm))
    norm_num at this
  · exact h _ subset_rfl isOpen_costaTriangle

/-- The closed triangle. -/
def costaTriangleClosed : Set ℂ := {z | 0 ≤ z.im ∧ z.im ≤ z.re ∧ z.re ≤ 1/2}

theorem isCompact_costaTriangleClosed : IsCompact costaTriangleClosed := by
  refine isCompact_of_isClosed_isBounded ((isClosed_le continuous_const continuous_im).inter
    ((isClosed_le continuous_im continuous_re).inter (isClosed_le continuous_re continuous_const)))
    (isBounded_iff_forall_norm_le.mpr ⟨1, fun z hz => ?_⟩)
  refine (norm_le_abs_re_add_abs_im z).trans ?_
  rw [abs_of_nonneg hz.1, abs_of_nonneg (hz.1.trans hz.2.1)]
  linarith [hz.2.1, hz.2.2]

theorem costaTriangleClosed_regular {z : ℂ} (hz : z ∈ costaTriangleClosed) (h0 : z ≠ 0) :
    z ∉ squareLattice := by
  rcases eq_or_lt_of_le (hz.1.trans hz.2.1) with h | h
  · exact absurd (Complex.ext h.symm (le_antisymm (hz.2.1.trans h.ge) hz.1)) h0
  · exact not_lattice_of_re h (by linarith [hz.2.2])

theorem wp_im_bottom {z : ℂ} (h : z.im = 0) : (wp z).im = 0 := by
  have := congrArg im (wp_conj z)
  rw [conj_eq_iff_im.mpr h, conj_im] at this
  linarith

theorem wp_im_right {z : ℂ} (h : z.re = 1/2) : (wp z).im = 0 := by
  have h1 : conj z = -z + (1 : ℂ) := by apply Complex.ext <;> simp [h]; norm_num
  have h2 : wp (-z + 1) = wp (-z) := wp_periodic ⟨1, squarePeriods.ω₁_mem_lattice⟩ (-z)
  have := congrArg im (wp_conj z)
  rw [h1, h2, wp_neg, conj_im] at this
  linarith

theorem wp_re_diagonal {z : ℂ} (h : z.im = z.re) : (wp z).re = 0 := by
  have h1 : I * conj z = z := by apply Complex.ext <;> simp [h]
  have := congrArg re (wp_I_mul (conj z))
  rw [h1, wp_conj, neg_re, conj_re] at this
  linarith

/-- On the boundary of the triangle `℘'²` lies in the closure of the first quadrant or is real. -/
theorem costaSquare_boundary {z : ℂ} (hz : z ∈ costaTriangleClosed) (h0 : z ≠ 0)
    (hn : z ∉ costaTriangle) :
    (costaSquare z).im = 0 ∨ ((costaSquare z).re = 0 ∧ 0 ≤ (costaSquare z).im) := by
  have hr := costaTriangleClosed_regular hz h0
  rcases eq_or_lt_of_le hz.1 with h1 | h1
  · left; rw [costaSquare_im hr, wp_im_bottom h1.symm]; ring
  rcases eq_or_lt_of_le hz.2.2 with h3 | h3
  · left; rw [costaSquare_im hr, wp_im_right h3]; ring
  rcases eq_or_lt_of_le hz.2.1 with h2 | h2
  · right
    have hp := wp_re_diagonal h2
    refine ⟨by rw [costaSquare_re hr, hp]; ring, ?_⟩
    rw [costaSquare_im hr, hp]
    have hc : (wp z).im ≤ 0 := by
      have hcl : z ∈ closure costaTriangle := by
        refine mem_closure_of_tendsto (f := fun t : ℝ => (⟨z.re, z.im - t⟩ : ℂ)) (b := 𝓝[>] 0) ?_ ?_
        · have : Continuous fun t : ℝ => (⟨z.re, z.im - t⟩ : ℂ) := by
            have : (fun t : ℝ => (⟨z.re, z.im - t⟩ : ℂ)) = fun t : ℝ => z - t * I := by
              funext t; apply Complex.ext <;> simp
            rw [this]; fun_prop
          have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
          simpa using h
        · filter_upwards [Ioo_mem_nhdsGT h1] with t ht
          exact ⟨by simpa using ht.2, by simp [h2, ht.1], h3⟩
      have hcw : ContinuousAt wp z := (squarePeriods.analyticOnNhd_weierstrassP _ hr).continuousAt
      have := mem_closure_iff_seq_limit.mp hcl
      obtain ⟨x, hx, hx'⟩ := this
      exact le_of_tendsto' ((continuous_im.tendsto _).comp (hcw.tendsto.comp hx'))
        fun n => (wp_quadrant (hx n)).2.le
    nlinarith [sq_nonneg (wp z).im, sq_nonneg e₁.re, mul_nonneg (neg_nonneg.mpr hc)
      (add_nonneg (sq_nonneg (wp z).im) (sq_nonneg e₁.re))]
  · exact absurd ⟨h1, h2, h3⟩ hn

/-- A limit of values in the triangle is attained in the closed triangle away from zero. -/
theorem costaSquare_closure {σ : ℂ} (h : σ ∈ closure (costaSquare '' costaTriangle)) :
    ∃ z ∈ costaTriangleClosed, z ≠ 0 ∧ costaSquare z = σ := by
  obtain ⟨x, hx, hσ⟩ := mem_closure_iff_seq_limit.mp h
  choose y hy hyx using hx
  obtain ⟨z, hz, φ, hφ, hl⟩ := isCompact_costaTriangleClosed.tendsto_subseq
    (fun n => (⟨(hy n).1.le, (hy n).2.1.le, (hy n).2.2.le⟩ : y n ∈ costaTriangleClosed))
  have hS : Tendsto (fun n => costaSquare (y (φ n))) atTop (𝓝 σ) := by
    simp only [hyx]; exact hσ.comp hφ.tendsto_atTop
  have h0 : z ≠ 0 := by
    rintro rfl
    have hs := (analyticAt_costaScaledWpPrime.continuousAt.tendsto.comp hl).pow 2
    have hp := (hl.pow 6).mul hS
    have he : (fun n => (y (φ n)) ^ 6 * costaSquare (y (φ n))) =
        fun n => (costaScaledWpPrime (y (φ n))) ^ 2 := by
      funext n
      have hn : y (φ n) ≠ 0 := fun k => (hy (φ n)).1.ne' (by rw [k]; rfl)
      rw [costaScaledWpPrime_eq hn, costaSquare]; ring
    simp only [Function.comp_def] at hs hp
    rw [he] at hp
    have := tendsto_nhds_unique hp hs
    rw [costaScaledWpPrime_zero] at this
    norm_num at this
  refine ⟨z, hz, h0, tendsto_nhds_unique ?_ hS⟩
  exact (analyticOnNhd_costaSquare z (costaTriangleClosed_regular hz h0)).continuousAt.tendsto.comp hl

theorem costaSquare_surj_of {T : Set ℂ} (hT : IsPreconnected T)
    (hne : (T ∩ costaSquare '' costaTriangle).Nonempty)
    (hb : ∀ σ ∈ T, σ.im ≠ 0 ∧ ¬(σ.re = 0 ∧ 0 ≤ σ.im)) : T ⊆ costaSquare '' costaTriangle := by
  refine hT.subset_of_closure_inter_subset isOpen_costaSquare_image hne ?_
  rintro σ ⟨hc, hσ⟩
  obtain ⟨z, hz, h0, rfl⟩ := costaSquare_closure hc
  by_cases hn : z ∈ costaTriangle
  · exact ⟨z, hn, rfl⟩
  · rcases costaSquare_boundary hz h0 hn with h | h
    · exact absurd h (hb _ hσ).1
    · exact absurd h (hb _ hσ).2

/-- The values take both signs of the imaginary part: near the vertex `0` the argument of
`℘'²` runs over `(-3π/2, 0)`. -/
theorem exists_costaSquare_points :
    (∃ z ∈ costaTriangle, (costaSquare z).im < 0) ∧ ∃ z ∈ costaTriangle, 0 < (costaSquare z).im := by
  have ht (c : ℂ) : Tendsto (fun t : ℝ => c ^ 6 * (t ^ 6 * costaSquare (t * c))) (𝓝[>] 0)
      (𝓝 (if c = 0 then 0 else 4)) := by
    by_cases hc : c = 0
    · simp [hc]
    rw [ite_eq_right hc]
    have h1 : Tendsto (fun t : ℝ => (t : ℂ) * c) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun t : ℝ => (t : ℂ) * c := by fun_prop
      simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have h2 := (analyticAt_costaScaledWpPrime.continuousAt.tendsto.comp h1).pow 2
    rw [costaScaledWpPrime_zero, show (-2 : ℂ) ^ 2 = 4 by norm_num] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hn : (t : ℂ) * c ≠ 0 := mul_ne_zero (by exact_mod_cast ht.ne') hc
    simp only [Function.comp_apply]
    rw [costaScaledWpPrime_eq hn, costaSquare]; ring
  have key (c : ℂ) (h1 : 0 < c.im) (h2 : c.im < c.re) (g : ℂ) (hg : g * c ^ 6 = 1) (s : ℝ)
      (hs : 0 < s * g.im) : ∃ z ∈ costaTriangle, 0 < s * (costaSquare z).im := by
    have hc : c ≠ 0 := fun h => h1.ne' (by rw [h]; rfl)
    have h := (ht c).const_mul g
    rw [ite_eq_right hc] at h
    have h3 : Tendsto (fun t : ℝ => s * (g * (c ^ 6 * (t ^ 6 * costaSquare (t * c)))).im)
        (𝓝[>] 0) (𝓝 (s * (g * 4).im)) := ((continuous_im.tendsto _).comp h).const_mul s
    have h4 : 0 < s * (g * 4).im := by
      have : (g * 4).im = g.im * 4 := by simp
      rw [this]; linarith
    have hre : 0 < c.re := h1.trans h2
    obtain ⟨t, h5, h6⟩ := ((h3.eventually (lt_mem_nhds h4)).and
      (Ioo_mem_nhdsGT (show (0:ℝ) < 1 / (2 * c.re) by positivity))).exists
    refine ⟨t * c, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [im_ofReal_mul]; exact mul_pos h6.1 h1
    · rw [im_ofReal_mul, re_ofReal_mul]; exact mul_lt_mul_of_pos_left h2 h6.1
    · rw [re_ofReal_mul]
      have := (lt_div_iff₀ (by positivity)).mp h6.2
      linarith
    · have he : g * (c ^ 6 * (t ^ 6 * costaSquare (t * c))) = ((t ^ 6 : ℝ) : ℂ) * costaSquare (t * c) := by
        push_cast; linear_combination ((t : ℂ) ^ 6 * costaSquare (t * c)) * hg
      rw [he, im_ofReal_mul] at h5
      have h7 : 0 < t ^ 6 := pow_pos h6.1 6
      by_contra hn
      nlinarith [mul_nonneg h7.le (neg_nonneg.mpr (not_lt.mp hn))]
  constructor
  · obtain ⟨z, hz, h⟩ := key ⟨3, 1⟩ (by norm_num) (by norm_num) (⟨3, -1⟩ ^ 6 / 10 ^ 6)
      (by rw [div_mul_eq_mul_div, ← mul_pow, div_eq_one_iff_eq (by norm_num)]
          congr 1; apply Complex.ext <;> norm_num) (-1) (by norm_num [pow_succ])
    exact ⟨z, hz, by linarith⟩
  · obtain ⟨z, hz, h⟩ := key ⟨3, 2⟩ (by norm_num) (by norm_num) (⟨3, -2⟩ ^ 6 / 13 ^ 6)
      (by rw [div_mul_eq_mul_div, ← mul_pow, div_eq_one_iff_eq (by norm_num)]
          congr 1; apply Complex.ext <;> norm_num) 1 (by norm_num [pow_succ])
    exact ⟨z, hz, by linarith⟩

theorem costaSquare_surj_lower {σ : ℂ} (h : σ.im < 0) : ∃ z ∈ costaTriangle, costaSquare z = σ := by
  obtain ⟨z, hz, hi⟩ := exists_costaSquare_points.1
  exact costaSquare_surj_of (T := {w | w.im < 0}) (convex_halfSpace_im_lt 0).isPreconnected
    ⟨_, hi, z, hz, rfl⟩ (fun w hw => ⟨hw.ne, fun k => absurd k.2 (not_le.mpr hw)⟩) h

theorem costaSquare_surj_second {σ : ℂ} (h : 0 < σ.im) (h' : σ.re < 0) :
    ∃ z ∈ costaTriangle, costaSquare z = σ := by
  obtain ⟨z, hz, hi⟩ := exists_costaSquare_points.2
  exact costaSquare_surj_of (T := {w | 0 < w.im} ∩ {w | w.re < 0})
    ((convex_halfSpace_im_gt 0).inter (convex_halfSpace_re_lt 0)).isPreconnected
    ⟨_, ⟨hi, costaSquare_re_neg hz hi.le⟩, z, hz, rfl⟩
    (fun w hw => ⟨hw.1.ne', fun k => hw.2.ne k.1⟩) ⟨h, h'⟩

/-- A point of the triangle where `℘'²` is a negative number. -/
theorem exists_costaSquare_real : ∃ z ∈ costaTriangle, (costaSquare z).im = 0 := by
  obtain ⟨⟨z, hz, h1⟩, w, hw, h2⟩ := exists_costaSquare_points
  exact convex_costaTriangle.isPreconnected.intermediate_value hz hw
    (continuous_im.comp_continuousOn (analyticOnNhd_costaSquare.continuousOn.mono
      fun _ h => costaTriangle_regular h)) ⟨h1.le, h2.le⟩

end SteklovLean.Costa
