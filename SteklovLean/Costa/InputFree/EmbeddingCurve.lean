module

public import SteklovLean.Costa.InputFree.EmbeddingLevel
public import SteklovLean.Costa.InputFree.LevelCircle

@[expose] public section

/-!
# Injectivity of the Costa surface on the closed fundamental triangle
-/

noncomputable section
namespace SteklovLean.Costa
open Complex Set Metric Filter Topology
open scoped ComplexConjugate

theorem wpPrime_ne_zero_triangle {z : ℂ} (hz : z ∈ costaTriangle) : wpPrime z ≠ 0 := fun h =>
  costaSquare_ne_zero hz (by rw [costaSquare, h]; simp)

theorem costaSquare_im_mul (z : ℂ) : (costaSquare z).im = 2 * (wpPrime z).re * (wpPrime z).im := by
  rw [costaSquare, sq, mul_im]; ring

/-- `℘'` has positive imaginary part on the triangle. -/
theorem wpPrime_im_pos {z : ℂ} (hz : z ∈ costaTriangle) : 0 < (wpPrime z).im := by
  have hne : ∀ w ∈ costaTriangle, (wpPrime w).im ≠ 0 := fun w hw h => by
    have h1 : (costaSquare w).im = 0 := by rw [costaSquare_im_mul, h, mul_zero]
    have h2 := costaSquare_re_neg hw h1.ge
    rw [costaSquare, sq, mul_re, h] at h2
    nlinarith [sq_nonneg (wpPrime w).re]
  have hcont : ContinuousOn (fun w => (wpPrime w).im) costaTriangle := fun w hw =>
    (continuous_im.continuousAt.comp
      (hasDerivAt_wpPrime_regular (costaTriangle_regular hw)).continuousAt).continuousWithinAt
  -- a point near the side
  have hp : (1/4 : ℝ) ∈ Ioo (0:ℝ) (1/2) := by constructor <;> norm_num
  have hside : 0 < (wpPrime ⟨1/2, (1/4 : ℝ)⟩).im := by
    rw [wpPrime_right, im_ofReal_mul, I_im]
    nlinarith [mul_pos e₁_re_pos (neg_pos.mpr (chmEdgeD_neg hp))]
  have hr : (⟨1/2, (1/4:ℝ)⟩ : ℂ) ∉ squareLattice := not_lattice_of_re (by norm_num) (by norm_num)
  have hc : ContinuousAt (fun w => (wpPrime w).im) (⟨1/2, (1/4:ℝ)⟩ : ℂ) :=
    continuous_im.continuousAt.comp (hasDerivAt_wpPrime_regular hr).continuousAt
  have hl : Tendsto (fun ε : ℝ => (⟨1/2, (1/4:ℝ)⟩ : ℂ) - ε) (𝓝[>] 0) (𝓝 ⟨1/2, (1/4:ℝ)⟩) := by
    have hc : Continuous (fun ε : ℝ => (⟨1/2, (1/4:ℝ)⟩ : ℂ) - ε) := by fun_prop
    have := hc.tendsto 0
    simp only [ofReal_zero, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, h1, h2⟩ := ((hl.eventually (hc.eventually (lt_mem_nhds hside))).and
    (Ioo_mem_nhdsGT (show (0:ℝ) < 1/8 by norm_num))).exists
  have hw : (⟨1/2, (1/4:ℝ)⟩ : ℂ) - ε ∈ costaTriangle := by
    refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith [h2.1, h2.2]
  by_contra h
  obtain ⟨y, hy, h0⟩ := convex_costaTriangle.isPreconnected.intermediate_value hz hw hcont
    ⟨not_lt.mp h, h1.le⟩
  exact hne y hy h0

/-- The scale of the height. -/
def costaC : ℝ := (costaA / (8 * e₁)).re

theorem costaC_eq : costaA / (8 * e₁) = (costaC : ℂ) := by
  apply Complex.ext
  · simp [costaC]
  · rw [costaVerticalLogScale_im]; simp

theorem costaC_pos : 0 < costaC := by
  have h : costaC = costaA.re / (8 * e₁.re) := by
    have ha : costaA = (costaA.re : ℂ) := by apply Complex.ext <;> simp [costaA_im]
    rw [costaC, ha, e₁_eq_ofReal]; norm_cast
  rw [h]
  exact div_pos costaA_re_pos (mul_pos (by norm_num) e₁_re_pos)

/-- The point `r e^{-iθ}`. -/
def levelPoint (r θ : ℝ) : ℂ := r * exp (-θ * I)

theorem levelPoint_re_im (r θ : ℝ) :
    (levelPoint r θ).re = r * Real.cos θ ∧ (levelPoint r θ).im = -(r * Real.sin θ) := by
  have h : exp (-θ * I) = Real.cos θ + ((-Real.sin θ : ℝ) : ℂ) * I := by
    rw [exp_mul_I, Complex.cos_neg, Complex.sin_neg, ofReal_neg, ofReal_cos, ofReal_sin]
  rw [levelPoint, h, re_ofReal_mul, im_ofReal_mul]
  constructor
  · rw [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
  · rw [add_im, ofReal_im, im_ofReal_mul, I_im]; ring

theorem norm_levelPoint {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖levelPoint r θ‖ = r := by
  rw [levelPoint, norm_mul, norm_real, Real.norm_of_nonneg hr, show (-θ * I : ℂ) = ((-θ : ℝ) : ℂ) * I by
    push_cast; ring, norm_exp_ofReal_mul_I, mul_one]

section Curve
variable {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
include hr0 hr1

theorem levelPoint_mem {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) : levelPoint r θ ∈ costaHalfDisc :=
  ⟨(norm_levelPoint hr0.le θ).trans_le hr1.le, by
    rw [(levelPoint_re_im r θ).2]
    have := mul_nonneg hr0.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
    linarith⟩

theorem curve_ne {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) :
    costaQInv (levelPoint r θ) ≠ 0 ∧ costaQInv (levelPoint r θ) ≠ 1/2 := by
  have hm := levelPoint_mem hr0 hr1 hθ
  have hn := norm_levelPoint hr0.le θ
  have hq := costaQ_inv hm
  constructor
  · intro h
    rw [h, costaQ_zero] at hq
    rw [← hq, norm_one] at hn; linarith
  · intro h
    have h2 : costaQ (1/2) = 0 := by
      rw [costaQ_eq (by norm_num), costaVerticalQuotient, show wp (1/2) = e₁ from rfl, sub_self, zero_div]
    rw [h, h2] at hq
    rw [← hq, norm_zero] at hn; linarith

theorem curve_regular {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) :
    costaQInv (levelPoint r θ) ∈ costaRegularParameters :=
  closed_regular (costaQInv_mem (levelPoint_mem hr0 hr1 hθ)) (curve_ne hr0 hr1 hθ).1 (curve_ne hr0 hr1 hθ).2

theorem curve_triangle {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : costaQInv (levelPoint r θ) ∈ costaTriangle := by
  have hθ' := Ioo_subset_Icc_self hθ
  have hm := levelPoint_mem hr0 hr1 hθ'
  have hz := costaQInv_mem hm
  have hz0 := (curve_ne hr0 hr1 hθ').1
  have hq := costaQ_inv hm
  have hwp := wp_of_costaQ hz hz0
  have him : (levelPoint r θ).im < 0 := by
    rw [(levelPoint_re_im r θ).2]
    exact neg_lt_zero.mpr (mul_pos hr0 (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2))
  have h := quadrant_of_disc ((norm_levelPoint hr0.le θ).trans_lt hr1) him
  rw [hq] at hwp
  rw [← hwp] at h
  rcases closed_cases hz with k | k | k | k
  · exact k
  · exact absurd (wp_im_bottom k) h.2.ne
  · exact absurd (wp_im_right k) h.2.ne
  · exact absurd (wp_re_diagonal k) h.1.ne'

theorem hasDerivAt_curve {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun θ : ℝ => costaQInv (levelPoint r θ))
      ((-I * (costaC : ℂ)) / saddleDifferential (costaQInv (levelPoint r θ)) 2) θ := by
  have hθ' := Ioo_subset_Icc_self hθ
  have hm := levelPoint_mem hr0 hr1 hθ'
  have hreg := curve_regular hr0 hr1 hθ'
  have hz0 := (curve_ne hr0 hr1 hθ').1
  have hT := curve_triangle hr0 hr1 hθ
  have him : (levelPoint r θ).im < 0 := by
    rw [(levelPoint_re_im r θ).2]
    exact neg_lt_zero.mpr (mul_pos hr0 (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2))
  have hnbhd : costaHalfDisc ∈ 𝓝 (levelPoint r θ) := by
    have : ({q : ℂ | ‖q‖ < 1} ∩ {q : ℂ | q.im < 0}) ∈ 𝓝 (levelPoint r θ) :=
      ((isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt continuous_im continuous_const)).mem_nhds
        ⟨(norm_levelPoint hr0.le θ).trans_lt hr1, him⟩
    exact mem_of_superset this fun q hq => ⟨le_of_lt hq.1, le_of_lt hq.2⟩
  have hq' := hasDerivAt_costaVerticalQuotient hreg
  have hd : HasDerivAt costaQ (deriv costaVerticalQuotient (costaQInv (levelPoint r θ)))
      (costaQInv (levelPoint r θ)) := by
    refine hq'.differentiableAt.hasDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hz0] with w hw using costaQ_eq hw
  have hne : deriv costaVerticalQuotient (costaQInv (levelPoint r θ)) ≠ 0 := by
    rw [hq'.deriv]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero e₁_ne_zero) (wpPrime_ne_zero_triangle hT))
      (pow_ne_zero 2 (wp_add_e₁_ne_zero_of_regular hreg))
  have hinv := HasDerivAt.of_local_left_inverse (continuousOn_costaQInv.continuousAt hnbhd) hd hne
    (mem_of_superset hnbhd fun q hq => costaQ_inv hq)
  have hl : HasDerivAt (fun θ : ℝ => levelPoint r θ) (levelPoint r θ * (-I)) θ := by
    have h1 : HasDerivAt (fun θ : ℝ => (-θ * I : ℂ)) (-1 * I) θ :=
      ((hasDerivAt_id θ).ofReal_comp.neg).mul_const I
    refine (h1.cexp.const_mul (r : ℂ)).congr_deriv ?_
    rw [levelPoint]; ring
  refine (hinv.comp θ hl).congr_deriv ?_
  have hid := costaVertical_logarithmic_identity hreg
  have hqe : costaVerticalQuotient (costaQInv (levelPoint r θ)) = levelPoint r θ := by
    rw [← costaQ_eq hz0, costaQ_inv hm]
  have hqne : levelPoint r θ ≠ 0 := by
    rw [← norm_pos_iff, norm_levelPoint hr0.le]; exact hr0
  rw [hqe, costaC_eq] at hid
  have hc : (costaC : ℂ) ≠ 0 := ofReal_ne_zero.mpr costaC_pos.ne'
  rw [← hid]
  field_simp

/-- The derivatives of the first two coordinates along the circle. -/
theorem curve_coordinates {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    ∃ k : ℝ, 0 < k ∧
      HasDerivAt (fun θ : ℝ => costaX (costaQInv (levelPoint r θ)) 0)
        (k * (wpPrime (costaQInv (levelPoint r θ))).im) θ ∧
      HasDerivAt (fun θ : ℝ => costaX (costaQInv (levelPoint r θ)) 1)
        (k * (wpPrime (costaQInv (levelPoint r θ))).re) θ := by
  have hreg := curve_regular hr0 hr1 (Ioo_subset_Icc_self hθ)
  have hT := curve_triangle hr0 hr1 hθ
  have hd := hasDerivAt_curve hr0 hr1 hθ
  have h0 := hasDerivAt_costaX_zero hreg hd rfl
  have h1 := hasDerivAt_costaX_one hreg hd rfl
  set z := costaQInv (levelPoint r θ)
  have hw := wpPrime_ne_zero_triangle hT
  have hp : wp z ≠ 0 := fun h => (wp_quadrant hT).1.ne' (by rw [h]; rfl)
  have ha := costaA_re_pos
  have hA : costaA = (costaA.re : ℂ) := by apply Complex.ext <;> simp [costaA_im]
  have hAne : (costaA.re : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hn := normSq_pos.mpr hw
  have hinv : (wpPrime z)⁻¹ = ((1 / normSq (wpPrime z) : ℝ) : ℂ) * conj (wpPrime z) := by
    rw [Complex.inv_def]; push_cast; ring
  refine ⟨costaC / 2 * (1 / costaA.re + costaA.re / normSq (wpPrime z)), by
    have := costaC_pos; positivity, h0.congr_deriv ?_, h1.congr_deriv ?_⟩
  · have e : saddleDifferential z 0 * (-I * (costaC : ℂ) / saddleDifferential z 2) =
        ((costaC / 2 : ℝ) : ℂ) * (-I * (((1 / costaA.re : ℝ) : ℂ) * wpPrime z - (costaA.re : ℂ) * (wpPrime z)⁻¹)) := by
      rw [saddleDifferential_eq_raw hreg.1 hw]
      change (wp z - costaA^2 * wp z / wpPrime z^2) / 2 * (-I * (costaC : ℂ) / (costaA * wp z / wpPrime z)) = _
      rw [hA]; simp only [ofReal_re]; push_cast; field_simp
    rw [e, hinv]
    simp [mul_re, mul_im]
    ring
  · have e : saddleDifferential z 1 * (-I * (costaC : ℂ) / saddleDifferential z 2) =
        ((costaC / 2 : ℝ) : ℂ) * (((1 / costaA.re : ℝ) : ℂ) * wpPrime z + (costaA.re : ℂ) * (wpPrime z)⁻¹) := by
      rw [saddleDifferential_eq_raw hreg.1 hw]
      change I * (wp z + costaA^2 * wp z / wpPrime z^2) / 2 * (-I * (costaC : ℂ) / (costaA * wp z / wpPrime z)) = _
      rw [hA]; simp only [ofReal_re]; push_cast; field_simp
      rw [I_sq]; ring
    rw [e, hinv]
    simp [mul_re, mul_im]
    ring

theorem continuousOn_curve_coordinate (j : Fin 3) :
    ContinuousOn (fun θ : ℝ => costaX (costaQInv (levelPoint r θ)) j) (Icc 0 Real.pi) := fun θ hθ => by
  have hreg := curve_regular hr0 hr1 hθ
  have h1 : ContinuousAt (fun z => costaX z j) (costaQInv (levelPoint r θ)) :=
    (continuousAt_apply j _).comp (hasFDerivAt_costaGlobalParametrization hreg).continuousAt
  have hl : Continuous (fun θ : ℝ => levelPoint r θ) := by unfold levelPoint; fun_prop
  have h2 : ContinuousWithinAt (fun θ : ℝ => costaQInv (levelPoint r θ)) (Icc 0 Real.pi) θ :=
    (continuousOn_costaQInv _ (levelPoint_mem hr0 hr1 hθ)).comp
      hl.continuousWithinAt fun t ht => levelPoint_mem hr0 hr1 ht
  exact ContinuousAt.comp_continuousWithinAt (f := fun θ : ℝ => costaQInv (levelPoint r θ)) h1 h2

/-- **The first coordinate is strictly increasing along the circle.** -/
theorem curve_strictMono :
    StrictMonoOn (fun θ : ℝ => costaX (costaQInv (levelPoint r θ)) 0) (Icc 0 Real.pi) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuousOn_curve_coordinate hr0 hr1 0) fun θ hθ => ?_
  rw [interior_Icc] at hθ
  obtain ⟨k, hk, h, -⟩ := curve_coordinates hr0 hr1 hθ
  rw [h.deriv]
  exact mul_pos hk (wpPrime_im_pos (curve_triangle hr0 hr1 hθ))

/-- The end of the circle on the side `x = 1/2`. -/
theorem curve_pi : ∃ y ∈ Ioo (0:ℝ) (1/2), costaQInv (levelPoint r Real.pi) = ⟨1/2, y⟩ := by
  have hπ : Real.pi ∈ Icc 0 Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
  have hc : Continuous chmEdgeP := continuous_iff_continuousAt.mpr fun t => (chmEdge_deriv t).continuousAt
  have hv : (1-r)/(1+r) ∈ Ioo (chmEdgeP (1/2)) (chmEdgeP 0) := by
    rw [chmEdge_endpoints.1, chmEdge_endpoints.2]
    exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  obtain ⟨y, hy, he⟩ := intermediate_value_Ioo' (by norm_num : (0:ℝ) ≤ 1/2) hc.continuousOn hv
  refine ⟨y, hy, ?_⟩
  have hm := levelPoint_mem hr0 hr1 hπ
  have hz0 := (curve_ne hr0 hr1 hπ).1
  have hy0 : (⟨1/2, y⟩ : ℂ) ≠ 0 := fun h => hy.1.ne' (congrArg im h)
  refine wp_injOn_closed ⟨costaQInv_mem hm, hz0⟩ ⟨⟨hy.1.le, hy.2.le, le_rfl⟩, hy0⟩ ?_
  rw [wp_of_costaQ (costaQInv_mem hm) hz0, costaQ_inv hm, wp_right, he]
  have h1 : levelPoint r Real.pi = ((-r : ℝ) : ℂ) := by
    obtain ⟨a, b⟩ := levelPoint_re_im r Real.pi
    apply Complex.ext <;> simp [a, b]
  rw [h1, e₁_eq_ofReal]
  simp only [ofReal_re]
  have h2 : (1:ℝ) + r ≠ 0 := by linarith
  have h3 : (1:ℂ) + r ≠ 0 := by exact_mod_cast h2
  push_cast
  rw [sub_neg_eq_add]; field_simp; ring

theorem curve_zero : (costaQInv (levelPoint r 0)).im = 0 := by
  have h0 : (0:ℝ) ∈ Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have hm := levelPoint_mem hr0 hr1 h0
  have hz := costaQInv_mem hm
  have hz0 := (curve_ne hr0 hr1 h0).1
  have h1 : levelPoint r 0 = (r : ℂ) := by simp [levelPoint]
  have hwp := wp_of_costaQ hz hz0
  have he := e₁_re_pos
  rw [costaQ_inv hm, h1, e₁_eq_ofReal, show (e₁.re : ℂ) * (1 + r) / (1 - r) =
    ((e₁.re * ((1+r)/(1-r)) : ℝ) : ℂ) by push_cast; ring] at hwp
  have h2 : 1 < (1+r)/(1-r) := (one_lt_div (by linarith)).mpr (by linarith)
  have hre : e₁.re < (wp (costaQInv (levelPoint r 0))).re := by
    rw [h1, hwp, ofReal_re]; nlinarith
  rcases closed_cases hz with k | k | k | k
  · exact absurd (by rw [h1, hwp]; exact ofReal_im _) (wp_quadrant k).2.ne
  · exact k
  · by_contra hne
    have hy0 : 0 < (costaQInv (levelPoint r 0)).im := lt_of_le_of_ne hz.1 (Ne.symm hne)
    have hz' : costaQInv (levelPoint r 0) = ⟨1/2, (costaQInv (levelPoint r 0)).im⟩ :=
      Complex.ext k rfl
    have hP : chmEdgeP (costaQInv (levelPoint r 0)).im ≤ 1 := by
      rcases (closed_im_half hz).eq_or_lt with h | h
      · rw [h, chmEdge_endpoints.2]; norm_num
      · exact (chmEdgeP_mem ⟨hy0, h⟩).2.le
    rw [hz', wp_right, ofReal_re] at hre
    nlinarith
  · rw [wp_re_diagonal k] at hre; linarith

/-- **The second coordinate is negative along the circle, except at the bottom side.** -/
theorem curve_second_neg {θ : ℝ} (hθ : θ ∈ Ioc 0 Real.pi) :
    costaX (costaQInv (levelPoint r θ)) 1 < 0 := by
  obtain ⟨y, hy, he⟩ := curve_pi hr0 hr1
  have hend : costaX (costaQInv (levelPoint r Real.pi)) 1 < 0 := by rw [he]; exact costaX_right_neg hy
  rcases hθ.2.eq_or_lt with h | h
  · rw [h]; exact hend
  by_contra hcon
  have hcon := not_lt.mp hcon
  have hstart : costaX (costaQInv (levelPoint r 0)) 1 = 0 := costaX_bottom (curve_zero hr0 hr1)
  have hcont := continuousOn_curve_coordinate hr0 hr1 1
  let d (θ : ℝ) : ℝ := deriv (fun θ : ℝ => costaX (costaQInv (levelPoint r θ)) 1) θ
  have hd : ∀ t ∈ Ioo 0 Real.pi, HasDerivAt (fun θ : ℝ => costaX (costaQInv (levelPoint r θ)) 1) (d t) t :=
    fun t ht => by
      obtain ⟨k, -, -, h⟩ := curve_coordinates hr0 hr1 ht
      exact h.differentiableAt.hasDerivAt
  obtain ⟨t₁, h1, e1⟩ := exists_hasDerivAt_eq_slope (fun θ : ℝ => costaX (costaQInv (levelPoint r θ)) 1) d
    hθ.1 (hcont.mono (Icc_subset_Icc le_rfl hθ.2)) fun t ht => hd t ⟨ht.1, ht.2.trans h⟩
  obtain ⟨t₂, h2, e2⟩ := exists_hasDerivAt_eq_slope (fun θ : ℝ => costaX (costaQInv (levelPoint r θ)) 1) d
    h (hcont.mono (Icc_subset_Icc hθ.1.le le_rfl)) fun t ht => hd t ⟨hθ.1.trans ht.1, ht.2⟩
  have ht1 : t₁ ∈ Ioo 0 Real.pi := ⟨h1.1, h1.2.trans h⟩
  have ht2 : t₂ ∈ Ioo 0 Real.pi := ⟨hθ.1.trans h2.1, h2.2⟩
  have s1 : 0 ≤ d t₁ := by
    rw [e1, hstart]; exact div_nonneg (by linarith) (by linarith [hθ.1])
  have s2 : d t₂ < 0 := by
    rw [e2]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  -- the sign of the derivative and the function on the circle
  let L (θ : ℝ) : ℝ := ((r * exp (θ * I)) * (1 + r * exp (θ * I)) * (1 - r * exp (-θ * I))^3).im
  have hsign : ∀ t ∈ Ioo 0 Real.pi, ∃ m : ℝ, 0 < m ∧ d t = -(m * L t) := fun t ht => by
    obtain ⟨k, hk, -, h⟩ := curve_coordinates hr0 hr1 ht
    have hT := curve_triangle hr0 hr1 ht
    have hm := levelPoint_mem hr0 hr1 (Ioo_subset_Icc_self ht)
    have hz0 := (curve_ne hr0 hr1 (Ioo_subset_Icc_self ht)).1
    have hpos := wpPrime_im_pos hT
    have hqne : levelPoint r t ≠ 1 := fun h => by
      have := norm_levelPoint hr0.le t; rw [h, norm_one] at this; linarith
    have hS : costaSquare (costaQInv (levelPoint r t)) =
        16 * e₁^3 * (levelPoint r t * (1 + levelPoint r t) / (1 - levelPoint r t)^3) := by
      rw [costaSquare_eq (costaTriangle_regular hT), ← e₁_eq_ofReal]
      exact InputFree.cubic_in_q hqne (by
        rw [wp_of_costaQ (costaQInv_mem hm) hz0, costaQ_inv hm])
    have hconj : conj (levelPoint r t) = r * exp (t * I) := by
      rw [levelPoint, map_mul, conj_ofReal, ← exp_conj]; simp
    have hsub : (1 - levelPoint r t) ≠ 0 := sub_ne_zero.mpr hqne.symm
    have hN := normSq_pos.mpr hsub
    have hSc : conj (costaSquare (costaQInv (levelPoint r t))) =
        ((16 * e₁.re^3 / normSq (1 - levelPoint r t)^3 : ℝ) : ℂ) *
          ((r * exp (t * I)) * (1 + r * exp (t * I)) * (1 - r * exp (-t * I))^3) := by
      rw [hS, ← hconj]
      change _ = _ * (conj (levelPoint r t) * (1 + conj (levelPoint r t)) * (1 - levelPoint r t)^3)
      have hc' : (1 - conj (levelPoint r t)) ≠ 0 := by
        have : conj (1 - levelPoint r t) ≠ 0 := (map_ne_zero _).mpr hsub
        simpa using this
      push_cast
      rw [normSq_eq_conj_mul_self, e₁_eq_ofReal]
      simp only [map_mul, map_div₀, map_pow, map_add, map_sub, map_one, conj_ofReal, ofReal_re, map_ofNat]
      field_simp
    have him := congrArg im hSc
    rw [conj_im, im_ofReal_mul, costaSquare_im_mul] at him
    have he' := e₁_re_pos
    refine ⟨k * (16 * e₁.re^3 / normSq (1 - levelPoint r t)^3) /
      (2 * (wpPrime (costaQInv (levelPoint r t))).im), by positivity, ?_⟩
    have h5 : d t = k * (wpPrime (costaQInv (levelPoint r t))).re := h.deriv
    change _ = _ * L t at him
    rw [h5]
    have h6 : (wpPrime (costaQInv (levelPoint r t))).re =
        -(16 * e₁.re^3 / normSq (1 - levelPoint r t)^3 * L t) /
          (2 * (wpPrime (costaQInv (levelPoint r t))).im) := by
      rw [eq_div_iff (by positivity)]; linarith
    rw [h6]; ring
  obtain ⟨m₁, hm₁, k1⟩ := hsign t₁ ht1
  obtain ⟨m₂, hm₂, k2⟩ := hsign t₂ ht2
  have l1 : L t₁ ≤ 0 := by
    by_contra h; have := mul_pos hm₁ (not_le.mp h); linarith
  have l2 : L t₂ < 0 := InputFree.levelCircle_im_neg hr0 h1.1 (h1.2.trans h2.1) h2.2 l1
  have := mul_neg_of_pos_of_neg hm₂ l2
  linarith

end Curve
end SteklovLean.Costa
