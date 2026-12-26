module

public import Mathlib.Analysis.Real.Pi.Bounds
public import SteklovLean.Costa.CHMGenusOnePeriod
public import SteklovLean.Costa.InputFree.TriangleSquare
public import SteklovLean.Costa.PrimitiveSymmetries

@[expose] public section

/-!
# The Costa surface on the boundary of the fundamental triangle

The bound `√e₁ ≤ 5π/4`, the signs on the side `x = 1/2`, and the monotonicity on the diagonal.
-/

noncomputable section
namespace SteklovLean.Costa
open Complex Set Filter Topology MeasureTheory
open scoped ComplexConjugate

theorem sqrt_e₁_le : √e₁.re ≤ 5 * Real.pi / 4 := by
  have he := Real.sqrt_pos.mpr e₁_re_pos
  have hA : chmPeriodA 1 = Real.pi / √e₁.re := chmPeriodA_one
  have h : 4/5 ≤ chmPeriodA 1 := by
    have hpos : 0 < chmPeriodA 1 := by rw [hA]; positivity
    unfold chmPeriodA at hpos ⊢
    have hi : IntervalIntegrable (fun t : ℝ => (t / (1-t^2)) ^ (((1:ℕ) : ℝ) / ((1+1 : ℕ) : ℝ))) volume 0 1 := by
      by_contra hn
      rw [intervalIntegral.integral_undef hn] at hpos
      exact lt_irrefl _ hpos
    have h1 : ∫ t in (0:ℝ)..1, 8/5 * t = 4/5 := by
      rw [intervalIntegral.integral_const_mul, integral_id]; norm_num
    rw [← h1]
    refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
      (Continuous.intervalIntegrable (by fun_prop) _ _) hi fun t ht => ?_
    have h2 : 0 < 1 - t^2 := by nlinarith [ht.1, ht.2]
    have h3 : (((1:ℕ) : ℝ) / ((1+1 : ℕ) : ℝ)) = 1/2 := by norm_num
    rw [h3, ← Real.sqrt_eq_rpow]
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ h2]
    have h4 := ht.1
    have h5 := ht.2
    have h6 : 64/25 * t * (1 - t^2) ≤ 1 := by
      nlinarith [mul_nonneg h4.le (sq_nonneg (t - 3/5)), sq_nonneg (t - 3/5)]
    nlinarith
  rw [hA, le_div_iff₀ he] at h
  linarith

/-- The consequence used below. -/
theorem edge_cubic_lt {P : ℝ} (h0 : 0 < P) (h1 : P < 1) : e₁.re * P * (1 - P^2) < 2 * Real.pi := by
  have he := e₁_re_pos
  have h2 : e₁.re ≤ (5 * Real.pi / 4)^2 := by
    rw [← Real.sq_sqrt he.le]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) sqrt_e₁_le 2
  have hπ := Real.pi_lt_d2
  have hπ0 := Real.pi_pos
  have h3 : P * (1 - P^2) ≤ 77/200 := by nlinarith [mul_nonneg h0.le (sq_nonneg (P - 577/1000)), sq_nonneg (P - 577/1000)]
  have h4 : 0 < P * (1 - P^2) := mul_pos h0 (by nlinarith)
  calc e₁.re * P * (1 - P^2) = e₁.re * (P * (1 - P^2)) := by ring
    _ ≤ (5 * Real.pi / 4)^2 * (77/200) := mul_le_mul h2 h3 h4.le (by positivity)
    _ < 2 * Real.pi := by nlinarith

/-- The three coordinates of the surface on the cover. -/
def costaX (z : ℂ) (j : Fin 3) : ℝ := costaGlobalParametrization z j

theorem hasDerivAt_costaX_zero {z v : ℂ} (hz : z ∈ costaRegularParameters) {γ : ℝ → ℂ} {t : ℝ}
    (hγ : HasDerivAt γ v t) (ht : γ t = z) :
    HasDerivAt (fun s => costaX (γ s) 0) (saddleDifferential z 0 * v).re t := by
  subst ht
  have h := ((hasDerivAt_costaFirstPrimitive hz).comp_of_eq t hγ rfl).sub_const (costaFirstPrimitive omega)
  exact reCLM.hasFDerivAt.comp_hasDerivAt t h

theorem hasDerivAt_costaX_one {z v : ℂ} (hz : z ∈ costaRegularParameters) {γ : ℝ → ℂ} {t : ℝ}
    (hγ : HasDerivAt γ v t) (ht : γ t = z) :
    HasDerivAt (fun s => costaX (γ s) 1) (saddleDifferential z 1 * v).re t := by
  subst ht
  have h := ((hasDerivAt_costaSecondPrimitive hz).comp_of_eq t hγ rfl).sub_const (costaSecondPrimitive omega)
  exact reCLM.hasFDerivAt.comp_hasDerivAt t h

theorem costaX_conj (z : ℂ) : costaX (conj z) = ![costaX z 0, -costaX z 1, costaX z 2] :=
  costaGlobalParametrization_conj z
theorem costaX_neg (z : ℂ) : costaX (-z) = ![-costaX z 0, -costaX z 1, costaX z 2] :=
  costaGlobalParametrization_neg z
theorem costaX_I_mul (z : ℂ) : costaX (I * z) = ![-costaX z 1, costaX z 0, -costaX z 2] :=
  costaGlobalParametrization_I_mul z
theorem costaX_int {z : ℂ} (hz : z ∉ squareLattice) (m n : ℤ) : costaX (z + (m + n * I)) = costaX z :=
  costaGlobalParametrization_add_period hz
    ⟨_, PeriodPair.mem_lattice.mpr ⟨m, n, by simp [squarePeriods]⟩⟩
theorem costaX_iota (z : ℂ) : costaX (I * conj z) = ![costaX z 1, costaX z 0, -costaX z 2] := by
  rw [costaX_I_mul, costaX_conj]; simp
theorem costaX_neg_conj (z : ℂ) : costaX (-conj z) = ![-costaX z 0, costaX z 1, costaX z 2] := by
  rw [costaX_neg, costaX_conj]; simp

/-- Regular points of the closed triangle. -/
theorem closed_regular {z : ℂ} (hz : z ∈ costaTriangleClosed) (h0 : z ≠ 0) (h1 : z ≠ 1/2) :
    z ∈ costaRegularParameters := by
  have hr := costaTriangleClosed_regular hz h0
  obtain ⟨a, b, c⟩ := hz
  have hpos : 0 < z.re := by
    rcases (a.trans b).eq_or_lt with h | h
    · exact absurd (Complex.ext h.symm (le_antisymm (b.trans h.ge) a)) h0
    · exact h
  refine ⟨hr, fun k => ?_, ?_⟩
  · obtain ⟨m, n, hm, hn⟩ := squareLattice_int k
    simp only [sub_re, sub_im] at hm hn
    norm_num at hm hn
    have a1 : (m:ℝ) < 1 := by linarith
    have a2 : (-1:ℝ) < m := by linarith
    have a3 : (n:ℝ) < 1 := by linarith
    have a4 : (-1:ℝ) < n := by linarith
    have b1 : m < 1 := by exact_mod_cast a1
    have b2 : -1 < m := by exact_mod_cast a2
    have b3 : n < 1 := by exact_mod_cast a3
    have b4 : -1 < n := by exact_mod_cast a4
    obtain rfl : m = 0 := by omega
    obtain rfl : n = 0 := by omega
    apply h1
    push_cast at hm hn
    apply Complex.ext
    · norm_num; linarith
    · norm_num; linarith
  · exact not_lattice_of_re (by simpa using hpos) (by simp; linarith)

theorem omega_eq : omega = ⟨1/2, 1/2⟩ := by
  apply Complex.ext <;> simp [omega]

theorem costaX_omega : costaX omega = 0 := costaGlobalParametrization_omega

/-- On the bottom side the second coordinate is zero. -/
theorem costaX_bottom {z : ℂ} (h : z.im = 0) : costaX z 1 = 0 := by
  have h1 := congrFun (costaX_conj z) 1
  rw [conj_eq_iff_im.mpr h] at h1
  simp at h1; linarith

/-- On the side `x = 1/2` the first coordinate is zero. -/
theorem costaX_right {z : ℂ} (h : z.re = 1/2) : costaX z 0 = 0 := by
  have hr : -conj z ∉ squareLattice := fun k =>
    not_lattice_of_re (z := conj z) (by simp [h]) (by simp [h]; norm_num)
      (by simpa using squareLattice.neg_mem k)
  have h1 := congrFun (costaX_int hr 1 0) 0
  rw [costaX_neg_conj, show -conj z + (((1:ℤ):ℂ) + ((0:ℤ):ℂ) * I) = z by
    apply Complex.ext
    · simp [h]; norm_num
    · simp] at h1
  simp at h1; linarith

/-- On the diagonal the first two coordinates agree and the third is zero. -/
theorem costaX_diagonal {z : ℂ} (h : z.im = z.re) : costaX z 1 = costaX z 0 ∧ costaX z 2 = 0 := by
  have he : I * conj z = z := by apply Complex.ext <;> simp [h]
  have h1 := costaX_iota z
  rw [he] at h1
  have h2 := congrFun h1 0
  have h3 := congrFun h1 2
  simp at h2 h3
  exact ⟨h2.symm, by linarith⟩

theorem right_eq (y : ℝ) : (⟨1/2, y⟩ : ℂ) = I * conj (chmEdge y) := by
  apply Complex.ext <;> simp [chmEdge, map_ofNat]
  norm_num

theorem wp_right (y : ℝ) : wp ⟨1/2, y⟩ = ((e₁.re * chmEdgeP y : ℝ) : ℂ) := by
  rw [right_eq, wp_I_mul, wp_conj, conj_eq_iff_im.mpr (chmEdge_real y).1, chmEdgeP]
  have := e₁_re_pos.ne'
  apply Complex.ext
  · simp; field_simp
  · simp [(chmEdge_real y).1]

theorem wpPrime_right (y : ℝ) : wpPrime ⟨1/2, y⟩ = ((-(e₁.re * chmEdgeD y) : ℝ) : ℂ) * I := by
  rw [right_eq, wpPrime_I_mul, wpPrime_conj, conj_eq_iff_im.mpr (chmEdge_real y).2, chmEdgeD]
  have := e₁_re_pos.ne'
  apply Complex.ext
  · simp [(chmEdge_real y).2]
  · simp; field_simp

/-- On the side `x = 1/2` the second coordinate is negative. -/
theorem costaX_right_neg {y : ℝ} (hy : y ∈ Ioo (0:ℝ) (1/2)) : costaX ⟨1/2, y⟩ 1 < 0 := by
  have hreg : ∀ t ∈ Ioc (0:ℝ) (1/2), (⟨1/2, t⟩ : ℂ) ∈ costaRegularParameters := fun t ht =>
    closed_regular ⟨ht.1.le, ht.2, le_rfl⟩ (fun h => ht.1.ne' (congrArg im h))
      (fun h => ht.1.ne' (by have := congrArg im h; norm_num at this; exact this))
  have hγ (t : ℝ) : HasDerivAt (fun t : ℝ => (⟨1/2, t⟩ : ℂ)) I t := by
    have h : HasDerivAt (fun t : ℝ => (1/2 : ℂ) + t * I) (1 * I) t :=
      ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add _
    rw [one_mul] at h
    refine h.congr_of_eventuallyEq (.of_forall fun s => ?_)
    apply Complex.ext <;> simp
  have hd : ∀ t ∈ Ioc (0:ℝ) (1/2), HasDerivAt (fun t : ℝ => costaX ⟨1/2, t⟩ 1)
      (saddleDifferential ⟨1/2, t⟩ 1 * I).re t := fun t ht => hasDerivAt_costaX_one (hreg t ht) (hγ t) rfl
  have hm : StrictMonoOn (fun t : ℝ => costaX ⟨1/2, t⟩ 1) (Icc y (1/2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht =>
      (hd t ⟨hy.1.trans_le ht.1, ht.2⟩).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    have ht' : t ∈ Ioo (0:ℝ) (1/2) := ⟨hy.1.trans ht.1, ht.2⟩
    rw [(hd t ⟨ht'.1, ht'.2.le⟩).deriv]
    obtain ⟨h0, h1⟩ := chmEdgeP_mem ht'
    have hc := edge_cubic_lt h0 h1
    have he := e₁_re_pos
    have hq : 0 < 1 - chmEdgeP t^2 := by nlinarith
    have hval : saddleDifferential ⟨1/2, t⟩ 1 * I =
        ((1/2 * (2 * Real.pi / (1 - chmEdgeP t^2) - e₁.re * chmEdgeP t) : ℝ) : ℂ) := by
      change I * (wp _ + costaA^2 * (1 / (4 * (wp _^2 - e₁^2)))) / 2 * I = _
      rw [wp_right, costaA_sq, e₁_eq_ofReal]
      have h2 : ((e₁.re * chmEdgeP t : ℝ) : ℂ)^2 - (e₁.re : ℂ)^2 =
          ((-(e₁.re^2 * (1 - chmEdgeP t^2)) : ℝ) : ℂ) := by push_cast; ring
      simp only [ofReal_re]
      rw [h2]
      have h3 : ((-(e₁.re^2 * (1 - chmEdgeP t^2)) : ℝ) : ℂ) ≠ 0 :=
        ofReal_ne_zero.mpr (neg_ne_zero.mpr (by positivity))
      have h4 : I * (((e₁.re * chmEdgeP t : ℝ) : ℂ) + ((8 * Real.pi : ℝ) : ℂ) * (e₁.re : ℂ)^2 *
          (1 / (4 * ((-(e₁.re^2 * (1 - chmEdgeP t^2)) : ℝ) : ℂ)))) / 2 * I =
          (I * I) * ((((e₁.re * chmEdgeP t : ℝ) : ℂ) + ((8 * Real.pi : ℝ) : ℂ) * (e₁.re : ℂ)^2 *
          (1 / (4 * ((-(e₁.re^2 * (1 - chmEdgeP t^2)) : ℝ) : ℂ)))) / 2) := by ring
      rw [h4, I_mul_I]
      have h5 : -1 * ((e₁.re * chmEdgeP t + 8 * Real.pi * e₁.re^2 *
          (1 / (4 * (-(e₁.re^2 * (1 - chmEdgeP t^2)))))) / 2) =
          1/2 * (2 * Real.pi / (1 - chmEdgeP t^2) - e₁.re * chmEdgeP t) := by
        field_simp; ring
      rw [← h5]; push_cast; ring
    rw [hval, ofReal_re]
    refine mul_pos (by norm_num) (sub_pos.mpr ?_)
    rw [lt_div_iff₀ hq]; exact hc
  have h := hm (left_mem_Icc.mpr hy.2.le) (right_mem_Icc.mpr hy.2.le) hy.2
  simp only at h
  rwa [← omega_eq, costaX_omega, Pi.zero_apply] at h

theorem wp_im_nonpos_closed {z : ℂ} (hz : z ∈ costaTriangleClosed) (h0 : z ≠ 0) : (wp z).im ≤ 0 := by
  have hr := costaTriangleClosed_regular hz h0
  have hw : ContinuousAt wp z := (squarePeriods.analyticOnNhd_weierstrassP z hr).continuousAt
  have hl : Tendsto (fun ε : ℝ => ((1 - ε : ℝ) : ℂ) * z + (ε : ℂ) * ⟨1/4, 1/8⟩) (𝓝[>] 0) (𝓝 z) := by
    have hc : Continuous (fun ε : ℝ => ((1 - ε : ℝ) : ℂ) * z + (ε : ℂ) * ⟨1/4, 1/8⟩) := by fun_prop
    have := hc.tendsto 0
    simp only [sub_zero, ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto ((continuous_im.continuousAt.comp hw).tendsto.comp hl) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with ε hε
  refine (wp_quadrant ?_).2.le
  obtain ⟨h1, h2, h3⟩ := hz
  have a1 := mul_nonneg (sub_pos.mpr hε.2).le h1
  have a2 := mul_nonneg (sub_pos.mpr hε.2).le (sub_nonneg.mpr h2)
  have a3 := mul_nonneg (sub_pos.mpr hε.2).le (sub_nonneg.mpr h3)
  have b1 : (((1 - ε : ℝ) : ℂ) * z + (ε : ℂ) * ⟨1/4, 1/8⟩).re = (1 - ε) * z.re + ε * (1/4) := by
    rw [add_re, re_ofReal_mul, re_ofReal_mul]
  have b2 : (((1 - ε : ℝ) : ℂ) * z + (ε : ℂ) * ⟨1/4, 1/8⟩).im = (1 - ε) * z.im + ε * (1/8) := by
    rw [add_im, im_ofReal_mul, im_ofReal_mul]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [b1, b2] <;> linarith [hε.1]

theorem wp_re_nonneg_closed {z : ℂ} (hz : z ∈ costaTriangleClosed) (h0 : z ≠ 0) : 0 ≤ (wp z).re := by
  have hr := costaTriangleClosed_regular hz h0
  have hw : ContinuousAt wp z := (squarePeriods.analyticOnNhd_weierstrassP z hr).continuousAt
  have hl : Tendsto (fun ε : ℝ => ((1 - ε : ℝ) : ℂ) * z + (ε : ℂ) * ⟨1/4, 1/8⟩) (𝓝[>] 0) (𝓝 z) := by
    have hc : Continuous (fun ε : ℝ => ((1 - ε : ℝ) : ℂ) * z + (ε : ℂ) * ⟨1/4, 1/8⟩) := by fun_prop
    have := hc.tendsto 0
    simp only [sub_zero, ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ((continuous_re.continuousAt.comp hw).tendsto.comp hl) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with ε hε
  refine (wp_quadrant ?_).1.le
  obtain ⟨h1, h2, h3⟩ := hz
  have a1 := mul_nonneg (sub_pos.mpr hε.2).le h1
  have a2 := mul_nonneg (sub_pos.mpr hε.2).le (sub_nonneg.mpr h2)
  have a3 := mul_nonneg (sub_pos.mpr hε.2).le (sub_nonneg.mpr h3)
  have b1 : (((1 - ε : ℝ) : ℂ) * z + (ε : ℂ) * ⟨1/4, 1/8⟩).re = (1 - ε) * z.re + ε * (1/4) := by
    rw [add_re, re_ofReal_mul, re_ofReal_mul]
  have b2 : (((1 - ε : ℝ) : ℂ) * z + (ε : ℂ) * ⟨1/4, 1/8⟩).im = (1 - ε) * z.im + ε * (1/8) := by
    rw [add_im, im_ofReal_mul, im_ofReal_mul]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [b1, b2] <;> linarith [hε.1]

/-- On the diagonal the first coordinate is strictly increasing. -/
theorem costaX_diagonal_mono : StrictMonoOn (fun t : ℝ => costaX ⟨t, t⟩ 0) (Ioc 0 (1/2)) := by
  have hγ (t : ℝ) : HasDerivAt (fun t : ℝ => (⟨t, t⟩ : ℂ)) (1 + I) t := by
    have h : HasDerivAt (fun t : ℝ => (t : ℂ) * (1 + I)) (1 * (1 + I)) t :=
      (hasDerivAt_id t).ofReal_comp.mul_const _
    rw [one_mul] at h
    refine h.congr_of_eventuallyEq (.of_forall fun s => ?_)
    apply Complex.ext <;> simp
  have hmem : ∀ t ∈ Ioc (0:ℝ) (1/2), (⟨t, t⟩ : ℂ) ∈ costaTriangleClosed ∧ (⟨t, t⟩ : ℂ) ≠ 0 ∧
      (⟨t, t⟩ : ℂ) ≠ 1/2 := fun t ht => ⟨⟨ht.1.le, le_rfl, ht.2⟩, fun h => ht.1.ne' (congrArg re h),
        fun h => ht.1.ne' (by have := congrArg im h; norm_num at this; exact this)⟩
  have hd : ∀ t ∈ Ioc (0:ℝ) (1/2), HasDerivAt (fun t : ℝ => costaX ⟨t, t⟩ 0)
      (saddleDifferential ⟨t, t⟩ 0 * (1 + I)).re t := fun t ht =>
    hasDerivAt_costaX_zero (closed_regular (hmem t ht).1 (hmem t ht).2.1 (hmem t ht).2.2) (hγ t) rfl
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _) (fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [interior_Ioc] at ht
  have ht' : t ∈ Ioc (0:ℝ) (1/2) := ⟨ht.1, ht.2.le⟩
  rw [(hd t ht').deriv]
  have h1 := wp_im_nonpos_closed (hmem t ht').1 (hmem t ht').2.1
  have h2 : (wp ⟨t, t⟩).re = 0 := wp_re_diagonal rfl
  set κ := -(wp ⟨t, t⟩).im with hκ
  have hκ0 : 0 ≤ κ := by linarith
  have hw : wp ⟨t, t⟩ = ((-κ : ℝ) : ℂ) * I := by apply Complex.ext <;> simp [h2, hκ]
  have he := e₁_re_pos
  have hval : saddleDifferential ⟨t, t⟩ 0 =
      ((Real.pi * e₁.re^2 / (κ^2 + e₁.re^2) : ℝ) : ℂ) + ((-κ/2 : ℝ) : ℂ) * I := by
    change (wp _ - costaA^2 * (1 / (4 * (wp _^2 - e₁^2)))) / 2 = _
    rw [hw, costaA_sq, e₁_eq_ofReal]
    simp only [ofReal_re]
    have h3 : (((-κ : ℝ) : ℂ) * I)^2 - (e₁.re : ℂ)^2 = ((-(κ^2 + e₁.re^2) : ℝ) : ℂ) := by
      rw [mul_pow, I_sq]; push_cast; ring
    rw [h3]
    have h5 : (0:ℝ) < κ^2 + e₁.re^2 := by positivity
    have h4 : ((κ^2 + e₁.re^2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h5.ne'
    have h6 : 8 * Real.pi * e₁.re^2 * (1 / (4 * (-(κ^2 + e₁.re^2)))) =
      -(2 * (Real.pi * e₁.re^2 / (κ^2 + e₁.re^2))) := by field_simp; ring
    have h7 := congrArg (fun x : ℝ => (x : ℂ)) h6
    push_cast at h7 ⊢
    rw [h7]; ring
  rw [hval]
  have hp := Real.pi_pos
  have : 0 < Real.pi * e₁.re^2 / (κ^2 + e₁.re^2) := by positivity
  simp only [mul_re, add_re, add_im, ofReal_re, ofReal_im, im_ofReal_mul, I_re, I_im,
    one_re, one_im]
  linarith

theorem costaX_diagonal_neg {t : ℝ} (ht : t ∈ Ioo (0:ℝ) (1/2)) : costaX ⟨t, t⟩ 0 < 0 := by
  have h := costaX_diagonal_mono ⟨ht.1, ht.2.le⟩ (right_mem_Ioc.mpr (by norm_num)) ht.2
  simp only at h
  rwa [← omega_eq, costaX_omega, Pi.zero_apply] at h

end SteklovLean.Costa
