module

public import SteklovLean.Costa.InputFree.ObliqueWeak

@[expose] public section

/-!
# The model estimate at a flat boundary with a constant oblique vector
-/

noncomputable section
namespace SteklovLean.Costa.InputFree
open Set Metric MeasureTheory Filter Topology InnerProductSpace Laplacian
open scoped ContDiff ComplexConjugate

local notation:max "D2" v:max => fderiv ℝ (fderiv ℝ v)

/-- Second differences of a weak solution of `ΔW = div F`. -/
theorem second_difference_bound : ∃ C : ℝ, 0 < C ∧ ∀ (W : ℂ → ℝ), ContDiff ℝ 1 W →
    ∀ (F : ℂ → ℂ →L[ℝ] ℝ), (∀ x r, WeakDivergence W F x r) → ∀ (q : ℂ) (A G : ℝ),
    (∀ y ∈ closedBall q 4, |W y| ≤ A) → (∀ y ∈ closedBall q 4, ‖F y‖ ≤ G) →
    ∀ a h : ℂ, ‖a‖ ≤ 1 → ‖h‖ ≤ 1 →
      |(W (q+h+a) - W (q+h)) - (W (q+a) - W q)| ≤ C * (A * ‖a‖ * ‖h‖ + G) := by
  obtain ⟨C, hC0, hC⟩ := second_difference radialPhi_smooth radialPhi_compact
  let c := ∫ y, radialPhi y
  let B := ∫ y, |radialPhi y|
  let m := volume.real (closedBall (0:ℂ) 4)
  have hc : 0 < c := radialPhi_integral_pos
  have hB : 0 ≤ B := integral_nonneg fun _ => abs_nonneg _
  have hm : 0 ≤ m := measureReal_nonneg
  refine ⟨c⁻¹ * (C*m + 4*B + 1), by positivity, fun W hW F hF q A G hA hG a h ha hh => ?_⟩
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA q (mem_closedBall_self (by norm_num)))
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG q (mem_closedBall_self (by norm_num)))
  let I (p : ℂ) : ℝ := ∫ z, radialPhi (z - p) * W z
  have hint (p : ℂ) : Integrable fun z => radialPhi (z - p) * W z := by
    refine Continuous.integrable_of_hasCompactSupport
      ((radialPhi_smooth.continuous.comp (continuous_id.sub continuous_const)).mul hW.continuous) ?_
    exact (radialPhi_compact.comp_homeomorph (Homeomorph.subRight p)).mul_right
  have hI (p : ℂ) : I p = radialMean W p 1 := by
    have h1 := integral_add_right_eq_self (μ := volume) (fun z => radialPhi (z - p) * W z) p
    change ∫ z, radialPhi (z - p) * W z = _
    rw [← h1, radialMean]
    simp only [add_sub_cancel_right, one_smul, add_comm p]
  have hp {p : ℂ} (hp : ‖p - q‖ ≤ 2) : |I p - c * W p| ≤ G * B := by
    rw [hI]
    refine radialMean_sub_le_weak hW (hF p 1) fun y hy => hG y ?_
    rw [mem_closedBall, dist_eq_norm] at hy ⊢
    calc ‖y - q‖ = ‖(y - p) + (p - q)‖ := by rw [sub_add_sub_cancel]
      _ ≤ 1 + 2 := (norm_add_le _ _).trans (add_le_add hy hp)
      _ ≤ 4 := by norm_num
  let K (z : ℂ) : ℝ := (radialPhi (z-(q+h+a)) - radialPhi (z-(q+h))) -
      (radialPhi (z-(q+a)) - radialPhi (z-q))
  have s2 (p q : ℂ) : Integrable fun z => radialPhi (z - p) * W z - radialPhi (z - q) * W z :=
    (hint p).sub (hint q)
  have hsum : (I (q+h+a) - I (q+h)) - (I (q+a) - I q) = ∫ z, K z * W z := by
    simp only [I]
    rw [← integral_sub (hint _) (hint _), ← integral_sub (hint _) (hint _),
      ← integral_sub (s2 _ _) (s2 _ _)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [K]
    ring
  have hKb (z : ℂ) : |K z| ≤ C * ‖h‖ * ‖a‖ := by
    have h1 := hC (-h) (-a) (z - q)
    rw [norm_neg, norm_neg, Real.norm_eq_abs] at h1
    convert h1 using 2
    simp only [K, sub_eq_add_neg, neg_add_rev]
    ring_nf
  have hK0 {z : ℂ} (hz : z ∉ closedBall q 4) : K z = 0 := by
    rw [mem_closedBall, dist_eq_norm, not_le] at hz
    have h1 {p : ℂ} (hp : ‖p‖ ≤ 2) : radialPhi (z - (q + p)) = 0 := by
      refine radialPhi_zero ?_
      rw [mem_closedBall_zero_iff, not_le, ← sub_sub]
      linarith [norm_sub_norm_le (z - q) p]
    have n1 := norm_add_le h a
    have e0 := h1 (p := 0) (by simp)
    rw [add_zero] at e0
    simp only [K]
    rw [add_assoc q h a, h1 (by linarith), h1 (by linarith), h1 (by linarith), e0]
    ring
  have hKint : |∫ z, K z * W z| ≤ C * ‖h‖ * ‖a‖ * A * m := by
    have h1 : ∫ z, K z * W z = ∫ z in closedBall q 4, K z * W z := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
      rw [hK0 hz, zero_mul]
    have h2 : m = volume.real (closedBall q 4) := by
      simp only [m, measureReal_def, Complex.volume_closedBall]
    rw [h1, ← Real.norm_eq_abs, h2]
    refine norm_setIntegral_le_of_norm_le_const (isCompact_closedBall _ _).measure_lt_top
      fun z hz => ?_
    rw [norm_mul]
    exact mul_le_mul (hKb z) (hA z hz) (norm_nonneg _) (by positivity)
  have n1 := norm_add_le h a
  have e1 := abs_le.mp (hp (p := q+h+a) (by rw [add_assoc, add_sub_cancel_left]; linarith))
  have e2 := abs_le.mp (hp (p := q+h) (by rw [add_sub_cancel_left]; linarith))
  have e3 := abs_le.mp (hp (p := q+a) (by rw [add_sub_cancel_left]; linarith))
  have e4 := abs_le.mp (hp (p := q) (by simp))
  rw [← hsum] at hKint
  have e9 := abs_le.mp hKint
  have hfin : |c * ((W (q+h+a) - W (q+h)) - (W (q+a) - W q))| ≤
      C * ‖h‖ * ‖a‖ * A * m + 4 * (G * B) := by
    rw [abs_le]
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, e9.1, e9.2]
  rw [abs_mul, abs_of_pos hc] at hfin
  rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
  refine hfin.trans ?_
  have p1 : 0 ≤ A * ‖a‖ * ‖h‖ := by positivity
  nlinarith [mul_nonneg hC0 hm, mul_nonneg (mul_nonneg hC0 hm) hG0, mul_nonneg hB p1,
    mul_nonneg hG0 hB]

/-- The oblique derivative minus its boundary values. -/
def obliquePsi (v : ℂ → ℝ) (b z : ℂ) : ℝ := dirDeriv v b z - dirDeriv v b (z.re : ℂ)

/-- The source of its equation. -/
def obliqueSource (v : ℂ → ℝ) (b z : ℂ) : ℂ →L[ℝ] ℝ :=
  Δ v z • (b.re • Complex.reCLM + b.im • Complex.imCLM) -
    (D2 v (z.re : ℂ) 1 b) • Complex.reCLM

section
variable {v : ℂ → ℝ} (hv : ContDiff ℝ 2 v) (b : ℂ)
include hv

theorem second_continuous : Continuous (D2 v) :=
  (hv.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by simp)

theorem laplacian_continuous : Continuous (Δ v) := by
  have : Δ v = fun z => D2 v z 1 1 + D2 v z Complex.I Complex.I := funext (laplacian_eq_fderiv_two v)
  rw [this]
  have h := second_continuous hv
  exact ((h.clm_apply continuous_const).clm_apply continuous_const).add
    ((h.clm_apply continuous_const).clm_apply continuous_const)

theorem obliquePsi_contDiff : ContDiff ℝ 1 (obliquePsi v b) :=
  (dirDeriv_contDiff hv b).sub ((dirDeriv_contDiff hv b).comp
    (Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff))

omit hv in
theorem obliquePsi_real (x : ℝ) : obliquePsi v b x = 0 := by simp [obliquePsi]

theorem obliquePsi_fderiv (z ξ : ℂ) : fderiv ℝ (obliquePsi v b) z ξ =
    D2 v z ξ b - ξ.re * D2 v (z.re : ℂ) 1 b := by
  have hd := (dirDeriv_contDiff hv b).differentiable (by simp)
  have h1 : HasFDerivAt (fun z : ℂ => dirDeriv v b (z.re : ℂ))
      ((fderiv ℝ (dirDeriv v b) (z.re : ℂ)).comp (Complex.ofRealCLM.comp Complex.reCLM)) z :=
    (hd _).hasFDerivAt.comp z (Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt
  have h2 := ((hd z).hasFDerivAt.sub h1).fderiv
  change fderiv ℝ (obliquePsi v b) z = _ at h2
  rw [h2]
  change fderiv ℝ (dirDeriv v b) z ξ - fderiv ℝ (dirDeriv v b) (z.re : ℂ) ((ξ.re : ℝ) : ℂ) = _
  rw [dirDeriv_fderiv hv, clm_plane _ ((ξ.re : ℝ) : ℂ), dirDeriv_fderiv hv]
  simp

theorem obliqueSource_continuous : Continuous (obliqueSource v b) := by
  have h1 : Continuous fun z : ℂ => D2 v (z.re : ℂ) 1 b :=
    (((second_continuous hv).comp (Complex.continuous_ofReal.comp Complex.continuous_re)).clm_apply
      continuous_const).clm_apply continuous_const
  exact ((laplacian_continuous hv).smul continuous_const).sub (h1.smul continuous_const)

/-- The reflected function is a weak solution in the plane. -/
theorem oblique_weak (x : ℂ) (r : ℝ) :
    WeakDivergence (oddRefl (obliquePsi v b)) (oddForm (obliqueSource v b)) x r := by
  intro φ hφ hs
  have hc : HasCompactSupport φ := (isCompact_closedBall x r).of_isClosed_subset (isClosed_tsupport φ) hs
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hψ := obliquePsi_contDiff hv b
  rw [oddRefl_fderiv (hψ.differentiable (by simp)) (obliquePsi_real b),
    odd_test (hψ.continuous_fderiv (by simp)) hφ2 hc, odd_test (obliqueSource_continuous hv b) hφ2 hc]
  let Φ : ℂ → ℝ := fun z => φ z - φ (conj z)
  have hΦ : ContDiff ℝ 2 Φ := hφ2.sub (hφ2.comp Complex.conjCLE.contDiff)
  have hΦc : HasCompactSupport Φ := hc.sub (hc.comp_homeomorph Complex.conjCLE.toHomeomorph)
  have hΦ0 (x : ℝ) : Φ x = 0 := by simp [Φ]
  have key := lower_oblique hv hΦ hΦc hΦ0 b
  have hcΦ (ξ : ℂ) : Continuous fun z => fderiv ℝ Φ z ξ :=
    (hΦ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcp (ξ : ℂ) : Continuous fun z => fderiv ℝ (dirDeriv v b) z ξ :=
    ((dirDeriv_contDiff hv b).continuous_fderiv (by simp)).clm_apply continuous_const
  have hcg : Continuous fun z : ℂ => D2 v (z.re : ℂ) 1 b :=
    (((second_continuous hv).comp (Complex.continuous_ofReal.comp Complex.continuous_re)).clm_apply
      continuous_const).clm_apply continuous_const
  have hcs (ξ : ℂ) : HasCompactSupport fun z => fderiv ℝ Φ z ξ := hΦc.fderiv_apply (𝕜 := ℝ) ξ
  have i0 : Integrable (fun z : ℂ => D2 v (z.re : ℂ) 1 b * fderiv ℝ Φ z 1) (volume.restrict lowerHalf) :=
    ((hcg.mul (hcΦ 1)).integrable_of_hasCompactSupport (hcs 1).mul_left).integrableOn
  have i1 : Integrable (fun z => fderiv ℝ (dirDeriv v b) z 1 * fderiv ℝ Φ z 1 +
      fderiv ℝ (dirDeriv v b) z Complex.I * fderiv ℝ Φ z Complex.I) (volume.restrict lowerHalf) :=
    ((((hcp 1).mul (hcΦ 1)).add ((hcp Complex.I).mul (hcΦ Complex.I))).integrable_of_hasCompactSupport
      ((hcs 1).mul_left.add (hcs Complex.I).mul_left)).integrableOn
  have i2 : Integrable (fun z => Δ v z * (b.re * fderiv ℝ Φ z 1 + b.im * fderiv ℝ Φ z Complex.I))
      (volume.restrict lowerHalf) :=
    (((laplacian_continuous hv).mul ((continuous_const.mul (hcΦ 1)).add
      (continuous_const.mul (hcΦ Complex.I)))).integrable_of_hasCompactSupport
      ((hcs 1).mul_left.add (hcs Complex.I).mul_left).mul_left).integrableOn
  have k1 := integral_sub i1 i0
  have k2 := integral_sub i2 i0
  rw [key] at k1
  have k3 := k1.trans k2.symm
  refine Eq.trans (integral_congr_ae (.of_forall fun z => ?_)) (k3.trans
    (integral_congr_ae (.of_forall fun z => ?_)))
  · simp only [obliquePsi_fderiv hv, dirDeriv_fderiv hv]
    change (D2 v z 1 b - (1:ℂ).re * _) * fderiv ℝ Φ z 1 +
      (D2 v z Complex.I b - Complex.I.re * _) * fderiv ℝ Φ z Complex.I = _
    simp only [Complex.one_re, Complex.I_re]; ring
  · change _ = (Δ v z * (b.re * (1:ℂ).re + b.im * (1:ℂ).im) - D2 v (z.re : ℂ) 1 b * (1:ℂ).re) * fderiv ℝ Φ z 1 +
      (Δ v z * (b.re * Complex.I.re + b.im * Complex.I.im) - D2 v (z.re : ℂ) 1 b * Complex.I.re) *
        fderiv ℝ Φ z Complex.I
    simp only [Complex.one_re, Complex.I_re, Complex.one_im, Complex.I_im]; ring

end

/-- Subtraction of the second Taylor polynomial. -/
theorem taylor_subtract {v : ℂ → ℝ} (hv : ContDiff ℝ 2 v) :
    ∃ w : ℂ → ℝ, ContDiff ℝ 2 w ∧ fderiv ℝ w 0 = 0 ∧ ∀ y, D2 w y = D2 v y - D2 v 0 := by
  let B := D2 v 0
  let q (y : ℂ) : ℝ := fderiv ℝ v 0 y + 1/2 * B y y
  have hsymm (x y : ℂ) : B x y = B y x := (hv.contDiffAt.isSymmSndFDerivAt (by simp)) x y
  have hd1 := hv.differentiable (by simp)
  have hd2 : Differentiable ℝ (fderiv ℝ v) :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hq (y : ℂ) : HasFDerivAt q (fderiv ℝ v 0 + B y) y := by
    have h1 : HasFDerivAt (fun y => B y y) ((B y).comp (ContinuousLinearMap.id ℝ ℂ) + B.flip y) y := by
      have := (B.hasFDerivAt (x := y)).clm_apply (hasFDerivAt_id y)
      exact this
    refine ((fderiv ℝ v 0).hasFDerivAt.add (h1.const_mul (1/2))).congr_fderiv ?_
    ext ξ
    change fderiv ℝ v 0 ξ + 1/2 * (B y ξ + B ξ y) = fderiv ℝ v 0 ξ + B y ξ
    rw [hsymm ξ y]; ring
  have hqc : ContDiff ℝ 2 q :=
    (fderiv ℝ v 0).contDiff.add (contDiff_const.mul (B.contDiff.clm_apply contDiff_id))
  have hw1 : fderiv ℝ (fun y => v y - q y) = fun y => fderiv ℝ v y - (fderiv ℝ v 0 + B y) :=
    funext fun y => ((hd1 y).hasFDerivAt.sub (hq y)).fderiv
  refine ⟨fun y => v y - q y, hv.sub hqc, ?_, fun y => ?_⟩
  · rw [hw1]; simp
  · rw [hw1]
    exact ((hd2 y).hasFDerivAt.sub (B.hasFDerivAt.const_add _)).fderiv

theorem second_norm_le (D : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :
    ‖D‖ ≤ |D 1 1| + |D 1 Complex.I| + |D Complex.I 1| + |D Complex.I Complex.I| := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun x y => ?_
  have h1 := clm_plane (D x) y
  have h2 : D x 1 = x.re * D 1 1 + x.im * D Complex.I 1 := clm_plane (D.flip 1) x
  have h3 : D x Complex.I = x.re * D 1 Complex.I + x.im * D Complex.I Complex.I :=
    clm_plane (D.flip Complex.I) x
  have a1 := Complex.abs_re_le_norm x
  have a2 := Complex.abs_im_le_norm x
  have a3 := Complex.abs_re_le_norm y
  have a4 := Complex.abs_im_le_norm y
  have hb {s t c X Y : ℝ} (hs : |s| ≤ X) (ht : |t| ≤ Y) : |s * t * c| ≤ |c| * X * Y := by
    rw [abs_mul, abs_mul]
    have := mul_le_mul hs ht (abs_nonneg t) ((abs_nonneg s).trans hs)
    nlinarith [abs_nonneg c]
  rw [h1, h2, h3, Real.norm_eq_abs, show y.re * (x.re * D 1 1 + x.im * D Complex.I 1) +
    y.im * (x.re * D 1 Complex.I + x.im * D Complex.I Complex.I) =
    x.re * y.re * D 1 1 + x.re * y.im * D 1 Complex.I + x.im * y.re * D Complex.I 1 +
      x.im * y.im * D Complex.I Complex.I by ring]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_
  have := hb (c := D 1 1) a1 a3
  have := hb (c := D 1 Complex.I) a1 a4
  have := hb (c := D Complex.I 1) a2 a3
  have := hb (c := D Complex.I Complex.I) a2 a4
  linarith


theorem conj_comp_norm (L : ℂ →L[ℝ] ℝ) : ‖L.comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)‖ ≤ ‖L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
  have := L.le_opNorm (conj y)
  rwa [Complex.norm_conj] at this

theorem oddForm_norm {L : ℂ → ℂ →L[ℝ] ℝ} {r G : ℝ}
    (h : ∀ y ∈ closedBall (0:ℂ) r, y.im ≤ 0 → ‖L y‖ ≤ G) : ∀ y ∈ closedBall (0:ℂ) r, ‖oddForm L y‖ ≤ G := by
  intro y hy
  by_cases h0 : y.im ≤ 0
  · rw [oddForm, ite_eq_left h0]; exact h y hy h0
  · rw [oddForm, ite_eq_right h0, norm_neg]
    refine (conj_comp_norm _).trans (h _ ?_ ?_)
    · rw [mem_closedBall_zero_iff] at hy ⊢; rwa [Complex.norm_conj]
    · rw [Complex.conj_im]; linarith [not_le.mp h0]

set_option maxHeartbeats 1600000 in
/-- **The model estimate.** -/
theorem oblique_model {β B : ℝ} (hβ : 0 < β) (hB : 0 ≤ B) : ∃ C : ℝ, 0 < C ∧ ∀ (b : ℂ), β ≤ b.im →
    ‖b‖ ≤ B → ∀ (v : ℂ → ℝ), ContDiff ℝ 2 v → ∀ ε G κ s : ℝ, 0 < s → s ≤ 1 →
      (∀ y ∈ closedBall (0:ℂ) 8, y.im ≤ 0 → ‖D2 v y - D2 v 0‖ ≤ ε) →
      (∀ y ∈ closedBall (0:ℂ) 8, y.im ≤ 0 → |Δ v y - Δ v 0| ≤ G) →
      (∀ x : ℝ, |x| ≤ 8 → |D2 v x 1 b - D2 v 0 1 b| ≤ G) →
      ∀ h₁ h₂ : ℂ, ‖h₁‖ ≤ 1 → h₁.im ≤ 0 → ‖h₂‖ ≤ 1 → h₂.im ≤ 0 → ‖h₂ - h₁‖ ≤ 1 →
        (∀ y ∈ closedBall h₁ s, y.im ≤ 0 → ‖D2 v y - D2 v h₁‖ ≤ κ) →
        (∀ y ∈ closedBall h₂ s, y.im ≤ 0 → ‖D2 v y - D2 v h₂‖ ≤ κ) →
        ‖D2 v h₂ - D2 v h₁‖ ≤ C * (ε * ‖h₂ - h₁‖ + G / s + κ) := by
  obtain ⟨C₀, hC₀, H⟩ := second_difference_bound
  let K := C₀ * (16*B + 2*B + 1) + 6*B + 14
  have hK : 0 < K := by positivity
  refine ⟨4 * ((2*B + B^2) * K / β^2) + 1, by positivity, ?_⟩
  intro b hb hbB v hv ε G κ s hs hs1 hε hG hGb h₁ h₂ n1 i1 n2 i2 n12 hκ₁ hκ₂
  have h80 : (0:ℂ) ∈ closedBall (0:ℂ) 8 := mem_closedBall_self (by norm_num)
  have hε0 : 0 ≤ ε := (norm_nonneg (D2 v 0 - D2 v 0)).trans (hε 0 h80 le_rfl)
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG 0 h80 le_rfl)
  have hκ0 : 0 ≤ κ := (norm_nonneg (D2 v h₁ - D2 v h₁)).trans (hκ₁ h₁ (mem_closedBall_self hs.le) i1)
  obtain ⟨w, hw, hw0, hwD⟩ := taylor_subtract hv
  have hconv : Convex ℝ (closedBall (0:ℂ) 8 ∩ {y | y.im ≤ 0}) :=
    (convex_closedBall _ _).inter (convex_halfSpace_im_le 0)
  have hwd : Differentiable ℝ (fderiv ℝ w) :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hgrad : ∀ y ∈ closedBall (0:ℂ) 8, y.im ≤ 0 → ‖fderiv ℝ w y‖ ≤ 8 * ε := fun y hy hyi => by
    have h1 := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (C := ε)
      (fun z _ => (hwd z).hasFDerivAt.hasFDerivWithinAt) (fun z hz => by
        rw [hwD]; exact hε z hz.1 hz.2) ⟨h80, (le_rfl : (0:ℝ) ≤ 0)⟩ ⟨hy, hyi⟩
    rw [hw0, sub_zero, sub_zero] at h1
    have h2 := mem_closedBall_zero_iff.mp hy
    nlinarith
  have hΔ (y : ℂ) : Δ w y = Δ v y - Δ v 0 := by
    simp only [laplacian_eq_fderiv_two, hwD, _root_.sub_apply]; ring
  have hline (x : ℝ) (hx : |x| ≤ 8) : |D2 w x 1 b| ≤ G := by
    rw [hwD]; exact hGb x hx
  have hre {y : ℂ} {r : ℝ} (hy : y ∈ closedBall (0:ℂ) r) : |y.re| ≤ r :=
    (Complex.abs_re_le_norm y).trans (mem_closedBall_zero_iff.mp hy)
  let ψ := obliquePsi w b
  let W := oddRefl ψ
  have hψ : ContDiff ℝ 1 ψ := obliquePsi_contDiff hw b
  have hψ0 : ∀ x : ℝ, ψ x = 0 := obliquePsi_real b
  have hW : ContDiff ℝ 1 W := oddRefl_contDiff hψ hψ0
  have hWd : fderiv ℝ W = oddForm (fderiv ℝ ψ) := oddRefl_fderiv (hψ.differentiable (by simp)) hψ0
  -- the supremum
  have hψb : ∀ y ∈ closedBall (0:ℂ) 8, y.im ≤ 0 → |ψ y| ≤ 16*ε*B := fun y hy hyi => by
    have hr : ((y.re : ℝ) : ℂ) ∈ closedBall (0:ℂ) 8 := by
      rw [mem_closedBall_zero_iff, Complex.norm_real]; exact hre hy
    have t1 := ((fderiv ℝ w y).le_opNorm b).trans (mul_le_mul (hgrad y hy hyi) hbB (norm_nonneg _) (by positivity))
    have t2 := ((fderiv ℝ w (y.re : ℂ)).le_opNorm b).trans
      (mul_le_mul (hgrad _ hr (by simp)) hbB (norm_nonneg _) (by positivity))
    rw [Real.norm_eq_abs] at t1 t2
    refine (abs_sub _ _).trans ((add_le_add t1 t2).trans_eq (by ring))
  have hWb : ∀ y ∈ closedBall (0:ℂ) 8, |W y| ≤ 16*ε*B := fun y hy => by
    by_cases h0 : y.im ≤ 0
    · simp only [W, oddRefl, ite_eq_left h0]; exact hψb y hy h0
    · simp only [W, oddRefl, ite_eq_right h0, abs_neg]
      refine hψb _ ?_ (by rw [Complex.conj_im]; linarith [not_le.mp h0])
      rw [mem_closedBall_zero_iff] at hy ⊢; rwa [Complex.norm_conj]
  -- the source
  have hbr := (Complex.abs_re_le_norm b).trans hbB
  have hbi := (Complex.abs_im_le_norm b).trans hbB
  have hFb : ∀ y ∈ closedBall (0:ℂ) 8, ‖oddForm (obliqueSource w b) y‖ ≤ (2*B+1)*G := by
    refine oddForm_norm fun y hy hyi => ?_
    have t1 : |Δ w y| ≤ G := by rw [hΔ]; exact hG y hy hyi
    have t2 := hline y.re (hre hy)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ => ?_
    change ‖Δ w y * (b.re * ξ.re + b.im * ξ.im) - D2 w (y.re : ℂ) 1 b * ξ.re‖ ≤ _
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have t3 : |b.re * ξ.re + b.im * ξ.im| ≤ 2*B*‖ξ‖ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have := mul_le_mul hbr (Complex.abs_re_le_norm ξ) (abs_nonneg _) hB
      have := mul_le_mul hbi (Complex.abs_im_le_norm ξ) (abs_nonneg _) hB
      linarith
    have := mul_le_mul t1 t3 (abs_nonneg _) hG0
    have := mul_le_mul t2 (Complex.abs_re_le_norm ξ) (abs_nonneg _) hG0
    linarith
  have hsub {h y : ℂ} {r : ℝ} (hh : ‖h‖ ≤ 1) (hr : r ≤ 7) (hy : y ∈ closedBall h r) :
      y ∈ closedBall (0:ℂ) 8 := by
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [mem_closedBall_zero_iff]
    calc ‖y‖ = ‖(y - h) + h‖ := by rw [sub_add_cancel]
      _ ≤ 8 := (norm_add_le _ _).trans (by linarith)
  -- the variation of the gradient
  have hvarψ {h : ℂ} (nh : ‖h‖ ≤ 1) (hκ : ∀ y ∈ closedBall h s, y.im ≤ 0 → ‖D2 v y - D2 v h‖ ≤ κ) :
      ∀ y ∈ closedBall h s, y.im ≤ 0 → ‖fderiv ℝ ψ y - fderiv ℝ ψ h‖ ≤ B*κ + 2*G := fun y hy hyi => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ => ?_
    rw [_root_.sub_apply, obliquePsi_fderiv hw, obliquePsi_fderiv hw, Real.norm_eq_abs]
    have t1 : |D2 w y ξ b - D2 w h ξ b| ≤ κ * ‖ξ‖ * B := by
      have := (D2 v y - D2 v h).le_opNorm₂ ξ b
      rw [hwD, hwD, ← _root_.sub_apply, ← _root_.sub_apply, sub_sub_sub_cancel_right, ← Real.norm_eq_abs]
      refine this.trans ?_
      have := hκ y hy hyi
      gcongr
    have t2 := hline y.re (hre (hsub nh (by linarith) hy))
    have t3 := hline h.re (hre (r := 8) (mem_closedBall_zero_iff.mpr (by linarith)))
    have t4 := Complex.abs_re_le_norm ξ
    have t5 := mul_le_mul t4 t2 (abs_nonneg _) (norm_nonneg _)
    have t6 := mul_le_mul t4 t3 (abs_nonneg _) (norm_nonneg _)
    rw [← abs_mul] at t5 t6
    have t1 := abs_le.mp t1
    have t5 := abs_le.mp t5
    have t6 := abs_le.mp t6
    rw [abs_le]
    constructor <;> linarith [t1.1, t1.2, t5.1, t5.2, t6.1, t6.2]
  have hvarW {h : ℂ} (nh : ‖h‖ ≤ 1) (ih : h.im ≤ 0)
      (hκ : ∀ y ∈ closedBall h s, y.im ≤ 0 → ‖D2 v y - D2 v h‖ ≤ κ) :
      ∀ y ∈ closedBall h s, ‖fderiv ℝ W y - fderiv ℝ W h‖ ≤ 3*(B*κ + 2*G) := fun y hy => by
    have hP : 0 ≤ B*κ + 2*G := by positivity
    have hh : fderiv ℝ W h = fderiv ℝ ψ h := by rw [hWd, oddForm, ite_eq_left ih]
    rw [hh]
    by_cases h0 : y.im ≤ 0
    · rw [hWd, oddForm, ite_eq_left h0]
      linarith [hvarψ nh hκ y hy h0]
    · have h0' := not_le.mp h0
      rw [mem_closedBall, dist_eq_norm] at hy
      have hy1 := hvarψ nh hκ (conj y) (by
        rw [mem_closedBall, dist_eq_norm]
        refine le_trans ?_ hy
        rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]
        refine Real.sqrt_le_sqrt ?_
        simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
        nlinarith [mul_nonneg h0'.le (neg_nonneg.mpr ih)]) (by rw [Complex.conj_im]; linarith)
      have hp1 := hvarψ nh hκ ((h.re : ℝ) : ℂ) (by
        rw [mem_closedBall, dist_eq_norm]
        have e : ((h.re : ℝ) : ℂ) - h = ((-h.im : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp
        rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        have := (abs_le.mp ((Complex.abs_im_le_norm (y - h)).trans hy)).2
        rw [Complex.sub_im] at this
        linarith) (by simp)
      have hp2 : fderiv ℝ ψ (h.re : ℂ) =
          -((fderiv ℝ ψ (h.re : ℂ)).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) := by
        have h4 := tangential_zero (hψ.differentiable (by simp)) hψ0 h.re
        ext ξ
        change _ = -(fderiv ℝ ψ (h.re : ℂ) (conj ξ))
        rw [clm_plane _ ξ, clm_plane _ (conj ξ), h4]
        simp
      have e : fderiv ℝ W y - fderiv ℝ ψ h =
          -((fderiv ℝ ψ (conj y) - fderiv ℝ ψ (h.re : ℂ)).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) +
            (fderiv ℝ ψ (h.re : ℂ) - fderiv ℝ ψ h) := by
        rw [hWd, oddForm, ite_eq_right h0]
        nth_rw 2 [hp2]
        rw [ContinuousLinearMap.sub_comp]; abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg]
      have k1 := conj_comp_norm (fderiv ℝ ψ (conj y) - fderiv ℝ ψ (h.re : ℂ))
      have k2 : ‖fderiv ℝ ψ (conj y) - fderiv ℝ ψ (h.re : ℂ)‖ ≤ 2*(B*κ + 2*G) := by
        rw [← sub_sub_sub_cancel_right _ _ (fderiv ℝ ψ h)]
        exact (norm_sub_le _ _).trans (by linarith)
      linarith
  have hstep {h a : ℂ} (nh : ‖h‖ ≤ 1) (ih : h.im ≤ 0)
      (hκ : ∀ y ∈ closedBall h s, y.im ≤ 0 → ‖D2 v y - D2 v h‖ ≤ κ) (ha : ‖a‖ ≤ s) :
      |W (h + a) - W h - fderiv ℝ W h a| ≤ 3*(B*κ + 2*G) * s := by
    have hP : 0 ≤ 3*(B*κ + 2*G) := by positivity
    have hWdiff := hW.differentiable (by simp)
    have h2 := (convex_closedBall h s).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (𝕜 := ℝ) (f := fun z => W z - fderiv ℝ W h z) (f' := fun z => fderiv ℝ W z - fderiv ℝ W h)
      (x := h) (y := h+a)
      (fun z _ => ((hWdiff z).hasFDerivAt.sub (fderiv ℝ W h).hasFDerivAt).hasFDerivWithinAt)
      (hvarW nh ih hκ) (mem_closedBall_self hs.le) (by simpa [dist_eq_norm] using ha)
    rw [Real.norm_eq_abs, add_sub_cancel_left, map_add] at h2
    have e : W (h+a) - (fderiv ℝ W h h + fderiv ℝ W h a) - (W h - fderiv ℝ W h h) =
      W (h + a) - W h - fderiv ℝ W h a := by ring
    rw [e] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left ha hP)
  -- the gradient at the two points
  let N := C₀ * (16*ε*B * ‖h₂ - h₁‖ + (2*B+1)*(G/s)) + 6*(B*κ + 2*G)
  have hGs : G ≤ G/s := by rw [le_div_iff₀ hs]; nlinarith
  have hGs0 : 0 ≤ G/s := by positivity
  have hdW (ξ : ℂ) (hξ : ‖ξ‖ = 1) : |fderiv ℝ W h₂ ξ - fderiv ℝ W h₁ ξ| ≤ N := by
    have na : ‖s • ξ‖ = s := by rw [norm_smul, hξ, mul_one, Real.norm_of_nonneg hs.le]
    have t0 := H W hW _ (fun x r => oblique_weak hw b x r) h₁ (16*ε*B) ((2*B+1)*G)
      (fun y hy => hWb y (hsub n1 (by norm_num) hy)) (fun y hy => hFb y (hsub n1 (by norm_num) hy))
      (s • ξ) (h₂ - h₁) (by rw [na]; exact hs1) n12
    rw [add_sub_cancel, na] at t0
    have t1 := abs_le.mp (hstep (a := s • ξ) n1 i1 hκ₁ na.le)
    have t2 := abs_le.mp (hstep (a := s • ξ) n2 i2 hκ₂ na.le)
    have t0 := abs_le.mp t0
    simp only [map_smul, smul_eq_mul] at t1 t2
    have e : N * s = C₀ * (16*ε*B * s * ‖h₂ - h₁‖ + (2*B+1)*G) + 2*(3*(B*κ + 2*G)*s) := by
      simp only [N]; field_simp; ring
    refine le_of_mul_le_mul_right ?_ hs
    rw [e, ← abs_of_pos hs, ← abs_mul, abs_of_pos hs, abs_le]
    constructor <;> linarith [t0.1, t0.2, t1.1, t1.2, t2.1, t2.2]
  have hN0 : 0 ≤ N := by positivity
  have hWψ {h : ℂ} (ih : h.im ≤ 0) : fderiv ℝ W h = fderiv ℝ ψ h := by rw [hWd, oddForm, ite_eq_left ih]
  let D := D2 v h₂ - D2 v h₁
  have hDw : D = D2 w h₂ - D2 w h₁ := by rw [hwD, hwD, sub_sub_sub_cancel_right]
  have hm : |D 1 b| ≤ N + 2*G := by
    have t1 := abs_le.mp (hdW 1 (by simp))
    rw [hWψ i1, hWψ i2, obliquePsi_fderiv hw, obliquePsi_fderiv hw, Complex.one_re] at t1
    have t2 := abs_le.mp (hline h₁.re (hre (r := 8) (mem_closedBall_zero_iff.mpr (by linarith))))
    have t3 := abs_le.mp (hline h₂.re (hre (r := 8) (mem_closedBall_zero_iff.mpr (by linarith))))
    rw [hDw, abs_le]
    change _ ≤ D2 w h₂ 1 b - D2 w h₁ 1 b ∧ D2 w h₂ 1 b - D2 w h₁ 1 b ≤ _
    constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2]
  have hn : |D Complex.I b| ≤ N + 2*G := by
    have t1 := hdW Complex.I (by simp)
    rw [hWψ i1, hWψ i2, obliquePsi_fderiv hw, obliquePsi_fderiv hw, Complex.I_re, zero_mul, zero_mul,
      sub_zero, sub_zero] at t1
    rw [hDw]
    change |D2 w h₂ Complex.I b - D2 w h₁ Complex.I b| ≤ _
    linarith
  have hf : |D 1 1 + D Complex.I Complex.I| ≤ N + 2*G := by
    have t1 := abs_le.mp (hG h₁ (mem_closedBall_zero_iff.mpr (by linarith)) i1)
    have t2 := abs_le.mp (hG h₂ (mem_closedBall_zero_iff.mpr (by linarith)) i2)
    rw [laplacian_eq_fderiv_two, laplacian_eq_fderiv_two] at t1 t2
    change |(D2 v h₂ 1 1 - D2 v h₁ 1 1) + (D2 v h₂ Complex.I Complex.I - D2 v h₁ Complex.I Complex.I)| ≤ _
    rw [abs_le]
    constructor <;> linarith [t1.1, t1.2, t2.1, t2.2]
  have hsymm (z : ℂ) : D2 v z Complex.I 1 = D2 v z 1 Complex.I :=
    (hv.contDiffAt.isSymmSndFDerivAt (by simp)) _ _
  have hDs : D Complex.I 1 = D 1 Complex.I := by
    change D2 v h₂ Complex.I 1 - D2 v h₁ Complex.I 1 = D2 v h₂ 1 Complex.I - D2 v h₁ 1 Complex.I
    rw [hsymm, hsymm]
  obtain ⟨a1, a2, a3⟩ := hessian_from_oblique (b₁ := b.re) (b₂ := b.im) (p := D 1 1)
    (q := D 1 Complex.I) (r := D Complex.I Complex.I) (clm_plane (D 1) b).symm
    (n := D Complex.I b) (by rw [clm_plane (D Complex.I) b, hDs]) rfl
  let N' := N + 2*G
  have hN' : 0 ≤ N' := by positivity
  have hbb : β^2 ≤ b.re^2 + b.im^2 := by nlinarith [sq_nonneg b.re]
  have hbb2 : b.re^2 + b.im^2 ≤ B^2 := by
    have : ‖b‖^2 ≤ B^2 := pow_le_pow_left₀ (norm_nonneg _) hbB 2
    rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at this
  have hbound {p X : ℝ} (h : (b.re^2 + b.im^2) * p = X) (hX : |X| ≤ (2*B + B^2) * N') :
      |p| ≤ (2*B + B^2) * N' / β^2 := by
    rw [le_div_iff₀ (by positivity)]
    calc |p| * β^2 ≤ |p| * (b.re^2 + b.im^2) := mul_le_mul_of_nonneg_left hbb (abs_nonneg _)
      _ = |X| := by rw [← h, abs_mul, abs_of_nonneg (show 0 ≤ b.re^2 + b.im^2 by positivity), mul_comm]
      _ ≤ _ := hX
  have hX {c₁ c₂ c₃ : ℝ} (h1 : |c₁| ≤ B) (h2 : |c₂| ≤ B) (h3 : |c₃| ≤ B^2) :
      |c₁ * D 1 b + c₂ * D Complex.I b + c₃ * (D 1 1 + D Complex.I Complex.I)| ≤ (2*B + B^2) * N' := by
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_mul, abs_mul, abs_mul]
    have := mul_le_mul h1 hm (abs_nonneg _) hB
    have := mul_le_mul h2 hn (abs_nonneg _) hB
    have := mul_le_mul h3 hf (abs_nonneg _) (by positivity)
    simp only [N']; linarith
  have hsq1 : |b.im^2| ≤ B^2 := by rw [abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg b.re]
  have hsq2 : |b.re^2| ≤ B^2 := by rw [abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg b.im]
  have hsq3 : |-(b.re * b.im)| ≤ B^2 := by
    rw [abs_neg, abs_mul, sq]; exact mul_le_mul hbr hbi (abs_nonneg _) hB
  have b1 := hbound a1 (by convert hX hbr (c₂ := -b.im) (by rwa [abs_neg]) hsq1 using 2; ring)
  have b2 := hbound a2 (by convert hX hbi hbr hsq3 using 2; ring)
  have b3 := hbound a3 (by convert hX (c₁ := -b.re) (by rwa [abs_neg]) hbi hsq2 using 2; ring)
  have hfin := second_norm_le D
  rw [hDs] at hfin
  have hN'K : N' ≤ K * (ε * ‖h₂ - h₁‖ + G/s + κ) := by
    have p1 : 0 ≤ ε * ‖h₂ - h₁‖ := by positivity
    have e : K * (ε * ‖h₂ - h₁‖ + G/s + κ) - N' =
        (C₀ * (2*B + 1) + 6*B + 14) * (ε * ‖h₂ - h₁‖) + (C₀ * (16*B) + 6*B) * (G/s) + 14 * (G/s - G) +
          (C₀ * (16*B + 2*B + 1) + 14) * κ := by simp only [K, N', N]; ring
    have : 0 ≤ K * (ε * ‖h₂ - h₁‖ + G/s + κ) - N' := by
      rw [e]
      have q1 : 0 ≤ 14 * (G/s - G) := mul_nonneg (by norm_num) (sub_nonneg.mpr hGs)
      have q2 : 0 ≤ (C₀ * (2*B + 1) + 6*B + 14) * (ε * ‖h₂ - h₁‖) := by positivity
      have q3 : 0 ≤ (C₀ * (16*B) + 6*B) * (G/s) := by positivity
      have q4 : 0 ≤ (C₀ * (16*B + 2*B + 1) + 14) * κ := by positivity
      linarith only [q1, q2, q3, q4]
    linarith only [this]
  have hS : 0 ≤ ε * ‖h₂ - h₁‖ + G/s + κ := by positivity
  calc ‖D‖ ≤ 4 * ((2*B + B^2) * N' / β^2) := by linarith only [hfin, b1, b2, b3]
    _ ≤ 4 * ((2*B + B^2) * (K * (ε * ‖h₂ - h₁‖ + G/s + κ)) / β^2) := by gcongr
    _ = 4 * ((2*B + B^2) * K / β^2) * (ε * ‖h₂ - h₁‖ + G/s + κ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hS

end SteklovLean.Costa.InputFree
