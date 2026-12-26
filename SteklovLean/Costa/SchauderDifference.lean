module

public import SteklovLean.Costa.SchauderMean

@[expose] public section

/-!
# Differences of the second derivative

At a fixed scale the variation of the second derivative is bounded by a small
multiple of its Hölder seminorm and a multiple of the variation of the
Laplacian. The second derivative is compared with second differences, and the
third differences are estimated by averages.
-/

noncomputable section
namespace SteklovLean.Costa
open Filter Set Topology Metric MeasureTheory InnerProductSpace Laplacian
open scoped ContDiff
set_option maxHeartbeats 1000000

/-- The second difference of a function. -/
def secondDiff (f : ℂ → ℝ) (a b z : ℂ) : ℝ := (f (z+a+b) - f (z+a)) - (f (z+b) - f z)

local notation:max "D2" v:max => fderiv ℝ (fderiv ℝ v)

/-- The third difference of a function of class `C²` is bounded by its supremum
and the supremum of its Laplacian. -/
theorem third_difference_bound : ∃ C : ℝ, 0 < C ∧ ∀ (v : ℂ → ℝ), ContDiff ℝ 2 v →
    ∀ A G : ℝ, (∀ y ∈ closedBall (0:ℂ) 4, |v y| ≤ A) → (∀ y ∈ closedBall (0:ℂ) 4, |Δ v y| ≤ G) →
    ∀ a b h : ℂ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖h‖ ≤ 1 →
      |secondDiff v a b h - secondDiff v a b 0| ≤ C * (A * ‖a‖ * ‖b‖ * ‖h‖ + G) := by
  obtain ⟨C, hC0, hC⟩ := third_difference radialPhi_smooth radialPhi_compact
  let c := ∫ y, radialPhi y
  let B := ∫ y, radialTheta y
  let m := volume.real (closedBall (0:ℂ) 4)
  have hc : 0 < c := radialPhi_integral_pos
  have hB : 0 ≤ B := integral_nonneg radialTheta_nonneg
  have hm : 0 ≤ m := measureReal_nonneg
  refine ⟨c⁻¹ * (C*m + 8*B + 1), by positivity, fun v hv A G hA hG a b h ha hb hh => ?_⟩
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0 (mem_closedBall_self (by norm_num)))
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG 0 (mem_closedBall_self (by norm_num)))
  let I (p : ℂ) : ℝ := ∫ z, radialPhi (z - p) * v z
  have hcv := hv.continuous
  have hint (p : ℂ) : Integrable fun z => radialPhi (z - p) * v z := by
    refine Continuous.integrable_of_hasCompactSupport
      ((radialPhi_smooth.continuous.comp (continuous_id.sub continuous_const)).mul hcv) ?_
    exact (radialPhi_compact.comp_homeomorph (Homeomorph.subRight p)).mul_right
  have hI (p : ℂ) : I p = radialMean v p 1 := by
    have h1 := integral_add_right_eq_self (μ := volume) (fun z => radialPhi (z - p) * v z) p
    change ∫ z, radialPhi (z - p) * v z = _
    rw [← h1, radialMean]
    simp only [add_sub_cancel_right, one_smul, add_comm p]
  have hp {p : ℂ} (hp : ‖p‖ ≤ 3) : |I p - c * v p| ≤ G * B := by
    rw [hI]
    refine radialMean_sub_le hv p fun y hy => hG y ?_
    rw [mem_closedBall_zero_iff]
    rw [mem_closedBall, dist_eq_norm] at hy
    calc ‖y‖ = ‖(y - p) + p‖ := by rw [sub_add_cancel]
      _ ≤ 1 + 3 := (norm_add_le _ _).trans (add_le_add hy hp)
      _ = 4 := by norm_num
  let K (z : ℂ) : ℝ := ((radialPhi (z-(h+a+b)) - radialPhi (z-(h+a))) -
      (radialPhi (z-(h+b)) - radialPhi (z-h))) -
    ((radialPhi (z-(0+a+b)) - radialPhi (z-(0+a))) - (radialPhi (z-(0+b)) - radialPhi (z-0)))
  have s2 (p q : ℂ) : Integrable fun z => radialPhi (z - p) * v z - radialPhi (z - q) * v z :=
    (hint p).sub (hint q)
  have s4 (p q r t : ℂ) : Integrable fun z =>
      (radialPhi (z - p) * v z - radialPhi (z - q) * v z) -
        (radialPhi (z - r) * v z - radialPhi (z - t) * v z) := (s2 p q).sub (s2 r t)
  have hsum : ((I (h+a+b) - I (h+a)) - (I (h+b) - I h)) -
      ((I (0+a+b) - I (0+a)) - (I (0+b) - I 0)) = ∫ z, K z * v z := by
    simp only [I]
    rw [← integral_sub (hint _) (hint _), ← integral_sub (hint _) (hint _),
      ← integral_sub (hint _) (hint _), ← integral_sub (hint _) (hint _),
      ← integral_sub (s2 _ _) (s2 _ _), ← integral_sub (s2 _ _) (s2 _ _),
      ← integral_sub (s4 _ _ _ _) (s4 _ _ _ _)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [K]
    ring
  have hKb (z : ℂ) : |K z| ≤ C * ‖a‖ * ‖b‖ * ‖h‖ := by
    have h1 := hC (-a) (-b) (-h) z
    rw [norm_neg, norm_neg, norm_neg, Real.norm_eq_abs] at h1
    convert h1 using 2
    simp only [K, sub_eq_add_neg, neg_add_rev, neg_zero, add_zero, zero_add]
    ring_nf
  have hK0 {z : ℂ} (hz : z ∉ closedBall (0:ℂ) 4) : K z = 0 := by
    rw [mem_closedBall_zero_iff, not_le] at hz
    have h1 {p : ℂ} (hp : ‖p‖ ≤ 3) : radialPhi (z - p) = 0 := by
      refine radialPhi_zero ?_
      rw [mem_closedBall_zero_iff, not_le]
      linarith [norm_sub_norm_le z p]
    have n1 := norm_add_le h a
    have n2 := norm_add_le (h+a) b
    have n3 := norm_add_le h b
    have n4 := norm_add_le a b
    simp only [K, zero_add]
    rw [h1 (by linarith), h1 (by linarith), h1 (by linarith), h1 (by linarith), h1 (by linarith),
      h1 (by linarith), h1 (by linarith), h1 (by simp)]
    ring
  have hKint : |∫ z, K z * v z| ≤ C * ‖a‖ * ‖b‖ * ‖h‖ * A * m := by
    have h1 : ∫ z, K z * v z = ∫ z in closedBall (0:ℂ) 4, K z * v z := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
      rw [hK0 hz, zero_mul]
    rw [h1, ← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const (isCompact_closedBall _ _).measure_lt_top
      fun z hz => ?_
    rw [norm_mul]
    exact mul_le_mul (hKb z) (hA z hz) (norm_nonneg _) (by positivity)
  have n1 := norm_add_le h a
  have n2 := norm_add_le (h+a) b
  have n3 := norm_add_le h b
  have n4 := norm_add_le a b
  have e1 := abs_le.mp (hp (p := h+a+b) (by linarith))
  have e2 := abs_le.mp (hp (p := h+a) (by linarith))
  have e3 := abs_le.mp (hp (p := h+b) (by linarith))
  have e4 := abs_le.mp (hp (p := h) (by linarith))
  have e5 := abs_le.mp (hp (p := 0+a+b) (by rw [zero_add]; linarith))
  have e6 := abs_le.mp (hp (p := 0+a) (by rw [zero_add]; linarith))
  have e7 := abs_le.mp (hp (p := 0+b) (by rw [zero_add]; linarith))
  have e8 := abs_le.mp (hp (p := 0) (by simp))
  rw [← hsum] at hKint
  have e9 := abs_le.mp hKint
  have hfin : |c * (secondDiff v a b h - secondDiff v a b 0)| ≤
      C * ‖a‖ * ‖b‖ * ‖h‖ * A * m + 8 * (G * B) := by
    rw [abs_le, secondDiff, secondDiff]
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, e5.1, e5.2, e6.1,
      e6.2, e7.1, e7.2, e8.1, e8.2, e9.1, e9.2]
  rw [abs_mul, abs_of_pos hc] at hfin
  rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
  refine hfin.trans ?_
  have p1 : 0 ≤ A * ‖a‖ * ‖b‖ * ‖h‖ := by positivity
  nlinarith [mul_nonneg hC0 hm, mul_nonneg (mul_nonneg hC0 hm) hG0, mul_nonneg hB p1,
    mul_nonneg hG0 hB]

/-- The second difference is close to the second derivative. -/
theorem secondDiff_sub_le {v : ℂ → ℝ} (hv : ContDiff ℝ 2 v) (p a b : ℂ) {κ : ℝ}
    (hκ : ∀ y ∈ closedBall p (‖a‖+‖b‖), ‖D2 v y - D2 v p‖ ≤ κ) :
    |secondDiff v a b p - D2 v p b a| ≤ κ * ‖a‖ * ‖b‖ := by
  have hd1 := hv.differentiable (by simp)
  have hd2 : Differentiable ℝ (fderiv ℝ v) :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h1 (z : ℂ) (hz : z ∈ closedBall p ‖a‖) :
      ‖fderiv ℝ v (z+b) - fderiv ℝ v z - D2 v p b‖ ≤ κ * ‖b‖ := by
    have h2 := (convex_closedBall p (‖a‖+‖b‖)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (𝕜 := ℝ) (f := fun w => fderiv ℝ v w - D2 v p w) (f' := fun w => D2 v w - D2 v p)
      (x := z) (y := z+b) (C := κ)
      (fun w _ => ((hd2 w).hasFDerivAt.sub (D2 v p).hasFDerivAt).hasFDerivWithinAt)
      hκ (closedBall_subset_closedBall (by linarith [norm_nonneg b]) hz) (by
        rw [mem_closedBall, dist_eq_norm] at hz ⊢
        rw [add_sub_right_comm]
        exact (norm_add_le _ _).trans (by linarith))
    rw [add_sub_cancel_left] at h2
    convert h2 using 2
    simp only [map_add]
    abel
  have h3 := (convex_closedBall p ‖a‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (𝕜 := ℝ) (f := fun w => v (w+b) - v w - D2 v p b w)
    (f' := fun w => fderiv ℝ v (w+b) - fderiv ℝ v w - D2 v p b) (x := p) (y := p+a) (C := κ * ‖b‖)
    (fun w _ => (((hasFDerivAt_comp_add_right b).mpr (hd1 (w+b)).hasFDerivAt).sub
      (hd1 w).hasFDerivAt |>.sub (D2 v p b).hasFDerivAt).hasFDerivWithinAt)
    h1 (mem_closedBall_self (norm_nonneg _)) (by simp)
  rw [add_sub_cancel_left, Real.norm_eq_abs] at h3
  calc |secondDiff v a b p - D2 v p b a| = |v (p+a+b) - v (p+a) - D2 v p b (p+a) -
        (v (p+b) - v p - D2 v p b p)| := by
        congr 1; rw [secondDiff, map_add]; ring
    _ ≤ κ * ‖b‖ * ‖a‖ := h3
    _ = κ * ‖a‖ * ‖b‖ := by ring

/-- A function minus its quadratic Taylor polynomial at the origin. -/
theorem taylor_remainder {v : ℂ → ℝ} (hv : ContDiff ℝ 2 v) {ε : ℝ}
    (hε : ∀ y ∈ closedBall (0:ℂ) 4, ‖D2 v y - D2 v 0‖ ≤ ε) :
    ∃ w : ℂ → ℝ, ContDiff ℝ 2 w ∧ (∀ y ∈ closedBall (0:ℂ) 4, |w y| ≤ 16 * ε) ∧
      (∀ y, Δ w y = Δ v y - Δ v 0) ∧
      ∀ a b h, secondDiff w a b h - secondDiff w a b 0 =
        secondDiff v a b h - secondDiff v a b 0 := by
  let B := D2 v 0
  let q (y : ℂ) : ℝ := v 0 + fderiv ℝ v 0 y + 1/2 * B y y
  have hsymm (x y : ℂ) : B x y = B y x :=
    (hv.contDiffAt.isSymmSndFDerivAt (by simp)) x y
  have hd1 := hv.differentiable (by simp)
  have hd2 : Differentiable ℝ (fderiv ℝ v) :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hq (y : ℂ) : HasFDerivAt q (fderiv ℝ v 0 + B y) y := by
    have h1 : HasFDerivAt (fun y => B y y) (2 • B y) y := by
      have h2 := B.hasFDerivAt (x := y) |>.clm_apply (hasFDerivAt_id y)
      refine h2.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
      simp [hsymm w y, two_mul]
    refine (((fderiv ℝ v 0).hasFDerivAt.const_add (v 0)).add (h1.const_mul (1/2))).congr_fderiv
      (ContinuousLinearMap.ext fun w => ?_)
    simp
  have hqc : ContDiff ℝ 2 q := by
    refine (contDiff_const.add (fderiv ℝ v 0).contDiff).add (contDiff_const.mul ?_)
    exact B.contDiff.clm_apply contDiff_id
  have hq1 : fderiv ℝ q = fun y => fderiv ℝ v 0 + B y := funext fun y => (hq y).fderiv
  have hq2 (y : ℂ) : D2 q y = B := by
    rw [hq1]
    exact (B.hasFDerivAt.const_add _).fderiv
  let w := fun y => v y - q y
  have hw (y : ℂ) : HasFDerivAt w (fderiv ℝ v y - (fderiv ℝ v 0 + B y)) y :=
    (hd1 y).hasFDerivAt.sub (hq y)
  have hw1 : fderiv ℝ w = fun y => fderiv ℝ v y - (fderiv ℝ v 0 + B y) :=
    funext fun y => (hw y).fderiv
  have hw2 (y : ℂ) : HasFDerivAt (fun y => fderiv ℝ v y - (fderiv ℝ v 0 + B y)) (D2 v y - B) y :=
    (hd2 y).hasFDerivAt.sub (B.hasFDerivAt.const_add _)
  have hε0 : 0 ≤ ε := (norm_nonneg (D2 v 0 - D2 v 0)).trans (hε 0 (mem_closedBall_self (by norm_num)))
  have h0 : (0:ℂ) ∈ closedBall (0:ℂ) 4 := mem_closedBall_self (by norm_num)
  have hg (y : ℂ) (hy : y ∈ closedBall (0:ℂ) 4) :
      ‖fderiv ℝ v y - (fderiv ℝ v 0 + B y)‖ ≤ ε * 4 := by
    have h1 := (convex_closedBall (0:ℂ) 4).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
      (fun y _ => (hw2 y).hasFDerivWithinAt) hε h0 hy
    simp only [map_zero, add_zero, sub_self, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) hε0)
  refine ⟨w, hv.sub hqc, fun y hy => ?_, fun y => ?_, fun a b h => ?_⟩
  · have h1 := (convex_closedBall (0:ℂ) 4).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
      (fun y _ => (hw y).hasFDerivWithinAt) hg h0 hy
    have h2 : w 0 = 0 := by simp [w, q]
    rw [h2, sub_zero, sub_zero, Real.norm_eq_abs] at h1
    have := mem_closedBall_zero_iff.mp hy
    nlinarith
  · have h1 : D2 w y = D2 v y - B := by
      rw [hw1]; exact (hw2 y).fderiv
    rw [laplacian_eq_fderiv_two, laplacian_eq_fderiv_two, laplacian_eq_fderiv_two]
    change D2 w y 1 1 + D2 w y Complex.I Complex.I = _
    rw [h1]
    simp only [_root_.sub_apply, B]
    ring
  · have h1 (z : ℂ) : secondDiff q a b z = B b a := by
      simp only [secondDiff, q, map_add, _root_.add_apply]
      linear_combination (1/2) * hsymm a b + (1/2) * hsymm z b - (1/2) * hsymm z b
    have h2 (z : ℂ) : secondDiff w a b z = secondDiff v a b z - secondDiff q a b z := by
      simp only [secondDiff, w]; ring
    rw [h2, h2, h1, h1]; ring

/-- **The variation of the second derivative at a fixed scale.** -/
theorem hessian_variation : ∃ C : ℝ, 0 < C ∧ ∀ (v : ℂ → ℝ), ContDiff ℝ 2 v →
    ∀ ε G κ s : ℝ, 0 < s → s ≤ 1 →
      (∀ y ∈ closedBall (0:ℂ) 4, ‖D2 v y - D2 v 0‖ ≤ ε) →
      (∀ y ∈ closedBall (0:ℂ) 4, |Δ v y - Δ v 0| ≤ G) →
      ∀ h : ℂ, ‖h‖ ≤ 1 → (∀ y ∈ closedBall (0:ℂ) (2*s), ‖D2 v y - D2 v 0‖ ≤ κ) →
        (∀ y ∈ closedBall h (2*s), ‖D2 v y - D2 v h‖ ≤ κ) →
        ‖D2 v h - D2 v 0‖ ≤ C * (ε * ‖h‖ + G / s^2) + 2 * κ := by
  obtain ⟨C, hC, H⟩ := third_difference_bound
  refine ⟨16*C, by positivity, fun v hv ε G κ s hs hs1 hε hG h hh h1 h2 => ?_⟩
  obtain ⟨w, hw, hwA, hwG, hwd⟩ := taylor_remainder hv hε
  have hε0 : 0 ≤ ε := (norm_nonneg (D2 v 0 - D2 v 0)).trans (hε 0 (mem_closedBall_self (by norm_num)))
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG 0 (mem_closedBall_self (by norm_num)))
  have hκ0 : 0 ≤ κ := (norm_nonneg (D2 v 0 - D2 v 0)).trans (h1 0 (mem_closedBall_self (by linarith)))
  have hs2 : 0 < s^2 := by positivity
  let K := 16*C * (ε * ‖h‖ + G / s^2) + 2 * κ
  have hK : 0 ≤ K := by positivity
  have hunit (b a : ℂ) (hb : ‖b‖ = 1) (ha : ‖a‖ = 1) : |(D2 v h - D2 v 0) b a| ≤ K := by
    have na : ‖s • a‖ = s := by rw [norm_smul, ha, mul_one, Real.norm_of_nonneg hs.le]
    have nb : ‖s • b‖ = s := by rw [norm_smul, hb, mul_one, Real.norm_of_nonneg hs.le]
    have e : ‖s • a‖ + ‖s • b‖ = 2*s := by rw [na, nb]; ring
    have t1 := secondDiff_sub_le hv 0 (s • a) (s • b) (κ := κ) (by rw [e]; exact h1)
    have t2 := secondDiff_sub_le hv h (s • a) (s • b) (κ := κ) (by rw [e]; exact h2)
    have t3 := H w hw (16*ε) G hwA (fun y hy => by rw [hwG]; exact hG y hy) (s • a) (s • b) h
      (na.trans_le hs1) (nb.trans_le hs1) hh
    rw [hwd] at t3
    rw [na, nb] at t1 t2 t3
    have e2 (p : ℂ) : D2 v p (s • b) (s • a) = s^2 * D2 v p b a := by
      simp only [map_smul, _root_.smul_apply, smul_eq_mul]; ring
    rw [e2] at t1 t2
    have t1' := abs_le.mp t1
    have t2' := abs_le.mp t2
    have t3' := abs_le.mp t3
    have h3 : s^2 * |(D2 v h - D2 v 0) b a| ≤
        C * (16*ε*s*s*‖h‖ + G) + 2 * (κ*s*s) := by
      rw [← abs_of_pos hs2, ← abs_mul, _root_.sub_apply, _root_.sub_apply, abs_le]
      constructor <;> linarith [t1'.1, t1'.2, t2'.1, t2'.2, t3'.1, t3'.2]
    have h4 : C * (16*ε*s*s*‖h‖ + G) + 2 * (κ*s*s) ≤ s^2 * K := by
      have h5 : s^2 * K = C * (16*ε*s*s*‖h‖ + 16*G) + 2 * (κ*s*s) := by
        simp only [K]; field_simp
      rw [h5]
      nlinarith [mul_nonneg hC.le hG0]
    exact le_of_mul_le_mul_left (h3.trans h4) hs2
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hK fun b hb => ?_
  exact ContinuousLinearMap.opNorm_le_of_unit_norm hK fun a ha => hunit b a hb ha

/-- Interpolation for the second derivative. -/
theorem hessian_interpolation {v : ℂ → ℝ} (hv : ContDiff ℝ 2 v) {A κ s : ℝ} (hs : 0 < s)
    (hA : ∀ y ∈ closedBall (0:ℂ) (2*s), |v y| ≤ A)
    (hκ : ∀ y ∈ closedBall (0:ℂ) (2*s), ‖D2 v y - D2 v 0‖ ≤ κ) :
    ‖D2 v 0‖ ≤ 4 * A / s^2 + κ := by
  have h0 : (0:ℂ) ∈ closedBall (0:ℂ) (2*s) := mem_closedBall_self (by linarith)
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0 h0)
  have hκ0 : 0 ≤ κ := (norm_nonneg (D2 v 0 - D2 v 0)).trans (hκ 0 h0)
  have hs2 : 0 < s^2 := by positivity
  have hK : 0 ≤ 4 * A / s^2 + κ := by positivity
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hK fun b hb => ?_
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hK fun a ha => ?_
  have na : ‖s • a‖ = s := by rw [norm_smul, ha, mul_one, Real.norm_of_nonneg hs.le]
  have nb : ‖s • b‖ = s := by rw [norm_smul, hb, mul_one, Real.norm_of_nonneg hs.le]
  have e : ‖s • a‖ + ‖s • b‖ = 2*s := by rw [na, nb]; ring
  have t1 := abs_le.mp (secondDiff_sub_le hv 0 (s • a) (s • b) (κ := κ) (by rw [e]; exact hκ))
  have e2 : D2 v 0 (s • b) (s • a) = s^2 * D2 v 0 b a := by
    simp only [map_smul, _root_.smul_apply, smul_eq_mul]; ring
  rw [e2, na, nb, secondDiff, zero_add, zero_add] at t1
  have m1 := abs_le.mp (hA (s • a + s • b) (mem_closedBall_zero_iff.mpr
    ((norm_add_le _ _).trans e.le)))
  have m2 := abs_le.mp (hA (s • a) (mem_closedBall_zero_iff.mpr (by rw [na]; linarith)))
  have m3 := abs_le.mp (hA (s • b) (mem_closedBall_zero_iff.mpr (by rw [nb]; linarith)))
  have m4 := abs_le.mp (hA 0 h0)
  have h3 : s^2 * |D2 v 0 b a| ≤ 4 * A + κ*s*s := by
    rw [← abs_of_pos hs2, ← abs_mul, abs_le]
    constructor <;> linarith [t1.1, t1.2, m1.1, m1.2, m2.1, m2.2, m3.1, m3.2, m4.1, m4.2]
  have h5 : s^2 * (4 * A / s^2 + κ) = 4*A + κ*s*s := by field_simp
  exact le_of_mul_le_mul_left (h3.trans_eq h5.symm) hs2

/-- Interpolation for the first derivative. -/
theorem gradient_interpolation {v : ℂ → ℝ} (hv : ContDiff ℝ 2 v) {A K s : ℝ} (hs : 0 < s)
    (hA : ∀ y ∈ closedBall (0:ℂ) s, |v y| ≤ A)
    (hK : ∀ y ∈ closedBall (0:ℂ) s, ‖D2 v y‖ ≤ K) :
    ‖fderiv ℝ v 0‖ ≤ 2 * A / s + K * s := by
  have h0 : (0:ℂ) ∈ closedBall (0:ℂ) s := mem_closedBall_self hs.le
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0 h0)
  have hK0 : 0 ≤ K := (norm_nonneg (D2 v 0)).trans (hK 0 h0)
  have hd1 := hv.differentiable (by simp)
  have hd2 : Differentiable ℝ (fderiv ℝ v) :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hg (y : ℂ) (hy : y ∈ closedBall (0:ℂ) s) : ‖fderiv ℝ v y - fderiv ℝ v 0‖ ≤ K * s := by
    have h1 := (convex_closedBall (0:ℂ) s).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
      (fun y _ => (hd2 y).hasFDerivAt.hasFDerivWithinAt) hK h0 hy
    rw [sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) hK0)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun a ha => ?_
  have na : ‖s • a‖ = s := by rw [norm_smul, ha, mul_one, Real.norm_of_nonneg hs.le]
  have hy : s • a ∈ closedBall (0:ℂ) s := mem_closedBall_zero_iff.mpr na.le
  have h1 := (convex_closedBall (0:ℂ) s).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
    (f := fun y => v y - fderiv ℝ v 0 y) (f' := fun y => fderiv ℝ v y - fderiv ℝ v 0)
    (fun y _ => ((hd1 y).hasFDerivAt.sub (fderiv ℝ v 0).hasFDerivAt).hasFDerivWithinAt) hg h0 hy
  rw [sub_zero, na, map_zero, sub_zero, map_smul, smul_eq_mul, Real.norm_eq_abs] at h1
  have m0 := abs_le.mp (hA 0 h0)
  have m1 := abs_le.mp (hA _ hy)
  have t := abs_le.mp h1
  have h3 : s * |fderiv ℝ v 0 a| ≤ 2*A + K*s*s := by
    rw [← abs_of_pos hs, ← abs_mul, abs_of_pos hs, abs_le]
    constructor <;> linarith [t.1, t.2, m0.1, m0.2, m1.1, m1.2]
  have h5 : s * (2 * A / s + K * s) = 2*A + K*s*s := by field_simp
  exact le_of_mul_le_mul_left (h3.trans_eq h5.symm) hs

end SteklovLean.Costa
