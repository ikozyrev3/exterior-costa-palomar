module

public import SteklovLean.Costa.FlowHeightFirstJet

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter Metric
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 800000

theorem costaHeightQuotient_gradient_bound (u : ℂ → ℝ) (x : ℂ) (r M : ℝ)
    (hr : 0 ≤ r) (hd : ∀ b ∈ closedBall (0:ℂ) r, ContDiffAt ℝ 2 u (x+b))
    (hm : ∀ b ∈ closedBall (0:ℂ) r, ‖fderiv ℝ (fderiv ℝ u) (x+b)‖ ≤ M)
    (a : ℂ) (h : ℝ) (ha : ‖a‖ ≤ r) (hh : ‖a‖ = |h|) (hn : h ≠ 0) :
    ‖fderiv ℝ (h⁻¹ • ((fun y => u (y+a)) - u)) x‖ ≤ M := by
  have hx := hd 0 (mem_closedBall_self hr)
  have hy := hd a (mem_closedBall.mpr (by simpa using ha))
  rw [costaHeightQuotient_first_derivative u x a h
    (by simpa using hx.differentiableAt (by norm_num))
    (hy.differentiableAt (by norm_num))]
  have hdiff (b : ℂ) (hb : b ∈ closedBall (0:ℂ) r) :
      DifferentiableAt ℝ (fun t => fderiv ℝ u (x+t)) b :=
    ((hd b hb).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero |>.comp b
      (differentiableAt_const x |>.add differentiableAt_id)
  have hbound (b : ℂ) (hb : b ∈ closedBall (0:ℂ) r) :
      ‖fderiv ℝ (fun t => fderiv ℝ u (x+t)) b‖ ≤ M := by
    rw [fderiv_comp_add_left]
    exact hm b hb
  have hv := (convex_closedBall (0:ℂ) r).norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    (mem_closedBall_self hr) (show a ∈ closedBall (0:ℂ) r by simpa using ha)
  simp only [add_zero] at hv
  rw [norm_smul, Real.norm_eq_abs, abs_inv, ← hh]
  calc
    ‖a‖⁻¹ * ‖fderiv ℝ u (x+a) - fderiv ℝ u x‖ ≤ ‖a‖⁻¹ * (M * ‖a‖) :=
      mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hv) (inv_nonneg.mpr (norm_nonneg _))
    _ = M := by
      have ha0 : ‖a‖ ≠ 0 := by rw [hh]; exact abs_ne_zero.mpr hn
      field_simp

theorem costaHeightQuotient_gradient_holder (u : ℂ → ℝ) (s : Set ℂ) (r L α : ℝ)
    (hr : 0 ≤ r)
    (hd : ∀ x ∈ s, ∀ b ∈ closedBall (0:ℂ) r, ContDiffAt ℝ 2 u (x+b))
    (hm : ∀ x ∈ s, ∀ y ∈ s, ∀ b ∈ closedBall (0:ℂ) r,
      ‖fderiv ℝ (fderiv ℝ u) (x+b) - fderiv ℝ (fderiv ℝ u) (y+b)‖ ≤
        L * dist x y ^ α)
    (a : ℂ) (h : ℝ) (ha : ‖a‖ ≤ r) (hh : ‖a‖ = |h|) (hn : h ≠ 0) :
    ∀ x ∈ s, ∀ y ∈ s,
      dist (fderiv ℝ (h⁻¹ • ((fun z => u (z+a)) - u)) x)
        (fderiv ℝ (h⁻¹ • ((fun z => u (z+a)) - u)) y) ≤ L * dist x y ^ α := by
  intro x hx y hy
  have hf (z : ℂ) (hz : z ∈ s) (b : ℂ) (hb : b ∈ closedBall (0:ℂ) r) :
      DifferentiableAt ℝ (fun t => fderiv ℝ u (z+t)) b :=
    (((hd z hz b hb).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).comp b
      (differentiableAt_const z |>.add differentiableAt_id)
  let G := fun b : ℂ => fderiv ℝ u (x+b) - fderiv ℝ u (y+b)
  have hg (b : ℂ) (hb : b ∈ closedBall (0:ℂ) r) : DifferentiableAt ℝ G b :=
    (hf x hx b hb).sub (hf y hy b hb)
  have hb (b : ℂ) (hball : b ∈ closedBall (0:ℂ) r) :
      ‖fderiv ℝ G b‖ ≤ L * dist x y ^ α := by
    change ‖fderiv ℝ ((fun t => fderiv ℝ u (x+t)) - (fun t => fderiv ℝ u (y+t))) b‖ ≤ _
    rw [fderiv_sub (hf x hx b hball) (hf y hy b hball),
      fderiv_comp_add_left, fderiv_comp_add_left]
    exact hm x hx y hy b hball
  have hv := (convex_closedBall (0:ℂ) r).norm_image_sub_le_of_norm_fderiv_le hg hb
    (mem_closedBall_self hr) (show a ∈ closedBall (0:ℂ) r by simpa using ha)
  have hq (z : ℂ) (hz : z ∈ s) :=
    costaHeightQuotient_first_derivative u z a h
      (by simpa using (hd z hz 0 (mem_closedBall_self hr)).differentiableAt (by norm_num))
      ((hd z hz a (show a ∈ closedBall (0:ℂ) r by simpa using ha)).differentiableAt (by norm_num))
  rw [hq x hx,hq y hy,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_inv,← hh]
  have he : (fderiv ℝ u (x+a) - fderiv ℝ u x) -
      (fderiv ℝ u (y+a) - fderiv ℝ u y) = G a - G 0 := by simp [G]; abel
  rw [he]
  calc
    ‖a‖⁻¹ * ‖G a - G 0‖ ≤ ‖a‖⁻¹ * ((L * dist x y ^ α) * ‖a‖) :=
      mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hv) (inv_nonneg.mpr (norm_nonneg _))
    _ = L * dist x y ^ α := by
      have ha0 : ‖a‖ ≠ 0 := by rw [hh]; exact abs_ne_zero.mpr hn
      field_simp

end SteklovLean.Costa
