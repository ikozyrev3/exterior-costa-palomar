module

public import SteklovLean.Costa.FlowHeightFlatHolder

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric Set
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1500000
local instance localInstance_f01aa207_1 : NormedAddCommGroup (CostaGTPlane →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance localInstance_f01aa207_2 : NormedSpace ℝ (CostaGTPlane →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance localInstance_f01aa207_3 : NormedAddCommGroup (CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance localInstance_f01aa207_4 : NormedSpace ℝ (CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

theorem costaPlaneLinear_norm_two_directions {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : CostaGTPlane →L[ℝ] E) (r M : ℝ) (hr : r ≠ 0) (hM : 0 ≤ M)
    (h1 : ‖T (r⁻¹ • (1,0))‖ ≤ M) (h2 : ‖T (r⁻¹ • (0,1))‖ ≤ M) :
    ‖T‖ ≤ 2*|r| *M := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hv : v = (r*v.1) • (r⁻¹ • ((1,0):CostaGTPlane)) +
      (r*v.2) • (r⁻¹ • ((0,1):CostaGTPlane)) := by
    ext <;> simp [smul_eq_mul] <;> field_simp
  conv_lhs => rw [hv]
  rw [map_add]
  calc
    ‖T ((r*v.1) • (r⁻¹ • (1,0))) + T ((r*v.2) • (r⁻¹ • (0,1)))‖ =
        ‖(r*v.1) • T (r⁻¹ • (1,0)) + (r*v.2) • T (r⁻¹ • (0,1))‖ := by
      simp only [map_smul]
    _ ≤ |r*v.1| *‖T (r⁻¹ • (1,0))‖ + |r*v.2| *‖T (r⁻¹ • (0,1))‖ := by
      simpa only [norm_smul,Real.norm_eq_abs] using norm_add_le
        ((r*v.1) • T (r⁻¹ • (1,0))) ((r*v.2) • T (r⁻¹ • (0,1)))
    _ ≤ (|r| *‖v‖)*M + (|r| *‖v‖)*M := by
      rw [abs_mul,abs_mul]
      have hv1 : |v.1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_fst_le v
      have hv2 : |v.2| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_snd_le v
      exact add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left hv1 (abs_nonneg r)) h1 (norm_nonneg _) (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_left hv2 (abs_nonneg r)) h2 (norm_nonneg _) (by positivity))
    _ = (2*|r| *M)*‖v‖ := by ring

theorem costaPlaneField_derivative_holder (H : CostaGTPlane → CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℝ)
    (S : Set CostaGTPlane) (r : ℝ) (hr : r ≠ 0) (α C : ℝ≥0)
    (hH : ∀ x ∈ S, DifferentiableAt ℝ H x)
    (h1 : HolderOnWith C α (fderiv ℝ (fun y => H y (r⁻¹ • (1,0)))) S)
    (h2 : HolderOnWith C α (fderiv ℝ (fun y => H y (r⁻¹ • (0,1)))) S) :
    HolderOnWith (Real.toNNReal (2*|r| *(C:ℝ))) α (fderiv ℝ H) S := by
  let : SeminormedAddCommGroup (CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℝ) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  let : PseudoMetricSpace (CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℝ) :=
    SeminormedAddCommGroup.toPseudoMetricSpace
  let : SeminormedAddCommGroup (CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℝ) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  let : PseudoMetricSpace (CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℝ) :=
    SeminormedAddCommGroup.toPseudoMetricSpace
  apply costaHolderOnWith_of_dist_bound
  intro x hx y hy
  let V1 : CostaGTPlane := r⁻¹ • (1,0)
  let V2 : CostaGTPlane := r⁻¹ • (0,1)
  let K := (C:ℝ)*dist x y ^ (α:ℝ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hd (z : CostaGTPlane) (hz : z ∈ S) (V : CostaGTPlane) :
      fderiv ℝ (fun y => H y V) z = (fderiv ℝ H z).flip V := by
    rw [fderiv_clm_apply (hH z hz) (differentiableAt_const V)]
    simp
  have hq1 : ‖fderiv ℝ (fun z => H z V1) x - fderiv ℝ (fun z => H z V1) y‖ ≤ K := by
    have hh := h1.dist_le hx hy
    have hdist (a b : CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℝ) :
        dist a b = ‖a-b‖ := by exact dist_eq_norm a b
    rw [hdist] at hh
    exact hh
  have hq2 : ‖fderiv ℝ (fun z => H z V2) x - fderiv ℝ (fun z => H z V2) y‖ ≤ K := by
    have hh := h2.dist_le hx hy
    have hdist (a b : CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℝ) :
        dist a b = ‖a-b‖ := by exact dist_eq_norm a b
    rw [hdist] at hh
    exact hh
  rw [hd x hx V1,hd y hy V1] at hq1
  rw [hd x hx V2,hd y hy V2] at hq2
  let A := fderiv ℝ H x - fderiv ℝ H y
  have hA : ‖A‖ ≤ 2*|r| *K := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro b
    have hb1 : ‖A b V1‖ ≤ K*‖b‖ := by
      have hh := ((fderiv ℝ H x).flip V1 - (fderiv ℝ H y).flip V1).le_opNorm b
      have he : ((fderiv ℝ H x).flip V1 - (fderiv ℝ H y).flip V1) b = A b V1 := by simp [A]
      rw [he] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right hq1 (norm_nonneg _))
    have hb2 : ‖A b V2‖ ≤ K*‖b‖ := by
      have hh := ((fderiv ℝ H x).flip V2 - (fderiv ℝ H y).flip V2).le_opNorm b
      have he : ((fderiv ℝ H x).flip V2 - (fderiv ℝ H y).flip V2) b = A b V2 := by simp [A]
      rw [he] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right hq2 (norm_nonneg _))
    have h := costaPlaneLinear_norm_two_directions (A b) r (K*‖b‖) hr
      (mul_nonneg hK (norm_nonneg _)) hb1 hb2
    convert h using 1; ring

  have hdist (a b : CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℝ) :
      dist a b = ‖a-b‖ := by exact dist_eq_norm a b
  rw [hdist]
  dsimp [A,K] at hA
  convert hA using 1; ring


end SteklovLean.Costa
