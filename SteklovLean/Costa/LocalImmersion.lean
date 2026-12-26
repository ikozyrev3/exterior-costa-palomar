module

public import Mathlib.LinearAlgebra.CrossProduct
public import SteklovLean.Costa.LocalPrimitive

@[expose] public section

/-!
# The real differential at the saddle

The source and target are explicit: ℂ viewed over ℝ, and Fin 3 → ℝ.
The ambient Euclidean dot and cross products are the standard coordinate ones;
no assertion identifies the Pi sup norm with the Euclidean metric.
-/
noncomputable section
namespace SteklovLean.Costa
open Complex Metric

/-- Real differential obtained from the holomorphic derivative by taking Re. -/
def saddleRealDifferential (z : ℂ) : ℂ →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun j ↦ Complex.reCLM.comp
    ((saddleDifferential z j) • (1 : ℂ →L[ℝ] ℂ))

lemma hasFDerivAt_saddleParametrization {z : ℂ}
    (hz : z ∈ ball omega saddlePrimitiveRadius) :
    HasFDerivAt saddleParametrization (saddleRealDifferential z) z := by
  apply hasFDerivAt_pi.mpr
  intro j
  exact Complex.reCLM.hasFDerivAt.comp z
    (hasDerivAt_saddlePrimitive_coord j hz).complexToReal_fderiv

lemma saddleRealDifferential_omega_apply (w : ℂ) :
    saddleRealDifferential omega w = ![Real.pi * w.re, Real.pi * w.im, 0] := by
  ext j
  fin_cases j <;> simp [saddleRealDifferential, saddleDifferential_omega, Complex.mul_re]


/-- Horizontal coordinate projection with its real continuous linear structure. -/
def horizontalProjection : (Fin 3 → ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj 0) +
    Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.proj 1)

def saddleHorizontalCoordinate (z : ℂ) : ℂ := horizontalProjection (saddleParametrization z)

lemma saddleHorizontalCoordinate_omega : saddleHorizontalCoordinate omega = 0 := by
  simp [saddleHorizontalCoordinate, saddleParametrization_omega]

/-- Multiplication by π, as an actual real linear equivalence. -/
def saddleHorizontalLinearEquiv : ℂ ≃L[ℝ] ℂ :=
  ContinuousLinearEquiv.equivOfInverse
    (Real.pi • (1 : ℂ →L[ℝ] ℂ)) (Real.pi⁻¹ • (1 : ℂ →L[ℝ] ℂ))
    (fun z ↦ by simp [Real.pi_ne_zero])
    (fun z ↦ by simp [Real.pi_ne_zero])

lemma hasFDerivAt_saddleHorizontalCoordinate :
    HasFDerivAt saddleHorizontalCoordinate
      (saddleHorizontalLinearEquiv : ℂ →L[ℝ] ℂ) omega := by
  have h := horizontalProjection.hasFDerivAt.comp omega
    (hasFDerivAt_saddleParametrization (mem_ball_self saddlePrimitiveRadius_pos))
  convert! h using 1
  ext w
  simp [horizontalProjection, saddleHorizontalLinearEquiv,
    saddleRealDifferential_omega_apply, Complex.real_smul]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

lemma contDiffAt_saddleParametrization : ContDiffAt ℝ 1 saddleParametrization omega := by
  apply contDiffAt_pi.mpr
  intro j
  have h : ContDiffAt ℝ 1 (fun z ↦ saddlePrimitive z j) omega :=
    (analyticAt_saddlePrimitive_coord j).contDiffAt.restrict_scalars ℝ
  exact Complex.reCLM.contDiff.contDiffAt.comp omega h

lemma hasStrictFDerivAt_saddleHorizontalCoordinate :
    HasStrictFDerivAt saddleHorizontalCoordinate
      (saddleHorizontalLinearEquiv : ℂ →L[ℝ] ℂ) omega := by
  have h : ContDiffAt ℝ 1 saddleHorizontalCoordinate omega :=
    horizontalProjection.contDiff.contDiffAt.comp omega contDiffAt_saddleParametrization
  exact h.hasStrictFDerivAt' hasFDerivAt_saddleHorizontalCoordinate one_ne_zero

/-- The inverse function theorem supplies an actual local horizontal chart. -/
def saddleHorizontalChart : OpenPartialHomeomorph ℂ ℂ :=
  hasStrictFDerivAt_saddleHorizontalCoordinate.toOpenPartialHomeomorph saddleHorizontalCoordinate

lemma omega_mem_saddleHorizontalChart_source : omega ∈ saddleHorizontalChart.source :=
  hasStrictFDerivAt_saddleHorizontalCoordinate.mem_toOpenPartialHomeomorph_source

lemma saddleHorizontalChart_coe : (saddleHorizontalChart : ℂ → ℂ) = saddleHorizontalCoordinate :=
  hasStrictFDerivAt_saddleHorizontalCoordinate.toOpenPartialHomeomorph_coe


lemma zero_mem_saddleHorizontalChart_target : (0 : ℂ) ∈ saddleHorizontalChart.target := by
  have h := saddleHorizontalChart.map_source omega_mem_saddleHorizontalChart_source
  rw [saddleHorizontalChart_coe, saddleHorizontalCoordinate_omega] at h
  exact h

/-- Height of the local saddle graph over the complex horizontal coordinate. -/
def saddleGraphHeight (q : ℂ) : ℝ := saddleParametrization (saddleHorizontalChart.symm q) 2

lemma saddleHorizontalChart_symm_zero : saddleHorizontalChart.symm 0 = omega := by
  have h := saddleHorizontalChart.left_inv omega_mem_saddleHorizontalChart_source
  rw [saddleHorizontalChart_coe, saddleHorizontalCoordinate_omega] at h
  exact h

lemma saddleGraphHeight_zero : saddleGraphHeight 0 = 0 := by
  simp [saddleGraphHeight, saddleHorizontalChart_symm_zero, saddleParametrization_omega]

lemma saddleParametrization_eq_graph {z : ℂ} (hz : z ∈ saddleHorizontalChart.source) :
    saddleParametrization z =
      ![(saddleHorizontalCoordinate z).re, (saddleHorizontalCoordinate z).im,
        saddleGraphHeight (saddleHorizontalCoordinate z)] := by
  have hi := saddleHorizontalChart.left_inv hz
  rw [saddleHorizontalChart_coe] at hi
  ext j
  fin_cases j
  · simp [saddleHorizontalCoordinate, horizontalProjection]
  · simp [saddleHorizontalCoordinate, horizontalProjection]
  · change saddleParametrization z 2 =
      saddleParametrization (saddleHorizontalChart.symm (saddleHorizontalCoordinate z)) 2
    rw [hi]

end SteklovLean.Costa
