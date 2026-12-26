module

public import SteklovLean.Costa.FlatOutwardConormal

@[expose] public section

/-! The induced Costa metric unit conormal and its normal derivative scaling. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Set Manifold Bundle
open scoped Topology ContDiff Manifold Bundle

set_option backward.isDefEq.respectTransparency false in
lemma costaIntrinsic_inner_eq_flat (q : costaRegularTorusOpen) (v w : ℂ) :
    let := costaIntrinsicRiemannianBundle
    inner ℝ (show TangentSpace 𝓘(ℝ, ℂ) q from v)
      (show TangentSpace 𝓘(ℝ, ℂ) q from w) = costaConformalMetricFactor q * inner ℝ v w := by
  let := costaIntrinsicRiemannianBundle
  change inner ℝ (show TangentSpace 𝓘(ℝ, ℂ) q from v)
    (show TangentSpace 𝓘(ℝ, ℂ) q from w) = costaConformalMetricFactor q * inner ℝ v w
  have hm := pullbackInner_costaTorus q v w
  change inner ℝ (show TangentSpace 𝓘(ℝ, ℂ) q from v)
    (show TangentSpace 𝓘(ℝ, ℂ) q from w) =
      costaConformalMetricFactor q * (v.re * w.re + v.im * w.im) at hm
  rw [hm]
  congr 1
  simp [Complex.inner, Complex.mul_re, mul_comm]

def costaBoundaryConormalScale
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hερ : ε < costaBoundaryAtlasRadius hHM) (q : CostaPhysicalHoleBoundary ε) : ℝ :=
  (Real.sqrt (costaConformalMetricFactor (costaPhysicalBoundaryToRegular hHM ε hερ q)))⁻¹

lemma costaBoundaryConormalScale_pos
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hερ : ε < costaBoundaryAtlasRadius hHM) (q : CostaPhysicalHoleBoundary ε) :
    0 < costaBoundaryConormalScale hHM ε hερ q :=
  inv_pos.mpr (Real.sqrt_pos.mpr (costaConformalMetricFactor_pos _))

def costaBoundaryMUnitConormal
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hερ : ε < costaBoundaryAtlasRadius hHM) (q : CostaPhysicalHoleBoundary ε) :
    TangentSpace 𝓘(ℝ, ℂ) (costaPhysicalBoundaryToRegular hHM ε hερ q) :=
  costaBoundaryConormalScale hHM ε hερ q •
    (show TangentSpace 𝓘(ℝ, ℂ) (costaPhysicalBoundaryToRegular hHM ε hερ q) from
      costaBoundaryFlatOutwardNormal ε q)


end SteklovLean.Costa
