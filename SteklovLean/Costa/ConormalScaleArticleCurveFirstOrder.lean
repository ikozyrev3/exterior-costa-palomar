module

public import SteklovLean.Costa.PhysicalBoundaryScalarCurveFirstOrder
public import SteklovLean.Costa.RobinConormalReplacement
public import SteklovLean.Costa.UniformConormalScaleDerivative

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Bundle
open scoped Topology ContDiff Manifold Bundle NNReal RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- The actual induced conormal scale has a uniformly bounded value and
quadratically small first derivative, including its Hölder modulus, along
the genuine rescaled Costa boundary curve. -/
theorem costaBoundaryConormalScale_article_curve_first_order
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hα : α ≤ 1) :
    ∃ M > 0, ∃ B > 0, ∃ δ > 0, ∀ ε (hε : 0 < ε), ε < δ →
    ∀ y : ℂ, ‖y‖ = 1 →
      ∃ hn : ε < costaBoundaryNormalRadius H,
      let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
      letI := costaPhysicalBoundaryChartedSpace H ε hε hat
      letI := costaPhysicalBoundary_isManifold H ε hε hat
      ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
        (∀ t : ℝ, radius t ∈ Ioo (1 / 2) (3 / 2) ∧
          ε • (radius t • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
          ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
            saddleGraphHeight (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2) ∧
        ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y) ∧
        ∃ hfront : ∀ t : ℝ, costaTorusProjection
          (omega + ((ε / Real.pi : ℝ) : ℂ) *
            saddleRescaledBoundaryArticleCoordinate ε radius y t) ∈
            frontier (costaPhysicalHoleDomain ε),
        let z : ℝ → ℂ := fun t => omega + ((ε / Real.pi : ℝ) : ℂ) *
          saddleRescaledBoundaryArticleCoordinate ε radius y t
        let q := costaPhysicalHoleFrontierCurve ε z hfront
        let b : ℝ → ℝ := fun t => costaBoundaryConormalScale H ε hat (q t)
        (∀ t, |b t| ≤ M) ∧ (∀ t, |deriv b t| ≤ 2*B*ε^2) ∧
          ∀ t u, |deriv b t - deriv b u| ≤ 8*B*ε^2*|t-u|^(α:ℝ) := by
  obtain ⟨A,hA,a,ha,hscale⟩ := costaBoundaryConormalScale_quadratic H
  obtain ⟨B,hB,b,hb,hJ⟩ := costaBoundaryConormalScale_arclength_scaled H
  obtain ⟨c,hc,hcurve⟩ := costaPhysicalBoundary_scalar_firstOrder_article_curve H α hα
  let M := A + 1/Real.pi
  let δ := min a (min b (min c 1))
  refine ⟨M,by dsimp [M]; positivity,B,hB,δ,by dsimp [δ]; positivity,?_⟩
  intro ε hε he y hy
  have hs : ε < a ∧ ε < b ∧ ε < c ∧ ε < 1 := by simpa [δ,lt_min_iff] using he
  obtain ⟨hn,radius,hradius,hspec,hγ,hfront,hgeneral⟩ := hcurve ε hε hs.2.2.1 y hy
  let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
  letI := costaPhysicalBoundaryChartedSpace H ε hε hat
  letI := costaPhysicalBoundary_isManifold H ε hε hat
  obtain ⟨E,hEspec,hEmem,hEsize⟩ := hscale ε hε hs.1 hat α hα
  obtain ⟨J,hJspec,hJbound⟩ := hJ ε hε hs.2.1 hn
  obtain ⟨hJmem,hJsize⟩ := hJbound α hα
  let g : C(CostaPhysicalHoleBoundary ε,ℝ) :=
    ⟨costaBoundaryConormalScale H ε hat, (contMDiff_costaBoundaryConormalScale H ε hε hat).continuous⟩
  let G : C(CostaPhysicalHoleBoundary ε,ℝ) := ε⁻¹ • J
  have hGmem : MemHolder α G := hJmem.smul
  have hGspec (q : CostaPhysicalHoleBoundary ε) :
      costaBoundaryArclengthDerivative H ε hε hn g q = G q := by
    change costaBoundaryArclengthDerivative H ε hε hn (costaBoundaryConormalScale H ε hat) q = ε⁻¹ * J q
    rw [hJspec]
    field_simp [ne_of_gt hε]
  have hGsize : ε * costaScaledHolderSize ε α G ≤ B*ε^2 := by
    dsimp [G]
    rw [costaScaledHolderSize_const_smul ε α J hJmem,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hε)]
    have hid : ε * (ε⁻¹ * costaScaledHolderSize ε α J) = costaScaledHolderSize ε α J := by
      field_simp [ne_of_gt hε]
    rw [hid]
    exact hJsize
  have hEsup : ‖E‖ ≤ A*ε^2 := by
    unfold costaScaledHolderSize at hEsize
    have hh : 0 ≤ ε ^ (α:ℝ) * (nnHolderNorm α E : ℝ) := by positivity
    linarith
  have hs2 : ε^2 ≤ 1 := by nlinarith [sq_nonneg (ε-1)]
  have hsup : ‖g‖ ≤ M := by
    apply (ContinuousMap.norm_le _ (by dsimp [M]; positivity)).2
    intro q
    have hEq := (E.norm_coe_le_norm q).trans hEsup
    rw [hEspec,Real.norm_eq_abs] at hEq
    have hEupper := (abs_le.mp hEq).2
    change ‖costaBoundaryConormalScale H ε hat q‖ ≤ M
    rw [Real.norm_eq_abs,abs_of_pos (costaBoundaryConormalScale_pos H ε hat q)]
    dsimp [M]
    nlinarith only [hEupper,mul_le_mul_of_nonneg_left hs2 hA.le]
  have hg : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ g :=
    contMDiff_costaBoundaryConormalScale H ε hε hat
  have hres := hgeneral g G M (B*ε^2) (by positivity) hg hGspec hGmem hGsize hsup
  refine ⟨hn,radius,hradius,hspec,hγ,hfront,?_⟩
  simpa only [g,ContinuousMap.coe_mk,mul_assoc] using hres

end SteklovLean.Costa
