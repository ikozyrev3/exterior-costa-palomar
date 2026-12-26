module

public import SteklovLean.Costa.ConormalScaleTangentFirstOrder
public import SteklovLean.Costa.ScaledBoundaryActualDerivative

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold
open scoped Topology ContDiff Manifold NNReal RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- The true induced conormal scale has quadratic deviation and first-order
scaled Hölder bounds in every tangent chart of the same actual article curve. -/
theorem costaBoundaryConormalScale_tangent_scaled_first_order
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ L > 0, ∃ δ > 0, ∀ ε (hε : 0 < ε), ε < δ → ∀ y : ℂ, ‖y‖ = 1 →
      ∃ hn : ε < costaBoundaryNormalRadius H,
      let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
      letI := costaPhysicalBoundaryChartedSpace H ε hε hat
      letI := costaPhysicalBoundary_isManifold H ε hε hat
      ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
      (∀ t : ℝ, radius t ∈ Ioo (1/2) (3/2) ∧
        ε • (radius t • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
        ‖ε • (radius t • saddleUnitCircleDirection y t)‖^2 +
          saddleGraphHeight (ε • (radius t • saddleUnitCircleDirection y t))^2 = ε^2) ∧
      ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y) ∧
      ∃ hfront : ∀ t : ℝ, costaTorusProjection
        (omega + ((ε / Real.pi : ℝ) : ℂ) *
          saddleRescaledBoundaryArticleCoordinate ε radius y t) ∈
          frontier (costaPhysicalHoleDomain ε),
      (∀ r' : ℝ → ℝ, (∀ t : ℝ, r' t ∈ Ioo (1/2) (3/2) ∧
        ε • (r' t • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
        ‖ε • (r' t • saddleUnitCircleDirection y t)‖^2 +
          saddleGraphHeight (ε • (r' t • saddleUnitCircleDirection y t))^2 = ε^2) → r' = radius) ∧
      let γ := saddleRescaledBoundaryArticleCoordinate ε radius y
      let z : ℝ → ℂ := fun t => omega + ((ε / Real.pi : ℝ) : ℂ) * γ t
      let q := costaPhysicalHoleFrontierCurve ε z hfront
      let b : ℝ → ℝ := fun t => costaBoundaryConormalScale H ε hat (q t) - 1/Real.pi
      ∀ (t₀ : ℝ) (c : CostaBoundaryProjectionFlatteningChart γ t₀)
        (ρ : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1/8),
      let f := costaGTScaledRobinBoundaryData ρ (fun x => b (c.parameterChart.symm x))
      ContDiffOn ℝ 1 f costaGTBoundaryIntervalInterior ∧
      ContinuousOn f costaGTBoundaryInterval ∧ ContinuousOn (deriv f) costaGTBoundaryInterval ∧
      (∀ x ∈ costaGTBoundaryInterval, ‖f x‖ ≤ L*ε^2) ∧
      (∀ x ∈ costaGTBoundaryInterval, ‖deriv f x‖ ≤ 4*ρ*(L*ε^2)) ∧
      HolderOnWith (Real.toNNReal ρ *
        (Real.toNNReal (152*(L*ε^2)) * (Real.toNNReal ρ)^(α:ℝ))) α
        (deriv f) costaGTBoundaryInterval ∧
      (∀ x ∈ costaGTBoundaryInterval,
        deriv f x = ρ * deriv (fun x => b (c.parameterChart.symm x)) (ρ*x)) ∧
      (∀ x ∈ costaGTBoundaryInterval, HasDerivAt f (deriv f x) x) := by
  obtain ⟨A,hA,a,ha,hscale⟩ := costaBoundaryConormalScale_quadratic H
  obtain ⟨M,hM,B,hB,d,hd,htangent⟩ := costaBoundaryConormalScale_article_tangent_first_order H α hα1
  let L := A+2*B
  let δ := min a d
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨L,hL,δ,lt_min ha hd,?_⟩
  intro ε hε he y hy
  obtain ⟨hn,radius,hradius,hspec,hcurve,hfront,hunique,hflat⟩ :=
    htangent ε hε (he.trans_le (min_le_right _ _)) y hy
  let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
  letI := costaPhysicalBoundaryChartedSpace H ε hε hat
  letI := costaPhysicalBoundary_isManifold H ε hε hat
  obtain ⟨E,hEspec,hEmem,hEsize⟩ := hscale ε hε (he.trans_le (min_le_left _ _)) hat α hα1
  have hEsup : ‖E‖ ≤ A*ε^2 := by
    unfold costaScaledHolderSize at hEsize
    have hh : 0 ≤ ε^(α:ℝ) * (nnHolderNorm α E : ℝ) := by positivity
    linarith
  refine ⟨hn,radius,hradius,hspec,hcurve,hfront,hunique,?_⟩
  intro γ z q b t₀ c ρ hρ hρle f
  let b0 : ℝ → ℝ := fun t => costaBoundaryConormalScale H ε hat (q t)
  let bd : ℝ → ℝ := fun t => b0 t - 1/Real.pi
  let Z : ℝ := L*ε^2
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hA' : A*ε^2 ≤ Z := by dsimp [Z,L]; nlinarith [sq_nonneg ε]
  have hB' : B*ε^2 ≤ Z := by dsimp [Z,L]; nlinarith [sq_nonneg ε]
  have hchart : ContDiffOn ℝ 1 (fun x => bd (c.parameterChart.symm x)) c.parameterChart.target := by
    change ContDiffOn ℝ 1 (fun x => b0 (c.parameterChart.symm x) - 1/Real.pi) c.parameterChart.target
    exact (hflat t₀ c).1.sub contDiffOn_const
  have hval : ∀ x ∈ costaGTBoundaryInterval, |bd (c.parameterChart.symm x)| ≤ Z := by
    intro x hx
    have hh := (E.norm_coe_le_norm (q (c.parameterChart.symm x))).trans hEsup
    rw [hEspec,Real.norm_eq_abs] at hh
    exact hh.trans hA'
  have hderivEq : deriv (fun x => bd (c.parameterChart.symm x)) =
      deriv (fun x => b0 (c.parameterChart.symm x)) := by
    funext x
    change deriv (fun x => b0 (c.parameterChart.symm x) - 1/Real.pi) x = _
    rw [deriv_sub_const]
  have hderiv : ∀ x ∈ costaGTBoundaryInterval,
      |deriv (fun x => bd (c.parameterChart.symm x)) x| ≤ 4*Z := by
    intro x hx
    rw [hderivEq]
    exact ((hflat t₀ c).2.2.1 x hx).trans (mul_le_mul_of_nonneg_left hB' (by norm_num))
  have hholder : HolderOnWith (Real.toNNReal (152*Z)) α
      (deriv (fun x => bd (c.parameterChart.symm x))) costaGTBoundaryInterval := by
    rw [hderivEq]
    apply (hflat t₀ c).2.2.2.mono_const
    apply Real.toNNReal_le_toNNReal
    dsimp [Z,L]
    nlinarith [sq_nonneg ε]
  have hresult := costaGTScaledRobinBoundaryData_chart_adapter α hα ρ Z hρ hρle hZ
    γ t₀ c bd hchart hval hderiv hholder
  have hZ' : 0 ≤ L*ε^2 := by positivity
  have hprod : 0 ≤ 4*(ρ*(L*ε^2)) := by positivity
  have hclosed := costaGTScaledRobinBoundaryData_chart_hasDerivAt_closed ρ hρ hρle γ t₀ c bd hchart
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := hresult
  refine ⟨h1,h2,h3,?_,?_,?_,h7,hclosed⟩
  · simpa only [Z,Real.coe_toNNReal _ hZ'] using h4
  · simpa only [Z,mul_assoc,Real.coe_toNNReal _ hprod] using h5
  · simpa only [Z] using h6

end SteklovLean.Costa
