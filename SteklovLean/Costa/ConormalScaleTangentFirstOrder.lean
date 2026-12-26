module

public import SteklovLean.Costa.ConormalScaleArticleCurveFirstOrder
public import SteklovLean.Costa.PhysicalBoundaryScalarFlatFirstOrder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Bundle
open scoped Topology ContDiff Manifold Bundle NNReal RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- The physical conormal scale has uniform first-order Hölder estimates in
any actual article boundary flattening chart. -/
theorem costaBoundaryConormalScale_article_tangent_first_order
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
        (∀ r' : ℝ → ℝ, (∀ t : ℝ, r' t ∈ Ioo (1/2) (3/2) ∧
          ε • (r' t • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
          ‖ε • (r' t • saddleUnitCircleDirection y t)‖^2 +
            saddleGraphHeight (ε • (r' t • saddleUnitCircleDirection y t))^2 = ε^2) → r' = radius) ∧
        let γ := saddleRescaledBoundaryArticleCoordinate ε radius y
        let z : ℝ → ℂ := fun t => omega + ((ε / Real.pi : ℝ) : ℂ) * γ t
        let q := costaPhysicalHoleFrontierCurve ε z hfront
        let b : ℝ → ℝ := fun t => costaBoundaryConormalScale H ε hat (q t)
        ∀ (t₀ : ℝ) (c : CostaBoundaryProjectionFlatteningChart γ t₀),
          ContDiffOn ℝ 1 (fun x => b (c.parameterChart.symm x)) c.parameterChart.target ∧
          (∀ x ∈ costaGTBoundaryInterval, |b (c.parameterChart.symm x)| ≤ M) ∧
          (∀ x ∈ costaGTBoundaryInterval,
            |deriv (fun x => b (c.parameterChart.symm x)) x| ≤ 4*(B*ε^2)) ∧
          HolderOnWith (Real.toNNReal (160*(B*ε^2))) α
            (deriv (fun x => b (c.parameterChart.symm x))) costaGTBoundaryInterval := by
  obtain ⟨M,hM,B,hB,εbase,hεbase,hbase⟩ := costaBoundaryConormalScale_article_curve_first_order H α hα
  obtain ⟨εcharts,hεcharts,hcharts⟩ := saddleRescaledSphereLevel_global_article_boundary_uniform_flattening_charts
  obtain ⟨εnormal,hεnormal,hnormal⟩ := saddleRescaledSphereLevel_global_article_boundary_unit_normal α hα
  obtain ⟨εroot,hεroot,hroot⟩ := saddleRescaledSphereLevel_existsUnique_radial_root
  let δ := min εbase (min εcharts (min εnormal εroot))
  refine ⟨M,hM,B,hB,δ,by dsimp [δ]; positivity,?_⟩
  intro ε hε he y hy
  have hbase' : ε < εbase := he.trans_le (min_le_left _ _)
  have hcharts' : ε < εcharts := he.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hnormal' : ε < εnormal := he.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hroot' : ε < εroot := he.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨radiusC,_,_,_,_,hspecC,hchartFamily⟩ := hcharts ε hε hcharts' y hy
  obtain ⟨radiusN,_,_,hspecN,_,_,_,hderivHolderN,_,_⟩ := hnormal ε hε hnormal' y hy
  obtain ⟨hn,radius,hradius,hspec,hcurve,hfront,hvalue,hderivSup,hderivHolder⟩ :=
    hbase ε hε hbase' y hy
  letI := costaPhysicalBoundaryChartedSpace H ε hε (hn.trans_le (costaBoundaryNormalRadius_le H))
  letI := costaPhysicalBoundary_isManifold H ε hε (hn.trans_le (costaBoundaryNormalRadius_le H))
  let γ : ℝ → ℂ := saddleRescaledBoundaryArticleCoordinate ε radius y
  have hradiusC (t : ℝ) : radiusC t = radius t := by
    obtain ⟨_,_,hunique⟩ := hroot ε hε hroot' (saddleUnitCircleDirection y t)
      (saddleUnitCircleDirection_norm hy t)
    exact (hunique (radiusC t) ⟨(hspecC t).1,(hspecC t).2.1,(hspecC t).2.2.1⟩).trans
      (hunique (radius t) (hspec t)).symm
  have hradiusN (t : ℝ) : radiusN t = radius t := by
    obtain ⟨_,_,hunique⟩ := hroot ε hε hroot' (saddleUnitCircleDirection y t)
      (saddleUnitCircleDirection_norm hy t)
    exact (hunique (radiusN t) (hspecN t)).trans (hunique (radius t) (hspec t)).symm
  have hcurveCEq : saddleRescaledBoundaryArticleCoordinate ε radiusC y = γ := by
    funext t; simp [γ,saddleRescaledBoundaryArticleCoordinate,hradiusC t]
  have hcurveNEq : saddleRescaledBoundaryArticleCoordinate ε radiusN y = γ := by
    funext t; simp [γ,saddleRescaledBoundaryArticleCoordinate,hradiusN t]
  have hderivC := congrArg deriv hcurveCEq
  have hsecondC := congrArg deriv hderivC
  have hsecond (t : ℝ) : ‖deriv (deriv γ) t‖ ≤ 2 := by
    rw [← congrFun hsecondC t]; exact (hspecC t).2.2.2.2
  have hspeed (t : ℝ) : (1 / 2 : ℝ) ≤ ‖deriv γ t‖ := by
    rw [← congrFun hderivC t]; exact (hspecC t).2.2.2.1
  have hderivN := congrArg deriv hcurveNEq
  have hγholder : HolderWith (4 : NNReal) α (deriv γ) := by
    simpa only [hderivN] using hderivHolderN
  have hγholder' : ∀ s t : ℝ, ‖deriv γ s - deriv γ t‖ ≤ 4 * |s-t| ^ (α:ℝ) := by
    intro s t
    have h := hγholder.dist_le s t
    simpa only [dist_eq_norm,Real.dist_eq,Real.norm_eq_abs,NNReal.coe_ofNat] using h
  let z : ℝ → ℂ := fun t => omega + ((ε / Real.pi : ℝ) : ℂ) * γ t
  let q := costaPhysicalHoleFrontierCurve ε z hfront
  let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
  let b : ℝ → ℝ := fun t => costaBoundaryConormalScale H ε hat (q t)
  have hz : ContDiff ℝ ∞ z := by dsimp [z,γ]; fun_prop
  have hqMD : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 q := by
    intro t
    exact (contMDiffAt_costaPhysicalHoleFrontierCurve H ε hε hat z hz hfront t).of_le (by norm_num)
  have hb : ContDiff ℝ 1 b := contMDiff_iff_contDiff.mp (by
    change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 ((costaBoundaryConormalScale H ε hat) ∘ q)
    exact ((contMDiff_costaBoundaryConormalScale H ε hε hat).of_le (by simp)).comp hqMD)
  refine ⟨hn,radius,hradius,hspec,hcurve,hfront,?_,?_⟩
  · intro r' hrspec
    funext t
    obtain ⟨_,_,hunique⟩ := hroot ε hε hroot' (saddleUnitCircleDirection y t)
      (saddleUnitCircleDirection_norm hy t)
    exact (hunique (r' t) (hrspec t)).trans (hunique (radius t) (hspec t)).symm
  intro γ' z' q' b' t₀ c
  have hdSup : ∀ t, |deriv b t| ≤ 2*(B*ε^2) := by
    intro t
    have hh := hderivSup t
    change |deriv b t| ≤ 2*B*ε^2 at hh
    nlinarith only [hh]
  have hdHold : ∀ s t, |deriv b s - deriv b t| ≤ 8*(B*ε^2)*|s-t|^(α:ℝ) := by
    intro s t
    have hh := hderivHolder s t
    change |deriv b s - deriv b t| ≤ 8*B*ε^2*|s-t|^(α:ℝ) at hh
    nlinarith only [hh]
  exact costaBoundaryScalar_firstOrder_tangent_chart γ hcurve hsecond t₀ (hspeed t₀) c
    α hα hγholder' b hb M (B*ε^2) (by positivity) hvalue hdSup hdHold

end SteklovLean.Costa
