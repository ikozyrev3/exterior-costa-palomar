module

public import SteklovLean.Costa.ArticleGraphConormalComponentsFirstOrder
public import SteklovLean.Costa.ArticlePhysicalConormalGraphIdentity

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold
open scoped NNReal ContDiff Manifold Topology
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- The actual normalized physical conormal has the component derivatives
and uniform first-order Hölder estimates on each article boundary chart. -/
theorem costaArticleBoundary_physicalConormal_components_first_order
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∃ δ > 0, ∀ ε (hε : 0 < ε), ε < δ → ∀ y : ℂ, ‖y‖ = 1 →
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
        (omega + ((ε / Real.pi : ℝ) : ℂ) * saddleRescaledBoundaryArticleCoordinate ε radius y t) ∈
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
      let k : ℝ → ℝ := fun x => ‖deriv γ (c.parameterChart.symm (ρ*x))‖⁻¹ *
        deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm (ρ*x))
      let dk : ℝ → ℝ := fun x => ρ * (‖deriv γ t₀‖⁻¹ *
        (deriv costaGraphNormalLengthInverse (deriv c.graphFunction (ρ*x)) *
          iteratedDeriv 2 c.graphFunction (ρ*x)))
      let F : ℝ → ℝ := fun x => Real.pi * ((f x+1/Real.pi)*k x)
      let DF : ℝ → ℝ := fun x => Real.pi *
        (deriv f x*k x+(f x+1/Real.pi)*dk x)
      let p : ℝ → ℝ := fun x => deriv c.graphFunction (ρ*x)
      let dp : ℝ → ℝ := fun x => ρ*iteratedDeriv 2 c.graphFunction (ρ*x)
      let u : ℝ → ℝ := fun x => -(F x*p x)
      let v : ℝ → ℝ := fun x => F x*(1+(p x)^2)
      let du : ℝ → ℝ := fun x => -(DF x*p x+F x*dp x)
      let dv : ℝ → ℝ := fun x => DF x*(1+(p x)^2)+F x*(dp x*p x+p x*dp x)
      (∀ (hγ' : ContDiff ℝ ∞ γ) (hspeed : (1/2:ℝ) ≤ ‖deriv γ t₀‖)
        (hsecond : ∀ t, ‖deriv (deriv γ) t‖ ≤ 2)
        (x : ℝ) (hx : x ∈ costaGTBoundaryInterval),
        let E := costaGTPhysicalArticleMap_fderivEquiv ε hε ρ hρ hρle γ hγ' t₀ c
          hspeed hsecond (x,0) ⟨hx,by norm_num⟩
        (ε*ρ) • E.symm (show ℂ from costaBoundaryMUnitConormal H ε hat
          (q (c.parameterChart.symm (ρ*x)))) = (u x,v x)) ∧
      (∀ x ∈ costaGTBoundaryInterval,
        HasDerivAt u (du x) x ∧ HasDerivAt v (dv x) x ∧ |du x| ≤ ρ*C ∧ |dv x| ≤ ρ*C) ∧
      (∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
        |du x-du y| ≤ (C*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ)) ∧
      ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
        |dv x-dv y| ≤ (C*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ) := by
  obtain ⟨C,hC,δ,hδ,hcomponents⟩ :=
    costaArticleBoundary_graphConormal_components_first_order H α hα hα1
  obtain ⟨e,he,hidentity⟩ := costaArticleBoundary_physicalConormal_graph_identity H
  refine ⟨C,hC,min δ e,lt_min hδ he,?_⟩
  intro ε hε hεsmall y hy
  obtain ⟨hn,radius,hradius,hspec,hγ,hfront,hunique,hcharts⟩ :=
    hcomponents ε hε (hεsmall.trans_le (min_le_left _ _)) y hy
  let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
  letI := costaPhysicalBoundaryChartedSpace H ε hε hat
  letI := costaPhysicalBoundary_isManifold H ε hε hat
  refine ⟨hn,radius,hradius,hspec,hγ,hfront,hunique,?_⟩
  intro γ z q b t₀ c ρ hρ hρle f k dk F DF p dp u v du dv
  refine ⟨?_,hcharts t₀ c ρ hρ hρle⟩
  intro hγ' hspeed hsecond x hx E
  have hh := hidentity ε hε (hεsmall.trans_le (min_le_right _ _)) hn y hy
    radius hspec hfront hγ' t₀ c hspeed hsecond ρ hρ hρle x hx
  change (ε*ρ) • E.symm (show ℂ from costaBoundaryMUnitConormal H ε hat
    (q (c.parameterChart.symm (ρ*x)))) = _ at hh
  rw [hh]
  change (Real.pi * costaBoundaryConormalScale H ε hat
    (q (c.parameterChart.symm (ρ*x))) * k x) • (-p x,1+(p x)^2) = (u x,v x)
  have hf : f x + 1/Real.pi =
      costaBoundaryConormalScale H ε hat (q (c.parameterChart.symm (ρ*x))) := by
    dsimp [f,costaGTScaledRobinBoundaryData,b]
    ring
  dsimp only [u,v,F]
  rw [hf]
  ext <;> simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst,Prod.snd,smul_eq_mul] <;> ring

end SteklovLean.Costa
