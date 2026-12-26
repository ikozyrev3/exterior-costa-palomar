module

public import SteklovLean.Costa.ActualGTScaledRobinVector
public import SteklovLean.Costa.ArticleGraphConormalComponentsFirstOrder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 500000
set_option linter.style.haveILetI false

/-- The actual linear Robin vector, after the GT dilation, has uniform
first derivatives and α-Hölder derivative bounds on the closed interval. -/
theorem costaActualGT_linearRobinVector_first_order
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∃ δ > 0, ∀ ε (hε : 0 < ε), ε < δ → ∀ y : ℂ, ‖y‖ = 1 →
      ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
        (∀ t : ℝ, radius t ∈ Ioo (1/2) (3/2) ∧
          ε • (radius t • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
          ‖ε • (radius t • saddleUnitCircleDirection y t)‖^2 +
            saddleGraphHeight (ε • (radius t • saddleUnitCircleDirection y t))^2 = ε^2) ∧
      (∀ r' : ℝ → ℝ, (∀ t : ℝ, r' t ∈ Ioo (1/2) (3/2) ∧
        ε • (r' t • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
        ‖ε • (r' t • saddleUnitCircleDirection y t)‖^2 +
          saddleGraphHeight (ε • (r' t • saddleUnitCircleDirection y t))^2 = ε^2) → r' = radius) ∧
      let γ := saddleRescaledBoundaryArticleCoordinate ε radius y
      ∀ (t₀ : ℝ) (c : CostaBoundaryProjectionFlatteningChart γ t₀)
        (ρ : ℝ), 0 < ρ → ρ ≤ 1/8 →
        let β₁ := costaGTScaledBeta1 ρ (costaGTActualFlattenedRobinBeta1 c.graphFunction
          (costaArticleRobinScaleOnTangentChart ε t₀ γ c))
        let β₂ := costaGTScaledBeta2 ρ (costaGTActualFlattenedRobinBeta2 c.graphFunction
          (costaArticleRobinScaleOnTangentChart ε t₀ γ c))
        ∃ d₁ d₂ : ℝ → ℝ,
          (∀ x ∈ costaGTBoundaryInterval,
            HasDerivAt β₁ (d₁ x) x ∧ HasDerivAt β₂ (d₂ x) x ∧
              |d₁ x| ≤ C ∧ |d₂ x| ≤ C) ∧
          ∀ x ∈ costaGTBoundaryInterval, ∀ z ∈ costaGTBoundaryInterval,
            |d₁ x-d₁ z| ≤ C*|x-z|^(α:ℝ) ∧
            |d₂ x-d₂ z| ≤ C*|x-z|^(α:ℝ) := by
  obtain ⟨C,hC,δ,hδ,hcharts⟩ := costaArticleBoundary_graphConormal_components_first_order H α hα hα1
  refine ⟨C,hC,δ,hδ,?_⟩
  intro ε hε he y hy
  obtain ⟨hn,radius,hradius,hspec,hγ,hfront,hunique,hcomponents⟩ := hcharts ε hε he y hy
  let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
  letI := costaPhysicalBoundaryChartedSpace H ε hε hat
  letI := costaPhysicalBoundary_isManifold H ε hε hat
  refine ⟨radius,hradius,hspec,hunique,?_⟩
  intro γ t₀ c ρ hρ hρle β₁ β₂
  let z : ℝ → ℂ := fun t => omega + ((ε / Real.pi : ℝ) : ℂ) * γ t
  let q := costaPhysicalHoleFrontierCurve ε z hfront
  let b : ℝ → ℝ := fun t => costaBoundaryConormalScale H ε hat (q t) - 1/Real.pi
  let f := costaGTScaledRobinBoundaryData ρ (fun x => b (c.parameterChart.symm x))
  let k : ℝ → ℝ := fun x => ‖deriv γ (c.parameterChart.symm (ρ*x))‖⁻¹ *
    deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm (ρ*x))
  let dk : ℝ → ℝ := fun x => ρ * (‖deriv γ t₀‖⁻¹ *
    (deriv costaGraphNormalLengthInverse (deriv c.graphFunction (ρ*x)) *
      iteratedDeriv 2 c.graphFunction (ρ*x)))
  let F : ℝ → ℝ := fun x => Real.pi * ((f x+1/Real.pi)*k x)
  let DF : ℝ → ℝ := fun x => Real.pi * (deriv f x*k x+(f x+1/Real.pi)*dk x)
  let p : ℝ → ℝ := fun x => deriv c.graphFunction (ρ*x)
  let dp : ℝ → ℝ := fun x => ρ*iteratedDeriv 2 c.graphFunction (ρ*x)
  let v₁ : ℝ → ℝ := fun x => -(F x*p x)
  let v₂ : ℝ → ℝ := fun x => F x*(1+(p x)^2)
  let dv₁ : ℝ → ℝ := fun x => -(DF x*p x+F x*dp x)
  let dv₂ : ℝ → ℝ := fun x => DF x*(1+(p x)^2)+F x*(dp x*p x+p x*dp x)
  obtain ⟨hder,hholder₁,hholder₂⟩ := hcomponents t₀ c ρ hρ hρle
  have hF (x : ℝ) : F x = costaArticleRobinScaleOnTangentChart ε t₀ γ c (ρ*x) := by
    have hh := costaBoundaryConormalScale_rescaled_identity H ε hat (q (c.parameterChart.symm (ρ*x)))
      (γ (c.parameterChart.symm (ρ*x))) (by rfl)
    dsimp [F,f,costaGTScaledRobinBoundaryData,b,k,costaArticleRobinScaleOnTangentChart]
    rw [hh]
    ring
  have hv₁ : β₁ = fun x => (ρ⁻¹)*v₁ x := by
    funext x
    dsimp [β₁,costaGTScaledBeta1,costaGTActualFlattenedRobinBeta1,v₁,p]
    rw [hF x]
    ring
  have hv₂ : β₂ = fun x => (ρ⁻¹)*v₂ x := by
    funext x
    dsimp [β₂,costaGTScaledBeta2,costaGTActualFlattenedRobinBeta2,v₂,p]
    rw [hF x]
    ring
  refine ⟨fun x => ρ⁻¹*dv₁ x,fun x => ρ⁻¹*dv₂ x,?_ ,?_⟩
  · intro x hx
    obtain ⟨ha,hb,hc,hd⟩ := hder x hx
    rw [hv₁,hv₂]
    refine ⟨ha.const_mul _,hb.const_mul _,?_,?_⟩
    · rw [abs_mul,abs_of_pos (inv_pos.mpr hρ)]
      calc
        ρ⁻¹ * |dv₁ x| ≤ ρ⁻¹ * (ρ*C) := mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hρ.le)
        _ = C := by field_simp
    · rw [abs_mul,abs_of_pos (inv_pos.mpr hρ)]
      calc
        ρ⁻¹ * |dv₂ x| ≤ ρ⁻¹ * (ρ*C) := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hρ.le)
        _ = C := by field_simp
  · intro x hx z hz
    have hp : ρ^(α:ℝ) ≤ 1 := Real.rpow_le_one hρ.le (hρle.trans (by norm_num)) (NNReal.coe_nonneg α)
    have hh : (ρ⁻¹)*(C*ρ*ρ^(α:ℝ)) ≤ C := by
      have hi : ρ⁻¹ * ρ = 1 := inv_mul_cancel₀ hρ.ne'
      nlinarith [mul_le_mul_of_nonneg_left hp hC.le]
    constructor <;> rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hρ)]
    · exact (mul_le_mul_of_nonneg_left (hholder₁ x hx z hz) (inv_nonneg.mpr hρ.le)).trans (by
        nlinarith [mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg (abs_nonneg (x-z)) (α:ℝ))])
    · exact (mul_le_mul_of_nonneg_left (hholder₂ x hx z hz) (inv_nonneg.mpr hρ.le)).trans (by
        nlinarith [mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg (abs_nonneg (x-z)) (α:ℝ))])

end SteklovLean.Costa
