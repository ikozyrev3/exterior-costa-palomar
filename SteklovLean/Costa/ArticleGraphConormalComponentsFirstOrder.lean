module

public import SteklovLean.Costa.ArticleConormalFactorFirstOrder
public import SteklovLean.Costa.GraphSlopeScaledFirstOrder
public import SteklovLean.Costa.ScaledGraphConormalComponents

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold
open scoped NNReal ContDiff Manifold Topology
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- On one true article boundary curve, both components of the exact
graph-conormal vector have uniform scaled first-order Hölder estimates. -/
theorem costaArticleBoundary_graphConormal_components_first_order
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
      (∀ x ∈ costaGTBoundaryInterval,
        HasDerivAt u (du x) x ∧ HasDerivAt v (dv x) x ∧ |du x| ≤ ρ*C ∧ |dv x| ≤ ρ*C) ∧
      (∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
        |du x-du y| ≤ (C*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ)) ∧
      ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
        |dv x-dv y| ≤ (C*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ) := by
  obtain ⟨K,hK,a,ha,hfactor⟩ := costaArticleBoundary_conormalFactor_scaled_first_order H α hα hα1
  obtain ⟨T,hT,b,hb,hkin⟩ := costaArticleBoundary_radialRoot_full_kinematics_uniform
  let TN : ℝ≥0 := Real.toNNReal T
  have hTN : (TN:ℝ) = T := Real.coe_toNNReal _ hT.le
  let M : ℝ := 1 + Real.pi*K + 32 + (32*T+4608)
  let N : ℝ := 1+M+4*M^2
  let C : ℝ := 4*N^2+1
  have hM : 1 ≤ M := by dsimp [M]; nlinarith [Real.pi_pos,mul_pos Real.pi_pos hK]
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,min a b,lt_min ha hb,?_⟩
  intro ε hε he y hy
  obtain ⟨hn,radius,hradius,hspec,hγ,hfront,hunique,hcharts⟩ :=
    hfactor ε hε (he.trans_le (min_le_left _ _)) y hy
  let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
  letI := costaPhysicalBoundaryChartedSpace H ε hε hat
  letI := costaPhysicalBoundary_isManifold H ε hε hat
  refine ⟨hn,radius,hradius,hspec,hγ,hfront,hunique,?_⟩
  intro γ z q b' t₀ c ρ hρ hρle f k dk F DF p dp u v du dv
  have hsecond : ∀ t, ‖deriv (deriv γ) t‖ ≤ 2 := by
    intro t
    exact (hkin ε hε (he.trans_le (min_le_right _ _)) y hy radius hspec t).2.1
  have hspeed : (1/2:ℝ) ≤ ‖deriv γ t₀‖ :=
    (hkin ε hε (he.trans_le (min_le_right _ _)) y hy radius hspec t₀).1
  have hthird : ∀ t, ‖iteratedDeriv 3 γ t‖ ≤ (TN:ℝ) := by
    intro t
    rw [hTN]
    exact (hkin ε hε (he.trans_le (min_le_right _ _)) y hy radius hspec t).2.2
  obtain ⟨hfactorD,hfactorH⟩ := hcharts t₀ c ρ hρ hρle
  obtain ⟨hslopeD,hslopeH⟩ := c.scaled_graph_slope_first_order γ hγ hsecond TN hthird t₀ hspeed α hα1 ρ hρ hρle
  have hπK : Real.pi*K ≤ M := by dsimp [M]; nlinarith [hT.le]
  have h32 : (32:ℝ) ≤ M := by dsimp [M]; nlinarith [mul_pos Real.pi_pos hK,hT.le]
  have hthirdM : 32*T+4608 ≤ M := by dsimp [M]; nlinarith [mul_pos Real.pi_pos hK]
  have hfirst : ∀ x ∈ costaGTBoundaryInterval,
      HasDerivAt F (DF x) x ∧ HasDerivAt p (dp x) x ∧
      |F x| ≤ M ∧ |p x| ≤ 1 ∧ |DF x| ≤ ρ*M ∧ |dp x| ≤ ρ*M := by
    intro x hx
    obtain ⟨hfd,hfv,hfdv⟩ := hfactorD x hx
    obtain ⟨hpd,hpv,hpdv⟩ := hslopeD x hx
    refine ⟨hfd.const_mul Real.pi,hpd,?_,hpv,?_,?_⟩
    · change |Real.pi * _| ≤ M
      rw [abs_mul,abs_of_pos Real.pi_pos]
      exact (mul_le_mul_of_nonneg_left hfv Real.pi_pos.le).trans hπK
    · change |Real.pi * _| ≤ ρ*M
      rw [abs_mul,abs_of_pos Real.pi_pos]
      have hh := mul_le_mul_of_nonneg_left hfdv Real.pi_pos.le
      have hi := mul_le_mul_of_nonneg_left hπK hρ.le
      nlinarith only [hh,hi]
    · exact hpdv.trans (mul_le_mul_of_nonneg_left h32 hρ.le)
  have hholder : ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
      |DF x-DF y| ≤ (M*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ) ∧
      |dp x-dp y| ≤ (M*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ) := by
    intro x hx y hy
    have hp : 0 ≤ ρ*ρ^(α:ℝ)*|x-y|^(α:ℝ) := by positivity
    have hf := hfactorH x hx y hy
    have hs := hslopeH x hx y hy
    rw [hTN] at hs
    constructor
    · change |Real.pi * _ - Real.pi * _| ≤ _
      rw [← mul_sub,abs_mul,abs_of_pos Real.pi_pos]
      have hh := mul_le_mul_of_nonneg_left hf Real.pi_pos.le
      nlinarith [mul_le_mul_of_nonneg_right hπK hp]
    · exact hs.trans (by nlinarith [mul_le_mul_of_nonneg_right hthirdM hp])
  have hcomponents := costaGTBoundary_scaledGraphConormal_components α hα1 ρ M hρ
    (hρle.trans (by norm_num)) hM F DF p dp hfirst hholder
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have h2N : 2*N^2 ≤ C := by dsimp [C]; nlinarith [sq_nonneg N]
  have h4N : 4*N^2 ≤ C := by dsimp [C]; linarith
  obtain ⟨hder,huh,hvh⟩ := hcomponents
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨hu,hv,hdu,hdv⟩ := hder x hx
    have hdu' : |du x| ≤ ρ*C := by
      dsimp [du]
      rw [abs_neg]
      exact hdu.trans (by nlinarith [mul_le_mul_of_nonneg_left h2N hρ.le])
    have hdv' : |dv x| ≤ ρ*C :=
      hdv.trans (by nlinarith [mul_le_mul_of_nonneg_left h2N hρ.le])
    exact ⟨hu.neg,hv,hdu',hdv'⟩
  · intro x hx y hy
    have hh := huh x hx y hy
    have hp : 0 ≤ ρ*ρ^(α:ℝ)*|x-y|^(α:ℝ) := by positivity
    change |-(DF x*p x+F x*dp x) - (-(DF y*p y+F y*dp y))| ≤ _
    rw [show -(DF x*p x+F x*dp x) - (-(DF y*p y+F y*dp y)) =
      -((DF x*p x+F x*dp x)-(DF y*p y+F y*dp y)) by ring,abs_neg]
    exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_right h4N hp])
  · intro x hx y hy
    have hh := hvh x hx y hy
    have hp : 0 ≤ ρ*ρ^(α:ℝ)*|x-y|^(α:ℝ) := by positivity
    exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_right h4N hp])

end SteklovLean.Costa
