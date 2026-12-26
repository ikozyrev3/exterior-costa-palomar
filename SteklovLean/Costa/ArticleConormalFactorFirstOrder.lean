module

public import SteklovLean.Costa.ArticleBoundaryFullKinematics
public import SteklovLean.Costa.ConormalScaleTangentScaled
public import SteklovLean.Costa.GraphNormalScaleScaledFirstOrder
public import SteklovLean.Costa.GraphNormalScaleUniformBound
public import SteklovLean.Costa.ScaledConormalFactorProduct
public import SteklovLean.Costa.ScaledHolderCoefficientAdapter

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold
open scoped NNReal ContDiff Manifold Topology
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- On one genuine article boundary curve and every admissible tangent
chart, the product of the physical conormal scale and the exact unit-normal
projection factor has uniform scaled first-order Hölder bounds. -/
theorem costaArticleBoundary_conormalFactor_scaled_first_order
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ K > 0, ∃ δ > 0, ∀ ε (hε : 0 < ε), ε < δ → ∀ y : ℂ, ‖y‖ = 1 →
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
      let F : ℝ → ℝ := fun x => (f x+1/Real.pi)*k x
      let D : ℝ → ℝ := fun x => deriv f x*k x+(f x+1/Real.pi)*dk x
      (∀ x ∈ costaGTBoundaryInterval, HasDerivAt F (D x) x ∧ |F x| ≤ K ∧ |D x| ≤ ρ*K) ∧
      ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
        |D x-D y| ≤ (K*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ) := by
  obtain ⟨L,hL,a,ha,hscale⟩ := costaBoundaryConormalScale_tangent_scaled_first_order H α hα hα1
  obtain ⟨T,hT,b,hb,hkin⟩ := costaArticleBoundary_radialRoot_full_kinematics_uniform
  let TN : ℝ≥0 := Real.toNNReal T
  have hTN : (TN:ℝ) = T := Real.coe_toNNReal _ hT.le
  obtain ⟨N,hN,hnormal⟩ := CostaBoundaryProjectionFlatteningChart.normal_scale_scaled_first_order TN α hα1
  let A : ℝ := 152*L
  let B : ℝ := N+2
  let Q : ℝ := 1+1/Real.pi+A+B
  let K : ℝ := 4*Q^2+1
  let δ := min a (min b 1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,δ,by dsimp [δ]; positivity,?_⟩
  intro ε hε he y hy
  have he' : ε < a ∧ ε < b ∧ ε < 1 := by simpa [δ,lt_min_iff] using he
  obtain ⟨hn,radius,hradius,hspec,hγ,hfront,hunique,hfields⟩ := hscale ε hε he'.1 y hy
  let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
  letI := costaPhysicalBoundaryChartedSpace H ε hε hat
  letI := costaPhysicalBoundary_isManifold H ε hε hat
  refine ⟨hn,radius,hradius,hspec,hγ,hfront,hunique,?_⟩
  intro γ z q curve t₀ c ρ hρ hρle f k dk F D
  have hspeed : ∀ t, (1/2:ℝ) ≤ ‖deriv γ t‖ := by
    intro t
    exact (hkin ε hε he'.2.1 y hy radius hspec t).1
  have hsecond : ∀ t, ‖deriv (deriv γ) t‖ ≤ 2 := by
    intro t
    exact (hkin ε hε he'.2.1 y hy radius hspec t).2.1
  have hthird : ∀ t, ‖iteratedDeriv 3 γ t‖ ≤ (TN:ℝ) := by
    intro t
    rw [hTN]
    exact (hkin ε hε he'.2.1 y hy radius hspec t).2.2
  obtain ⟨hks,hkh⟩ := hnormal γ hγ hsecond hspeed hthird t₀ c ρ hρ hρle
  have hkb := c.normal_scale_scaled_abs_le_two γ hγ hsecond hspeed t₀ ρ hρ hρle
  obtain ⟨_,_,_,hfv,hdf,hdfh,_,hfhas⟩ := hfields t₀ c ρ hρ hρle
  have hεsq : ε^2 ≤ 1 := by nlinarith [he'.2.2.le]
  have hA' : L*ε^2 ≤ A*ε^2 := by dsimp [A]; nlinarith [sq_nonneg ε]
  have hA4 : 4*(L*ε^2) ≤ A*ε^2 := by dsimp [A]; nlinarith [sq_nonneg ε]
  have hNB : N ≤ B := by dsimp [B]; linarith
  have h2B : (2:ℝ) ≤ B := by dsimp [B]; linarith
  have hf : ∀ x ∈ costaGTBoundaryInterval,
      HasDerivAt f (deriv f x) x ∧ |f x| ≤ A*ε^2 ∧ |deriv f x| ≤ ρ*(A*ε^2) := by
    intro x hx
    refine ⟨hfhas x hx,?_,?_⟩
    · have hh := hfv x hx
      rw [Real.norm_eq_abs] at hh
      exact hh.trans hA'
    · have hh := hdf x hx
      rw [Real.norm_eq_abs] at hh
      exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hA4 hρ.le])
  have hk : ∀ x ∈ costaGTBoundaryInterval,
      HasDerivAt k (dk x) x ∧ |k x| ≤ B ∧ |dk x| ≤ ρ*B := by
    intro x hx
    exact ⟨(hks x hx).1,(hkb x hx).trans h2B,
      (hks x hx).2.trans (mul_le_mul_of_nonneg_left hNB hρ.le)⟩
  have hfhold : ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
      |deriv f x-deriv f y| ≤ (A*ε^2)*ρ*ρ^(α:ℝ)*|x-y|^(α:ℝ) := by
    have hh := costaGT_scaledHolderCoefficient_real costaGTBoundaryInterval α ρ (152*(L*ε^2))
      hρ.le (by positivity) (deriv f) hdfh
    intro x hx y hy
    have hv := hh x hx y hy
    dsimp [A]
    nlinarith only [hv]
  have hkhold : ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
      |dk x-dk y| ≤ B*ρ*ρ^(α:ℝ)*|x-y|^(α:ℝ) := by
    intro x hx y hy
    have hh := hkh x hx y hy
    have hp : 0 ≤ ρ*ρ^(α:ℝ)*|x-y|^(α:ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hNB hp]
  have hprod := costaGTBoundary_scaledConormalFactor_product α hα1 A B ε ρ hA hB hε he'.2.2.le
    hρ (hρle.trans (by norm_num)) f (deriv f) k dk hf hk hfhold hkhold
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have h2Q : 2*Q^2 ≤ K := by dsimp [K]; nlinarith [sq_nonneg Q]
  have h4Q : 4*Q^2 ≤ K := by dsimp [K]; linarith
  have hBQ : B ≤ Q := by
    dsimp [Q]
    have hh : 0 < 1/Real.pi := by positivity
    linarith
  have hAQ : A ≤ Q := by
    dsimp [Q]
    have hh : 0 < 1/Real.pi := by positivity
    linarith
  have hAsq : A*ε^2 ≤ A := by nlinarith [mul_le_mul_of_nonneg_left hεsq hA]
  have hFs : ∀ x ∈ costaGTBoundaryInterval, |F x| ≤ K := by
    intro x hx
    have hfQ : |f x+1/Real.pi| ≤ Q := by
      calc
        _ ≤ |f x|+|1/Real.pi| := abs_add_le _ _
        _ ≤ A*ε^2+1/Real.pi := by
          rw [abs_of_pos (by positivity : 0 < 1/Real.pi)]
          have hh := (hf x hx).2.1
          linarith
        _ ≤ Q := by dsimp [Q]; linarith
    have hkQ : |k x| ≤ Q := (hk x hx).2.1.trans hBQ
    change |(f x+1/Real.pi)*k x| ≤ K
    rw [abs_mul]
    have hh := mul_le_mul hfQ hkQ (abs_nonneg (k x)) hQ
    have hQK : Q*Q ≤ K := by dsimp [K]; nlinarith [sq_nonneg Q]
    exact hh.trans hQK
  constructor
  · intro x hx
    obtain ⟨hd,hb⟩ := hprod.1 x hx
    exact ⟨hd,hFs x hx,hb.trans (by nlinarith [mul_le_mul_of_nonneg_left h2Q hρ.le])⟩
  · intro x hx y hy
    have hh := hprod.2 x hx y hy
    have hp : 0 ≤ ρ*ρ^(α:ℝ)*|x-y|^(α:ℝ) := by positivity
    exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_right h4Q hp])

end SteklovLean.Costa
