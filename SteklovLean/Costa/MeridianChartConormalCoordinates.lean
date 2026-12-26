module

public import SteklovLean.Costa.MeridianChartInverseCoordinates
public import SteklovLean.Costa.UniformConormalScale

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Manifold
open scoped ContDiff RealInnerProductSpace NNReal Topology Manifold
set_option maxHeartbeats 4000000

/-- The physical conormal scale stays uniformly positive for small holes. -/
theorem costaBoundaryConormalScale_uniform_half_lower
    (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ e > 0, ∀ s (hs : 0 < s), s < e → ∀ hn : s < costaBoundaryNormalRadius H,
      let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
      letI := costaPhysicalBoundaryChartedSpace H s hs hat
      ∀ q : CostaPhysicalHoleBoundary s,
        1/(2*Real.pi) ≤ costaBoundaryConormalScale H s hat q := by
  obtain ⟨A,hA,d,hd,hscale⟩ := costaBoundaryConormalScale_quadratic H
  let e := min d (min 1 (1/(2*Real.pi*(A+1))))
  have he : 0 < e := by dsimp [e]; positivity
  refine ⟨e,he,?_⟩
  intro s hs hse hn hat
  letI := costaPhysicalBoundaryChartedSpace H s hs hat
  have hsall : s < d ∧ s < 1 ∧ s < 1/(2*Real.pi*(A+1)) := by
    simpa [e,lt_min_iff] using hse
  obtain ⟨Z,hZspec,hZmem,hZsize⟩ := hscale s hs hsall.1 hat 0 (by norm_num)
  have hZsup : ‖Z‖ ≤ A*s^2 := by
    unfold costaScaledHolderSize at hZsize
    have hh : 0 ≤ s ^ ((0 : ℝ≥0) : ℝ) * (nnHolderNorm 0 Z : ℝ) := by positivity
    linarith
  have hs2 : s^2 ≤ s := by nlinarith only [hs.le,hsall.2.1.le]
  have hsA : A*s^2 ≤ A*s := mul_le_mul_of_nonneg_left hs2 hA.le
  have hsprod : s * (2*Real.pi*(A+1)) < 1 :=
    (lt_div_iff₀ (by positivity : 0 < 2*Real.pi*(A+1))).mp hsall.2.2
  have hsmall : A*s^2 < 1/(2*Real.pi) := by
    apply (lt_div_iff₀ (by positivity : 0 < 2*Real.pi)).2
    have hh := mul_le_mul_of_nonneg_left hsA (show 0 ≤ 2*Real.pi by positivity)
    nlinarith only [hh,hsprod,hs.le,Real.pi_pos]
  intro q
  have hZq := (Z.norm_coe_le_norm q).trans hZsup
  rw [hZspec,Real.norm_eq_abs] at hZq
  have hh := (abs_le.mp hZq).1
  have heq : 1/Real.pi = 2*(1/(2*Real.pi)) := by field_simp [Real.pi_ne_zero]
  nlinarith only [hh,hsmall,heq]

/-- The normalized inverse GT chart sends a scaled oriented unit normal of
the article boundary curve to the exact graph-conormal vector. -/
theorem costaGTPhysicalArticleMap_normalizedInverse_unitNormal
    (ε ρ : ℝ) (hε : 0 < ε) (hρ : 0 < ρ) (hρle : ρ ≤ 1/8)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hspeed : (1/2 : ℝ) ≤ ‖deriv γ t₀‖)
    (hsecond : ∀ t, ‖deriv (deriv γ) t‖ ≤ 2)
    (x a : ℝ) (hx : x ∈ costaGTBoundaryInterval) :
    let p : CostaGTPlane := (x,0)
    let hp : p ∈ costaGTOuterHalfSquare := ⟨hx,by norm_num⟩
    let E := costaGTPhysicalArticleMap_fderivEquiv ε hε ρ hρ hρle γ hγ t₀ c hspeed hsecond p hp
    let t := c.parameterChart.symm (ρ*x)
    let n := (‖deriv γ t‖⁻¹ : ℝ) • (Complex.I * deriv γ t)
    let k := ‖deriv γ t‖⁻¹ * deriv (c.parameterChart : ℝ → ℝ) t
    (ε*ρ) • E.symm (a • n) =
      (Real.pi*a*k) • (-deriv c.graphFunction (ρ*x),1+(deriv c.graphFunction (ρ*x))^2) := by
  intro p hp E t n k
  have hxabs : |x| ≤ 1/32 := abs_le.mpr hx
  have hxball : ρ*x ∈ closedBall 0 (1/32 : ℝ) := by
    have hh : |ρ*x| ≤ 1/32 := by
      rw [abs_mul,abs_of_pos hρ]
      calc
        ρ*|x| ≤ (1/8)*(1/32) := mul_le_mul hρle hxabs (by norm_num) (by norm_num)
        _ ≤ 1/32 := by norm_num
    simpa [Metric.mem_closedBall,Real.dist_eq] using hh
  have htarget := c.target_uniform_radius hxball
  have hcoords := c.graph_unit_rotated_tangent_coordinates γ hγ t₀
    (by linarith : 0 < ‖deriv γ t₀‖) (ρ*x) htarget
  change costaBoundaryProjectionVectorCoordinates γ t₀ n = k • (-deriv c.graphFunction (ρ*x),1) at hcoords
  rw [costaGTPhysicalArticleMap_normalizedInverse_formula ε ρ hε hρ hρle γ hγ t₀ c hspeed hsecond p hp]
  rw [costaBoundaryProjectionVectorCoordinates_smul,hcoords]
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ext <;> simp [smul_eq_mul] <;> ring

/-- The graph-conormal's normalized normal component is quantitatively
positive under the explicit scale and curve-speed bounds. -/
theorem costaGTPhysicalArticleMap_normalizedInverse_unitNormal_lower
    (ε ρ : ℝ) (hε : 0 < ε) (hρ : 0 < ρ) (hρle : ρ ≤ 1/8)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hspeed : (1/2 : ℝ) ≤ ‖deriv γ t₀‖)
    (hsecond : ∀ t, ‖deriv (deriv γ) t‖ ≤ 2)
    (x a : ℝ) (hx : x ∈ costaGTBoundaryInterval)
    (ha : 1/(2*Real.pi) ≤ a)
    (hpointSpeedPos : 0 < ‖deriv γ (c.parameterChart.symm (ρ*x))‖)
    (hpointSpeedUpper : ‖deriv γ (c.parameterChart.symm (ρ*x))‖ ≤ 2) :
    let p : CostaGTPlane := (x,0)
    let hp : p ∈ costaGTOuterHalfSquare := ⟨hx,by norm_num⟩
    let E := costaGTPhysicalArticleMap_fderivEquiv ε hε ρ hρ hρle γ hγ t₀ c hspeed hsecond p hp
    let t := c.parameterChart.symm (ρ*x)
    let n := (‖deriv γ t‖⁻¹ : ℝ) • (Complex.I * deriv γ t)
    (1/8 : ℝ) ≤ ((ε*ρ) • E.symm (a • n)).2 := by
  intro p hp E t n
  have hxabs : |x| ≤ 1/32 := abs_le.mpr hx
  have hxball : ρ*x ∈ closedBall 0 (1/32 : ℝ) := by
    have hh : |ρ*x| ≤ 1/32 := by
      rw [abs_mul,abs_of_pos hρ]
      calc
        ρ*|x| ≤ (1/8)*(1/32) := mul_le_mul hρle hxabs (by norm_num) (by norm_num)
        _ ≤ 1/32 := by norm_num
    simpa [Metric.mem_closedBall,Real.dist_eq] using hh
  have hparam := c.parameter_deriv_ge_half γ hγ hsecond t₀ hspeed (ρ*x) hxball
  have hinv : (1/2 : ℝ) ≤ ‖deriv γ t‖⁻¹ := by
    have hh := (inv_le_inv₀ (by norm_num : (0:ℝ) < 2) hpointSpeedPos).2 hpointSpeedUpper
    simpa using hh
  have hk : (1/4 : ℝ) ≤ ‖deriv γ t‖⁻¹ * deriv (c.parameterChart : ℝ → ℝ) t := by
    have hh := mul_le_mul hinv hparam (by norm_num : (0:ℝ) ≤ 1/2) (by positivity : 0 ≤ ‖deriv γ t‖⁻¹)
    nlinarith only [hh]
  have hpa : (1/2 : ℝ) ≤ Real.pi*a := by
    have hh := mul_le_mul_of_nonneg_left ha Real.pi_pos.le
    have hid : Real.pi * (1/(2*Real.pi)) = (1/2 : ℝ) := by field_simp [Real.pi_ne_zero]
    linarith only [hh,hid]
  have hc : (1/8 : ℝ) ≤ Real.pi*a *
      (‖deriv γ t‖⁻¹ * deriv (c.parameterChart : ℝ → ℝ) t) := by
    have hh := mul_le_mul hpa hk (by norm_num : (0:ℝ) ≤ 1/4) (by linarith : 0 ≤ Real.pi*a)
    nlinarith only [hh]
  have hh := costaGTPhysicalArticleMap_normalizedInverse_unitNormal ε ρ hε hρ hρle γ hγ t₀ c hspeed hsecond x a hx
  change (ε*ρ) • E.symm (a • n) = _ at hh
  rw [hh]
  simp only [Prod.smul_snd,smul_eq_mul]
  have hslope : 0 ≤ (deriv c.graphFunction (ρ*x))^2 := sq_nonneg _
  nlinarith only [hc,mul_nonneg (show 0 ≤ Real.pi*a *
    (‖deriv γ t‖⁻¹ * deriv (c.parameterChart : ℝ → ℝ) t) by linarith only [hc]) hslope]

end SteklovLean.Costa
