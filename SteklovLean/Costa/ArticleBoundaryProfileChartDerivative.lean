module

public import SteklovLean.Costa.ArticleBoundaryChartCurveBounds
public import SteklovLean.Costa.ArticleBoundaryRadiusBound
public import SteklovLean.Costa.SmoothProfileChartDerivative

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric Complex
open scoped NNReal ContDiff Topology
set_option maxHeartbeats 10000000

/-- The smooth meridian-profile family has uniform first-order Hölder
control along every actual article boundary graph chart. -/
theorem costaArticleBoundary_scaledProfile_first_order
    (P : ℝ × ℂ → ℂ) (hP : ContDiff ℝ ∞ P) (α : ℝ≥0) (hα : α ≤ 1) :
    ∃ A > 0, ∃ B : ℝ≥0, ∃ e > 0,
    ∀ ε (hε : 0 < ε), ε < e → ∀ y : ℂ, ‖y‖ = 1 →
      ∀ radius : ℝ → ℝ,
        (∀ t : ℝ, radius t ∈ Ioo (1/2) (3/2) ∧
          ε • (radius t • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
          ‖ε • (radius t • saddleUnitCircleDirection y t)‖^2 +
            saddleGraphHeight (ε • (radius t • saddleUnitCircleDirection y t))^2 = ε^2) →
      let γ := saddleRescaledBoundaryArticleCoordinate ε radius y
      ∀ (hγ : ContDiff ℝ ∞ γ) (t₀ : ℝ)
        (c : CostaBoundaryProjectionFlatteningChart γ t₀)
        (ρ : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1/8),
      let v := ‖deriv γ t₀‖
      let u : ℂ := v⁻¹ • deriv γ t₀
      let n := Complex.I*u
      let z : ℝ → ℂ := fun x => Real.pi⁻¹ • γ (c.parameterChart.symm (ρ*x))
      let dz : ℝ → ℂ := fun x => Real.pi⁻¹ • (ρ • (v • u + (v*deriv c.graphFunction (ρ*x)) • n))
      let d : ℝ → ℂ := fun x => fderiv ℝ P (ε,z x) (0,dz x)
      (∀ x ∈ costaGTBoundaryInterval,
        HasDerivAt (fun x => P (ε,z x)) (d x) x ∧ ‖d x‖ ≤ A*(ρ*4)) ∧
      ∀ x ∈ costaGTBoundaryInterval, ∀ w ∈ costaGTBoundaryInterval,
        ‖d x-d w‖ ≤ (A*(ρ*(64*ρ))+(B:ℝ)*(ρ*4)*(ρ*4))*|x-w|^(α:ℝ) := by
  obtain ⟨A,hA,B,hprofile⟩ := costaSmoothProfile_scaledCurve_first_order P hP
  obtain ⟨a,ha,hcurve⟩ := costaArticleBoundary_radialRoot_scaledCurve_first_order
  obtain ⟨b,hb,hvalue⟩ := costaArticleBoundary_radialRoot_value_upper_uniform
  refine ⟨A,hA,B,min a (min b 1),by positivity,?_⟩
  intro ε hε he y hy radius hspec γ hγ t₀ c ρ hρ hρle v u n z dz d
  have hs : ε < a ∧ ε < b ∧ ε < 1 := by simpa [lt_min_iff] using he
  have hpi : 0 ≤ Real.pi⁻¹ ∧ Real.pi⁻¹ ≤ 1 := by
    constructor
    · positivity
    · have hh := Real.pi_gt_three
      exact (inv_le_one₀ (by linarith : 0 < Real.pi)).2 (by linarith)
  let dc : ℝ → ℂ := fun x => ρ • (v • u+(v*deriv c.graphFunction (ρ*x)) • n)
  obtain ⟨hder,hdiff⟩ := hcurve ε hε hs.1 y hy radius hspec hγ t₀ c ρ hρ hρle
  have hz : ∀ x ∈ costaGTBoundaryInterval, z x ∈ closedBall (0:ℂ) 2 := by
    intro x hx
    have hh := hvalue ε hε hs.2.1 y hy radius hspec (c.parameterChart.symm (ρ*x))
    rw [Metric.mem_closedBall,dist_zero_right]
    change ‖Real.pi⁻¹ • γ (c.parameterChart.symm (ρ*x))‖ ≤ 2
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hpi.1]
    nlinarith [mul_nonneg (sub_nonneg.mpr hpi.2) (norm_nonneg (γ (c.parameterChart.symm (ρ*x))))]
  have hd : ∀ x ∈ costaGTBoundaryInterval, HasDerivAt z (dz x) x := by
    intro x hx
    exact ((hder x hx).1).const_smul Real.pi⁻¹
  have hdb : ∀ x ∈ costaGTBoundaryInterval, ‖dz x‖ ≤ ρ*4 := by
    intro x hx
    change ‖Real.pi⁻¹ • dc x‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hpi.1]
    have hh := (hder x hx).2
    change ‖dc x‖ ≤ 4*ρ at hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hpi.2) (norm_nonneg (dc x))]
  have hdist (x : ℝ) (hx : x ∈ costaGTBoundaryInterval)
      (w : ℝ) (hw : w ∈ costaGTBoundaryInterval) : |x-w| ≤ 1 := by
    have hx' : x ∈ Icc (-(1/32:ℝ)) (1/32) := hx
    have hw' : w ∈ Icc (-(1/32:ℝ)) (1/32) := hw
    apply abs_le.mpr
    constructor <;> linarith [hx'.1,hx'.2,hw'.1,hw'.2]
  have hpdist (x : ℝ) (hx : x ∈ costaGTBoundaryInterval)
      (w : ℝ) (hw : w ∈ costaGTBoundaryInterval) : |x-w| ≤ |x-w|^(α:ℝ) :=
    Real.self_le_rpow_of_le_one (abs_nonneg _) (hdist x hx w hw) (by exact_mod_cast hα)
  have hzH : ∀ x ∈ costaGTBoundaryInterval, ∀ w ∈ costaGTBoundaryInterval,
      ‖z x-z w‖ ≤ (ρ*4)*|x-w|^(α:ℝ) := by
    intro x hx w hw
    have hf : ∀ q ∈ costaGTBoundaryInterval, DifferentiableAt ℝ z q := fun q hq => (hd q hq).differentiableAt
    have hb' : ∀ q ∈ costaGTBoundaryInterval, ‖deriv z q‖ ≤ ρ*4 := by
      intro q hq
      rw [(hd q hq).deriv]
      exact hdb q hq
    have hh := (convex_Icc (-(1/32:ℝ)) (1/32)).norm_image_sub_le_of_norm_deriv_le hf hb' hx hw
    calc
      ‖z x-z w‖ ≤ (ρ*4)*|x-w| := by simpa [Real.norm_eq_abs,norm_sub_rev] using hh
      _ ≤ (ρ*4)*|x-w|^(α:ℝ) := mul_le_mul_of_nonneg_left (hpdist x hx w hw) (by positivity)
  have hdH : ∀ x ∈ costaGTBoundaryInterval, ∀ w ∈ costaGTBoundaryInterval,
      ‖dz x-dz w‖ ≤ (ρ*(64*ρ))*|x-w|^(α:ℝ) := by
    intro x hx w hw
    change ‖Real.pi⁻¹ • dc x - Real.pi⁻¹ • dc w‖ ≤ _
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hpi.1]
    have hh := hdiff x hx w hw
    change ‖dc x-dc w‖ ≤ 64*ρ^2*|x-w| at hh
    calc
      _ ≤ ‖dc x-dc w‖ := by nlinarith [mul_nonneg (sub_nonneg.mpr hpi.2) (norm_nonneg (dc x-dc w))]
      _ ≤ 64*ρ^2*|x-w| := hh
      _ ≤ 64*ρ^2*|x-w|^(α:ℝ) := mul_le_mul_of_nonneg_left (hpdist x hx w hw) (by positivity)
      _ = (ρ*(64*ρ))*|x-w|^(α:ℝ) := by ring
  exact hprofile ε ⟨hε.le,hs.2.2.le⟩ costaGTBoundaryInterval (α:ℝ) ρ 4 4 (64*ρ)
    hρ.le (by norm_num) (by norm_num) (by positivity) z dz hz hd hdb hzH hdH

end SteklovLean.Costa
