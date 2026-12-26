module

public import SteklovLean.Costa.ArticleBoundaryProfileChartDerivative

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric Complex
open scoped NNReal ContDiff Topology
set_option maxHeartbeats 10000000

/-- Uniform value and scaled first-derivative controls for a smooth profile
on the genuine article radial-root boundary in every tangent graph chart. -/
theorem costaArticleBoundary_scaledProfile_uniform_first_order
    (P : ℝ × ℂ → ℂ) (hP : ContDiff ℝ ∞ P) (α : ℝ≥0) (hα : α ≤ 1) :
    ∃ C > 0, ∃ e > 0,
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
        HasDerivAt (fun x => P (ε,z x)) (d x) x ∧ ‖P (ε,z x)‖ ≤ C ∧ ‖d x‖ ≤ ρ*C) ∧
      ∀ x ∈ costaGTBoundaryInterval, ∀ w ∈ costaGTBoundaryInterval,
        ‖d x-d w‖ ≤ (C*ρ*ρ^(α:ℝ))*|x-w|^(α:ℝ) := by
  obtain ⟨A,hA,B,e,he,hprofile⟩ := costaArticleBoundary_scaledProfile_first_order P hP α hα
  obtain ⟨D,hD,E,hjet⟩ := costaSmoothProfile_uniform_first_jet P hP
  obtain ⟨b,hb,hvalue⟩ := costaArticleBoundary_radialRoot_value_upper_uniform
  let C : ℝ := 1+D+68*A+16*(B:ℝ)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,min e (min b 1),by positivity,?_⟩
  intro ε hε hεsmall y hy radius hspec γ hγ t₀ c ρ hρ hρle v u n z dz d
  have hs : ε < e ∧ ε < b ∧ ε < 1 := by simpa [lt_min_iff] using hεsmall
  obtain ⟨hder,hholder⟩ := hprofile ε hε hs.1 y hy radius hspec hγ t₀ c ρ hρ hρle
  have hpi : 0 ≤ Real.pi⁻¹ ∧ Real.pi⁻¹ ≤ 1 := by
    constructor
    · positivity
    · have hh := Real.pi_gt_three
      exact (inv_le_one₀ (by linarith : 0 < Real.pi)).2 (by linarith)
  have hz (x : ℝ) : z x ∈ closedBall (0:ℂ) 2 := by
    have hh := hvalue ε hε hs.2.1 y hy radius hspec (c.parameterChart.symm (ρ*x))
    rw [Metric.mem_closedBall,dist_zero_right]
    change ‖Real.pi⁻¹ • γ (c.parameterChart.symm (ρ*x))‖ ≤ 2
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hpi.1]
    nlinarith [mul_nonneg (sub_nonneg.mpr hpi.2) (norm_nonneg (γ (c.parameterChart.symm (ρ*x))))]
  constructor
  · intro x hx
    obtain ⟨hd,hdb⟩ := hder x hx
    have hPbound := (hjet ε ⟨hε.le,hs.2.2.le⟩ (z x) (hz x) (z x) (hz x)).1
    refine ⟨hd,?_,?_⟩
    · exact hPbound.trans (by dsimp [C]; nlinarith [B.coe_nonneg])
    · exact hdb.trans (by dsimp [C]; nlinarith [B.coe_nonneg])
  · intro x hx w hw
    have hh := hholder x hx w hw
    have hρ1 : ρ ≤ 1 := hρle.trans (by norm_num)
    have hpow : ρ ≤ ρ^(α:ℝ) := Real.self_le_rpow_of_le_one hρ.le hρ1 (by exact_mod_cast hα)
    have hscale : ρ^2 ≤ ρ*ρ^(α:ℝ) := by nlinarith [mul_le_mul_of_nonneg_left hpow hρ.le]
    have hdist : 0 ≤ |x-w|^(α:ℝ) := by positivity
    have hc : 64*A+16*(B:ℝ) ≤ C := by dsimp [C]; nlinarith [hD.le,hA.le]
    have hcoeff : A*(ρ*(64*ρ))+(B:ℝ)*(ρ*4)*(ρ*4) ≤ C*ρ*ρ^(α:ℝ) := by
      have ha := mul_le_mul_of_nonneg_left hscale (show 0 ≤ 64*A+16*(B:ℝ) by positivity)
      have hb := mul_le_mul_of_nonneg_right hc (show 0 ≤ ρ*ρ^(α:ℝ) by positivity)
      nlinarith
    exact hh.trans (mul_le_mul_of_nonneg_right hcoeff hdist)

end SteklovLean.Costa
