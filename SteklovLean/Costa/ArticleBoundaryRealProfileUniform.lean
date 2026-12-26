module

public import SteklovLean.Costa.ArticleBoundaryProfileUniform
public import SteklovLean.Costa.ScaledComplexFrameFirstOrder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric Complex
open scoped NNReal ContDiff Topology
set_option maxHeartbeats 10000000

/-- Uniform first-order controls for a smooth real profile on each actual
article radial-root boundary chart. -/
theorem costaArticleBoundary_scaledRealProfile_uniform_first_order
    (P : ℝ × ℂ → ℝ) (hP : ContDiff ℝ ∞ P) (α : ℝ≥0) (hα : α ≤ 1) :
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
      let f : ℝ → ℝ := fun x => P (ε,Real.pi⁻¹ • γ (c.parameterChart.symm (ρ*x)))
      ∃ d : ℝ → ℝ,
        (∀ x ∈ costaGTBoundaryInterval,
          HasDerivAt f (d x) x ∧ |f x| ≤ C ∧ |d x| ≤ ρ*C) ∧
        ∀ x ∈ costaGTBoundaryInterval, ∀ w ∈ costaGTBoundaryInterval,
          |d x-d w| ≤ (C*ρ*ρ^(α:ℝ))*|x-w|^(α:ℝ) := by
  let Pc : ℝ × ℂ → ℂ := fun p => (P p : ℂ)
  have hPc : ContDiff ℝ ∞ Pc := Complex.ofRealCLM.contDiff.comp hP
  obtain ⟨C,hC,δ,hδ,hprofile⟩ := costaArticleBoundary_scaledProfile_uniform_first_order Pc hPc α hα
  have hL : ‖Complex.reCLM‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z
    simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm z
  refine ⟨C,hC,δ,hδ,?_⟩
  intro ε hε he y hy radius hspec γ hγ t₀ c ρ hρ hρle f
  let v := ‖deriv γ t₀‖
  let u : ℂ := v⁻¹ • deriv γ t₀
  let n := Complex.I*u
  let z : ℝ → ℂ := fun x => Real.pi⁻¹ • γ (c.parameterChart.symm (ρ*x))
  let dz : ℝ → ℂ := fun x => Real.pi⁻¹ • (ρ • (v • u+(v*deriv c.graphFunction (ρ*x)) • n))
  let fc : ℝ → ℂ := fun x => Pc (ε,z x)
  let dc : ℝ → ℂ := fun x => fderiv ℝ Pc (ε,z x) (0,dz x)
  obtain ⟨hder,hholder⟩ := hprofile ε hε he y hy radius hspec hγ t₀ c ρ hρ hρle
  have hfirst : ∀ x ∈ costaGTBoundaryInterval,
      HasDerivAt fc (dc x) x ∧ ‖fc x‖ ≤ C ∧ ‖dc x‖ ≤ ρ*C := hder
  have hhold : ∀ x ∈ costaGTBoundaryInterval, ∀ w ∈ costaGTBoundaryInterval,
      ‖dc x-dc w‖ ≤ (C*ρ*ρ^(α:ℝ))*|x-w|^(α:ℝ) := hholder
  obtain ⟨hf,hfh⟩ := costaScaledComplexFrame_first_order costaGTBoundaryInterval (α:ℝ) ρ C 1
    hρ.le hC.le (by norm_num) Complex.reCLM hL fc dc hfirst hhold
  refine ⟨fun x => Complex.reCLM (dc x),?_,?_⟩
  · intro x hx
    simpa [fc,Pc,f,z] using hf x hx
  · intro x hx w hw
    simpa using hfh x hx w hw

end SteklovLean.Costa
