module

public import SteklovLean.ConformalCovectorEnergy
public import SteklovLean.Costa.CostaIndexGlobalCutoff

@[expose] public section

/-! # Actual Costa gradient energy in conformal source charts

The actual Costa metric is conformal in its quotient-source coordinates. This
adapter rewrites the squared norm of the genuine metric gradient, including
its actual metric factor, as the Euclidean derivative norm in a preferred
manifold chart. It is an exact density identity on the actual carrier.
-/

noncomputable section
namespace SteklovLean.Costa

open Bundle Manifold
open scoped ContDiff Topology

local notation "J" => 𝓘(ℝ, ℂ)

local instance costaIndexSourceEnergyRiemannianBundle :
    RiemannianBundle (fun q : costaRegularTorusOpen => TangentSpace J q) :=
  costaIntrinsicRiemannianBundle

local instance costaIndexSourceEnergyContinuousRiemannianBundle :
    IsContinuousRiemannianBundle ℂ
      (fun q : costaRegularTorusOpen => TangentSpace J q) := by
  exact costaIntrinsicContinuousRiemannianBundle

/-- In any preferred Costa source chart, the true intrinsic gradient density
is the Euclidean squared derivative divided by the actual conformal metric
factor. -/
theorem costaIndex_grad_energy_density_eq_sourceChart
    (center p : costaRegularTorusOpen)
    (hp : p ∈ (chartAt ℂ center).source)
    (f : costaRegularTorusOpen → ℝ)
    (hf : ContMDiff J 𝓘(ℝ, ℝ) 1 f) :
    ‖SteklovLean.ContGrad.grad J f p‖ ^ 2 * costaConformalMetricFactor p =
      ‖fderiv ℝ (f ∘ (chartAt ℂ center).symm) ((chartAt ℂ center) p)‖ ^ 2 := by
  have he : ContMDiffOn J 𝓘(ℝ, ℂ) 1 (chartAt ℂ center)
      (chartAt ℂ center).source :=
    (contMDiffOn_costa_source_chart center).of_le (by norm_num)
  have hi : ContMDiffOn 𝓘(ℝ, ℂ) J 1 (chartAt ℂ center).symm
      (chartAt ℂ center).target :=
    (contMDiffOn_costa_source_chart_symm center).of_le (by norm_num)
  have hm (v w : TangentSpace J p) :
      inner ℝ (mfderiv J J (chartAt ℂ center) p v)
        (mfderiv J J (chartAt ℂ center) p w) =
        (costaConformalMetricFactor p)⁻¹ * inner ℝ v w :=
    costa_source_chart_conformal_metric center p hp v w
  have hphysical := SteklovLean.ConformalCovectorEnergy.physical_norm_sq
    J (chartAt ℂ center) he hi hp
    (inv_pos.mpr (costaConformalMetricFactor_pos p)) hm hf.contMDiffOn
  calc
    ‖SteklovLean.ContGrad.grad J f p‖ ^ 2 * costaConformalMetricFactor p =
        SteklovLean.Pointwise.dfNorm J f p ^ 2 * costaConformalMetricFactor p := by
          rw [SteklovLean.ContGrad.norm_grad]
    _ = ‖mvfderiv J f p‖ ^ 2 * costaConformalMetricFactor p := rfl
    _ = ((costaConformalMetricFactor p)⁻¹ *
          ‖fderiv ℝ (f ∘ (chartAt ℂ center).symm)
            ((chartAt ℂ center) p)‖ ^ 2) * costaConformalMetricFactor p := by
          rw [hphysical]
    _ = ‖fderiv ℝ (f ∘ (chartAt ℂ center).symm)
          ((chartAt ℂ center) p)‖ ^ 2 := by
        calc
          ((costaConformalMetricFactor p)⁻¹ *
              ‖fderiv ℝ (f ∘ (chartAt ℂ center).symm)
                ((chartAt ℂ center) p)‖ ^ 2) * costaConformalMetricFactor p =
              ((costaConformalMetricFactor p)⁻¹ * costaConformalMetricFactor p) *
                ‖fderiv ℝ (f ∘ (chartAt ℂ center).symm)
                  ((chartAt ℂ center) p)‖ ^ 2 := by ring
          _ = ‖fderiv ℝ (f ∘ (chartAt ℂ center).symm)
                ((chartAt ℂ center) p)‖ ^ 2 := by
              rw [inv_mul_cancel₀ (ne_of_gt (costaConformalMetricFactor_pos p)), one_mul]

/-- The previous identity specialized to the global smooth Costa index
cutoff. The scalar density remains the actual metric-gradient density on the
regular Costa carrier. -/
theorem costaIndexGlobalSmoothLogCutoff_grad_energy_density_eq_sourceChart
    (δ : ℝ) (hδ : 0 < δ) (hδone : δ < 1)
    (center p : costaRegularTorusOpen)
    (hp : p ∈ (chartAt ℂ center).source) :
    ‖SteklovLean.ContGrad.grad J (costaIndexGlobalSmoothLogCutoff δ) p‖ ^ 2 *
        costaConformalMetricFactor p =
      ‖fderiv ℝ (costaIndexGlobalSmoothLogCutoff δ ∘
          (chartAt ℂ center).symm) ((chartAt ℂ center) p)‖ ^ 2 := by
  exact costaIndex_grad_energy_density_eq_sourceChart center p hp
    (costaIndexGlobalSmoothLogCutoff δ)
    ((costaIndexGlobalSmoothLogCutoff_contMDiff δ hδ hδone).of_le (by norm_num))

end SteklovLean.Costa
