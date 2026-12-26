module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
# The radial logarithmic cutoff energy

The index argument uses a logarithmic cutoff near the Costa saddle. This file
isolates its exact Euclidean radial energy calculation. It does not identify
the induced area measure on the Costa graph with planar polar measure.
-/

noncomputable section

namespace SteklovLean.Costa

open Filter Set intervalIntegral
open scoped Topology

/-- The article's logarithmic cutoff as a function of the ambient radius. -/
def costaIndexLogCutoff (δ r : ℝ) : ℝ :=
  if r ≤ δ ^ 2 then 0
  else if r ≤ δ then Real.log (r / δ ^ 2) / Real.log (1 / δ)
  else 1

/-- On the open annulus, the logarithmic cutoff has the expected derivative. -/
theorem costaIndexLogCutoff_hasDerivAt
    (δ r : ℝ) (hδ : 0 < δ) (hδone : δ < 1)
    (hinner : δ ^ 2 < r) (houter : r < δ) :
    HasDerivAt (costaIndexLogCutoff δ)
      (1 / (r * Real.log (1 / δ))) r := by
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hδ2δ : δ ^ 2 < δ := by nlinarith
  have hrecip : 1 < δ⁻¹ := (one_lt_inv₀ hδ).2 hδone
  have hlog : 0 < Real.log (1 / δ) := by
    simpa only [one_div] using Real.log_pos hrecip
  have hlocal : (fun x => costaIndexLogCutoff δ x) =ᶠ[𝓝 r]
      (fun x => Real.log (x / δ ^ 2) / Real.log (1 / δ)) := by
    filter_upwards [Ioo_mem_nhds hinner houter] with x hx
    simp [costaIndexLogCutoff, not_le.mpr hx.1, hx.2.le]
  have hdiv : HasDerivAt (fun x : ℝ => x / δ ^ 2) (1 / δ ^ 2) r := by
    simpa only [one_div, id_eq] using (hasDerivAt_id r).div_const (δ ^ 2)
  have hbase : HasDerivAt (fun x : ℝ => Real.log (x / δ ^ 2) /
      Real.log (1 / δ))
      (((r / δ ^ 2)⁻¹ * (1 / δ ^ 2)) / Real.log (1 / δ)) r := by
    have hrpos : 0 < r := lt_trans hδ2 hinner
    exact ((Real.hasDerivAt_log (ne_of_gt (div_pos hrpos hδ2))).comp r hdiv).div_const _
  have hderiv : ((r / δ ^ 2)⁻¹ * (1 / δ ^ 2)) / Real.log (1 / δ) =
      1 / (r * Real.log (1 / δ)) := by
    field_simp [ne_of_gt hδ2, ne_of_gt hinner, ne_of_gt hlog]
  rw [hderiv] at hbase
  exact hbase.congr_of_eventuallyEq hlocal

/-- The squared radial derivative of the article cutoff, weighted by the
Euclidean polar Jacobian `r`, has exact energy `1 / log (1 / δ)`. -/
theorem costaIndexLogCutoff_radial_energy
    (δ : ℝ) (hδ : 0 < δ) (hδone : δ < 1) :
    (∫ r in δ ^ 2..δ,
      (1 / (r * Real.log (1 / δ))) ^ 2 * r) = 1 / Real.log (1 / δ) := by
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hδ2δ : δ ^ 2 < δ := by nlinarith
  have hrecip : 1 < δ⁻¹ := (one_lt_inv₀ hδ).2 hδone
  have hlog : 0 < Real.log (1 / δ) := by
    simpa only [one_div] using Real.log_pos hrecip
  have hlogratio : Real.log (δ / δ ^ 2) = Real.log (1 / δ) := by
    calc
      Real.log (δ / δ ^ 2) = Real.log δ - Real.log (δ ^ 2) :=
        Real.log_div hδ.ne' (pow_ne_zero 2 hδ.ne')
      _ = -Real.log δ := by rw [Real.log_pow]; ring
      _ = Real.log (1 / δ) := by
        rw [show (1 : ℝ) / δ = δ⁻¹ by simp, Real.log_inv]
  calc
    (∫ r in δ ^ 2..δ, (1 / (r * Real.log (1 / δ))) ^ 2 * r) =
        ∫ r in δ ^ 2..δ, (Real.log (1 / δ))⁻¹ ^ 2 * r⁻¹ := by
          apply integral_congr
          intro r hr
          have hrpos : 0 < r := by
            rw [uIcc_of_le hδ2δ.le] at hr
            exact lt_of_lt_of_le hδ2 hr.1
          field_simp [ne_of_gt hrpos, ne_of_gt hlog]
    _ = (Real.log (1 / δ))⁻¹ ^ 2 *
        (∫ r in δ ^ 2..δ, r⁻¹) := by rw [intervalIntegral.integral_const_mul]
    _ = (Real.log (1 / δ))⁻¹ ^ 2 * Real.log (1 / δ) := by
          rw [integral_inv_of_pos hδ2 hδ, hlogratio]
    _ = 1 / Real.log (1 / δ) := by
          field_simp [ne_of_gt hlog]

/-- As the hole radius tends to zero, the radial logarithmic cutoff energy
tends to zero. This is the Euclidean zero-capacity limit used in the index
argument. -/
theorem costaIndexLogCutoff_radial_energy_tendsto_zero :
    Tendsto (fun δ : ℝ => 1 / Real.log (1 / δ)) (𝓝[>] 0) (𝓝 0) := by
  have hlog : Tendsto (fun δ : ℝ => Real.log (δ⁻¹)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  convert hlog.inv_tendsto_atTop using 1
  funext δ
  simp [one_div]

end SteklovLean.Costa


