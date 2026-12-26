module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# The Euclidean inverse-square energy of a planar annulus

This is the radial integral that controls the local graph-coordinate upper
bound for the Costa logarithmic cutoff. The computation keeps both annular
radii explicit.
-/

noncomputable section

namespace SteklovLean.Costa

open MeasureTheory Set intervalIntegral

/-- Integrating the inverse-square radial weight over a planar annulus gives
the logarithmic radial integral, with the full angular factor `2π`. -/
theorem costaIndex_inv_norm_sq_planar_annulus_integral
    (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    (∫ z : ℂ, if a < ‖z‖ ∧ ‖z‖ < b then
        (‖z‖ ^ 2)⁻¹ else 0) =
      2 * Real.pi * Real.log (b / a) := by
  have hb : 0 < b := lt_trans ha hab
  let A : Set ℝ := {r | a < r ∧ r < b}
  calc
    (∫ z : ℂ, if a < ‖z‖ ∧ ‖z‖ < b then (‖z‖ ^ 2)⁻¹ else 0) =
        ∫ p in Complex.polarCoord.target,
          p.1 * (if a < |p.1| ∧ |p.1| < b then (|p.1| ^ 2)⁻¹ else 0) := by
      rw [← Complex.integral_comp_polarCoord_symm]
      congr 1
      funext p
      simp only [Complex.norm_polarCoord_symm, smul_eq_mul]
    _ = ∫ p in A ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1⁻¹ := by
      rw [Complex.polarCoord_target]
      have hA : MeasurableSet A := by
        dsimp [A]
        exact measurableSet_Ioo
      have hAprod : MeasurableSet (A ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
        hA.prod measurableSet_Ioo
      have hRect :
          (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) ∩
              (A ×ˢ Set.Ioo (-Real.pi) Real.pi) =
            A ×ˢ Set.Ioo (-Real.pi) Real.pi := by
        apply Set.inter_eq_right.mpr
        rintro ⟨r, θ⟩ ⟨hrA, hθ⟩
        exact ⟨lt_trans ha hrA.1, hθ⟩
      calc
        _ = ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
            (A ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
              (fun p : ℝ × ℝ => p.1⁻¹) p := by
              apply setIntegral_congr_fun
                (measurableSet_Ioi.prod measurableSet_Ioo)
              intro p hp
              have hp0 : 0 < p.1 := hp.1
              have hθ : p.2 ∈ Set.Ioo (-Real.pi) Real.pi := hp.2
              by_cases hAp : p.1 ∈ A
              · have hpa : a < p.1 := hAp.1
                have hpb : p.1 < b := hAp.2
                have hrect : p ∈ A ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hAp, hθ⟩
                simp only [Set.indicator_of_mem hrect, abs_of_pos hp0]
                split_ifs with hcond
                · field_simp [ne_of_gt hp0]
                · exact False.elim (hcond ⟨hpa, hpb⟩)
              · have hnot : ¬ (a < p.1 ∧ p.1 < b) := by
                  simpa [A] using hAp
                have hrect : p ∉ A ×ˢ Set.Ioo (-Real.pi) Real.pi := by
                  exact fun hp' => hAp hp'.1
                rw [Set.indicator_of_notMem hrect]
                simp [abs_of_pos hp0, hnot]
        _ = ∫ p in (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) ∩
            (A ×ˢ Set.Ioo (-Real.pi) Real.pi),
            p.1⁻¹ := by
              rw [setIntegral_indicator hAprod]
        _ = ∫ p in A ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1⁻¹ := by
              rw [hRect]
    _ = (∫ r in Set.Ioo a b, r⁻¹) *
        ∫ θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) := by
      have hAeq : A = Set.Ioo a b := by
        ext r
        simp [A]
      rw [hAeq]
      calc
        (∫ z in Set.Ioo a b ×ˢ Set.Ioo (-Real.pi) Real.pi,
            z.1⁻¹ ∂(volume : Measure ℝ).prod volume) =
            ∫ z in Set.Ioo a b ×ˢ Set.Ioo (-Real.pi) Real.pi,
              z.1⁻¹ * (1 : ℝ) ∂(volume : Measure ℝ).prod volume := by
                congr 1
                funext z
                ring
        _ = (∫ r in Set.Ioo a b, r⁻¹) *
            ∫ θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) := by
              rw [← setIntegral_prod_mul]
    _ = Real.log (b / a) * (2 * Real.pi) := by
      rw [show (∫ r in Set.Ioo a b, r⁻¹) = ∫ r in a..b, r⁻¹ by
        rw [← integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hab.le],
        integral_inv_of_pos ha hb]
      rw [show (∫ θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ)) = 2 * Real.pi by
        rw [MeasureTheory.integral_const]
        simp only [smul_eq_mul, measureReal_restrict_apply MeasurableSet.univ,
          Set.univ_inter, Real.volume_real_Ioo_of_le (a := -Real.pi) (b := Real.pi)
            (by linarith [Real.pi_pos])]
        ring
      ]
    _ = 2 * Real.pi * Real.log (b / a) := by ring

end SteklovLean.Costa


