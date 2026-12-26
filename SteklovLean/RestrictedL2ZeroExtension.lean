module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Function.L2Space

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.WeakDeriv
end SteklovLean.WeakDeriv

@[expose] public section

/-!
# Isometric zero extension of restricted L² classes

The class-level construction works over real and complex scalars.
Zero extension changes the measure from μ.restrict K to μ and preserves the L²
norm exactly. Weak identities transfer only on their stated test domain. This
does not assert differentiability across any physical boundary of that domain.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal

namespace SteklovLean.RestrictedL2ZeroExtension

section Classes

variable {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α] (μ : Measure α) {K : Set α} (hK : MeasurableSet K)

def extendedClass (f : Lp 𝕜 2 (μ.restrict K)) : Lp 𝕜 2 μ :=
  ((memLp_indicator_iff_restrict hK.nullMeasurableSet).mpr (Lp.memLp f)).toLp (K.indicator f)

theorem extendedClass_coe_ae (f : Lp 𝕜 2 (μ.restrict K)) :
    (extendedClass μ hK f : α → 𝕜) =ᵐ[μ] K.indicator f :=
  ((memLp_indicator_iff_restrict hK.nullMeasurableSet).mpr (Lp.memLp f)).coeFn_toLp

/-- Extension by zero is a linear isometry from the restricted L² space. -/
def zeroExtension : Lp 𝕜 2 (μ.restrict K) →ₗᵢ[𝕜] Lp 𝕜 2 μ where
  toFun := extendedClass μ hK
  map_add' f g := by
    apply Lp.ext
    have hfg := (ae_restrict_iff' hK).mp (Lp.coeFn_add f g)
    filter_upwards [extendedClass_coe_ae μ hK (f + g), extendedClass_coe_ae μ hK f,
      extendedClass_coe_ae μ hK g, Lp.coeFn_add (extendedClass μ hK f) (extendedClass μ hK g),
      hfg] with x hsum hf hg hadd hfgx
    rw [hsum, hadd, Pi.add_apply, hf, hg]
    by_cases hx : x ∈ K
    · simpa only [indicator_of_mem hx, Pi.add_apply] using hfgx hx
    · simp only [indicator_of_notMem hx, zero_add]
  map_smul' c f := by
    apply Lp.ext
    have hcf := (ae_restrict_iff' hK).mp (Lp.coeFn_smul c f)
    filter_upwards [extendedClass_coe_ae μ hK (c • f), extendedClass_coe_ae μ hK f,
      Lp.coeFn_smul c (extendedClass μ hK f), hcf] with x hsmul hf hmul hcfx
    change extendedClass μ hK (c • f) x = (c • extendedClass μ hK f) x
    rw [hsmul, hmul, Pi.smul_apply, hf]
    by_cases hx : x ∈ K
    · simpa only [indicator_of_mem hx, Pi.smul_apply] using hcfx hx
    · simp only [indicator_of_notMem hx, smul_zero]
  norm_map' f := by
    change ‖extendedClass μ hK f‖ = ‖f‖
    rw [extendedClass, Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hK.nullMeasurableSet, Lp.norm_def]

/-- The extended class is the indicator of any actual restricted
representative, almost everywhere for the full measure. -/
theorem zeroExtension_coe_ae (f : Lp 𝕜 2 (μ.restrict K)) {g : α → 𝕜}
    (hfg : (f : α → 𝕜) =ᵐ[μ.restrict K] g) :
    (zeroExtension μ hK f : α → 𝕜) =ᵐ[μ] K.indicator g :=
  (extendedClass_coe_ae μ hK f).trans ((ae_eq_restrict_iff_indicator_ae_eq hK).mp hfg)


end Classes

open WeakDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] (μ : Measure E) {K : Set E} (hK : MeasurableSet K)


end SteklovLean.RestrictedL2ZeroExtension
