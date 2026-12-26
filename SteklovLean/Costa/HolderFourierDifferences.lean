module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Costa.ClosedLaplacianFourier

@[expose] public section

/-! Actual continuous Fourier integrals and translation cancellation on the
Costa Haar torus, preparing Holder elliptic regularity. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory
open scoped NNReal ComplexConjugate

lemma costaComplexFourierCharacter_phase (n : Fin 2 → ℤ) (z : ℂ) :
    costaComplexFourierCharacter n (costaTorusProjection z) = Complex.exp (costaFourierPhase n z) :=
  congrFun (costaComplexFourierCharacter_cover_exp n) z

lemma costaComplexFourierCharacter_add (n : Fin 2 → ℤ) (a q : CostaParameterTorus) :
    costaComplexFourierCharacter n (a + q) =
      costaComplexFourierCharacter n a * costaComplexFourierCharacter n q := by
  refine Quotient.inductionOn₂ a q ?_
  intro z w
  change costaComplexFourierCharacter n (costaTorusProjection (z + w)) =
    costaComplexFourierCharacter n (costaTorusProjection z) * costaComplexFourierCharacter n (costaTorusProjection w)
  simp only [costaComplexFourierCharacter_phase, map_add, Complex.exp_add]

lemma costaComplexFourierCharacter_norm (n : Fin 2 → ℤ) (q : CostaParameterTorus) :
    ‖costaComplexFourierCharacter n q‖ = 1 := by
  refine Quotient.inductionOn q ?_
  intro z
  change ‖costaComplexFourierCharacter n (costaTorusProjection z)‖ = 1
  rw [costaComplexFourierCharacter_lift, norm_mul, Complex.norm_exp, Complex.norm_exp]
  simp


def costaContinuousFourierIntegral (n : Fin 2 → ℤ) (f : C(CostaParameterTorus, ℝ)) : ℂ :=
  ∫ q, conj (costaComplexFourierCharacter n q) * (f q : ℂ) ∂costaTorusHaarProbability

lemma costaContinuousFourierIntegral_actual (n : Fin 2 → ℤ) (f : C(CostaParameterTorus, ℝ)) :
    costaContinuousFourierIntegral n f =
      costaRealHaarFourierCoefficients (costaContinuousToHaarL2 f) n := by
  change _ = costaHaarComplexFourierBasis.repr (costaHaarL2Complexification (costaContinuousToHaarL2 f)) n
  rw [costaHaarComplexFourierBasis_repr_integral]
  apply integral_congr_ae
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (costaContinuousToHaarL2 f),
    costaContinuousToHaarL2_coeFn f] with q hq hf
  change costaHaarL2Complexification (costaContinuousToHaarL2 f) q =
    ((costaContinuousToHaarL2 f) q : ℂ) at hq
  rw [hq, hf]


lemma costaFourierShiftIntegrand_integrable (n : Fin 2 → ℤ)
    (f : C(CostaParameterTorus, ℝ)) (a : CostaParameterTorus) :
    Integrable (fun q ↦ conj (costaComplexFourierCharacter n q) * (f (a + q) : ℂ))
      costaTorusHaarProbability := by
  apply Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
  exact (costaComplexFourierCharacter n).continuous.star.mul
    (Complex.continuous_ofReal.comp (f.continuous.comp (continuous_const.add continuous_id)))


end SteklovLean.Costa
