module

public import SteklovLean.ChartOverlap
public import SteklovLean.Costa.SquareTorusCoordinates
public import SteklovLean.Costa.TorusHaarSymmetry

@[expose] public section

/-! Haar-preserving coordinates and the complex Fourier basis on the actual
Costa parameter torus. No assertion about the actual Laplacian is made here. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory
open scoped ENNReal ComplexConjugate

def costaSquareCircleHaarProbability : Measure (UnitAddTorus (Fin 2)) :=
  Measure.pi (fun _ : Fin 2 ↦ AddCircle.haarAddCircle)

instance costaSquareCircleHaarProbability_isProbabilityMeasure :
    IsProbabilityMeasure costaSquareCircleHaarProbability := by
  unfold costaSquareCircleHaarProbability
  infer_instance

instance costaSquareCircleHaarProbability_isAddHaarMeasure :
    Measure.IsAddHaarMeasure costaSquareCircleHaarProbability := by
  unfold costaSquareCircleHaarProbability
  infer_instance

lemma measurePreserving_costaSquareTorusCoordinates :
    MeasurePreserving costaSquareTorusCoordinates costaTorusHaarProbability
      costaSquareCircleHaarProbability := by
  exact costaSquareTorusCoordinates.measurePreserving
    continuous_costaSquareTorusCoordinates costaSquareTorusCoordinates_surjective (by simp)

lemma measurePreserving_costaSquareTorusCoordinates_symm :
    MeasurePreserving costaSquareTorusCoordinateHomeomorph.symm
      costaSquareCircleHaarProbability costaTorusHaarProbability := by
  exact measurePreserving_costaSquareTorusCoordinates.symm
    costaSquareTorusCoordinateHomeomorph.toMeasurableEquiv

abbrev CostaTorusComplexHaarL2 := Lp ℂ 2 costaTorusHaarProbability
abbrev CostaSquareCircleComplexL2 := Lp ℂ 2 costaSquareCircleHaarProbability

def costaSquareCoordinatesL2Pullback :
    CostaSquareCircleComplexL2 →ₗᵢ[ℂ] CostaTorusComplexHaarL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ costaSquareTorusCoordinates
    measurePreserving_costaSquareTorusCoordinates

def costaSquareCoordinatesL2InversePullback :
    CostaTorusComplexHaarL2 →ₗᵢ[ℂ] CostaSquareCircleComplexL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ costaSquareTorusCoordinateHomeomorph.symm
    measurePreserving_costaSquareTorusCoordinates_symm

lemma costaSquareCoordinatesL2Pullback_inverse (u : CostaTorusComplexHaarL2) :
    costaSquareCoordinatesL2Pullback (costaSquareCoordinatesL2InversePullback u) = u := by
  have h := Lp.compMeasurePreserving_comp_apply u
    measurePreserving_costaSquareTorusCoordinates_symm
    measurePreserving_costaSquareTorusCoordinates
  have he : costaSquareTorusCoordinateHomeomorph.symm ∘ costaSquareTorusCoordinates = id := by
    funext q
    exact costaSquareTorusCoordinateHomeomorph.symm_apply_apply q
  simpa only [he, Lp.compMeasurePreserving_id_apply] using! h.symm


def costaSquareCoordinatesL2Equiv :
    CostaSquareCircleComplexL2 ≃ₗᵢ[ℂ] CostaTorusComplexHaarL2 :=
  LinearIsometryEquiv.ofSurjective costaSquareCoordinatesL2Pullback
    (fun u ↦ ⟨costaSquareCoordinatesL2InversePullback u,
      costaSquareCoordinatesL2Pullback_inverse u⟩)

def costaHaarComplexFourierBasis :
    HilbertBasis (Fin 2 → ℤ) ℂ CostaTorusComplexHaarL2 :=
  HilbertBasis.ofRepr
    (costaSquareCoordinatesL2Equiv.symm.trans (UnitAddTorus.mFourierBasis (d := Fin 2)).repr)

set_option backward.isDefEq.respectTransparency false in
lemma costaHaarComplexFourierBasis_apply (n : Fin 2 → ℤ) :
    costaHaarComplexFourierBasis n =
      costaSquareCoordinatesL2Pullback (UnitAddTorus.mFourierLp 2 n) := by
  classical
  rw [← costaHaarComplexFourierBasis.repr_symm_single]
  dsimp only [costaHaarComplexFourierBasis]
  rw [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_symm, HilbertBasis.repr_symm_single]
  change costaSquareCoordinatesL2Equiv (UnitAddTorus.mFourierBasis n) = _
  rw [costaSquareCoordinatesL2Equiv, LinearIsometryEquiv.coe_ofSurjective]
  rw [UnitAddTorus.coe_mFourierBasis]

def costaComplexFourierCharacter (n : Fin 2 → ℤ) : C(CostaParameterTorus, ℂ) :=
  (UnitAddTorus.mFourier n).comp
    ⟨costaSquareTorusCoordinates, continuous_costaSquareTorusCoordinates⟩

lemma costaHaarComplexFourierBasis_ae (n : Fin 2 → ℤ) :
    costaHaarComplexFourierBasis n =ᵐ[costaTorusHaarProbability]
      costaComplexFourierCharacter n := by
  rw [costaHaarComplexFourierBasis_apply]
  have h := (UnitAddTorus.coeFn_mFourierLp 2 n).comp_tendsto
    measurePreserving_costaSquareTorusCoordinates.quasiMeasurePreserving.tendsto_ae
  exact (Lp.coeFn_compMeasurePreserving _
    measurePreserving_costaSquareTorusCoordinates).trans h


lemma costaHaarComplexFourierBasis_hasSum (u : CostaTorusComplexHaarL2) :
    HasSum (fun n ↦ costaHaarComplexFourierBasis.repr u n •
      costaHaarComplexFourierBasis n) u :=
  costaHaarComplexFourierBasis.hasSum_repr u

lemma costaComplexFourierCharacter_lift (n : Fin 2 → ℤ) (z : ℂ) :
    costaComplexFourierCharacter n (costaTorusProjection z) =
      Complex.exp (2 * Real.pi * Complex.I * n 0 * z.re) *
        Complex.exp (2 * Real.pi * Complex.I * n 1 * z.im) := by
  simp [costaComplexFourierCharacter, UnitAddTorus.mFourier,
    costaSquareTorusCoordinates_lift, costaPlaneUnitTorusCoordinates,
    Fin.prod_univ_two]

lemma costaHaarComplexFourierBasis_repr_integral (u : CostaTorusComplexHaarL2)
    (n : Fin 2 → ℤ) :
    costaHaarComplexFourierBasis.repr u n =
      ∫ q, conj (costaComplexFourierCharacter n q) * u q ∂costaTorusHaarProbability := by
  rw [HilbertBasis.repr_apply_apply, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [costaHaarComplexFourierBasis_ae n] with q hq
  simp only [hq, RCLike.inner_apply, mul_comm]


end SteklovLean.Costa
