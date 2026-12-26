module

public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import SteklovLean.Costa.ArticleRobinShiftedBoundedness

@[expose] public section

/-! Separation of the positive shift in the actual Costa variational form. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory
open scoped NNReal

/-- Unshifted interior pairing in flat Costa coordinates. -/
def costaArticlePhysicalHoleJacobiPairingDensity
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleCarrier ε) : ℝ :=
  (u.val.2.1 q 1) * (v.val.2.1 q 1) +
    (u.val.2.1 q Complex.I) * (v.val.2.1 q Complex.I) -
    costaPhysicalHolePotential ε q *
      costaPhysicalHoleWeightedSourceValue hHM ε hε α u q *
      costaPhysicalHoleWeightedSourceValue hHM ε hε α v q

theorem costaArticlePhysicalHoleShiftedInteriorPairingDensity_eq
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleCarrier ε) :
    costaArticlePhysicalHoleShiftedInteriorPairingDensity hHM ε hε α u v q =
      costaArticlePhysicalHoleJacobiPairingDensity hHM ε hε α u v q +
        (costaCompactifiedPotentialSup + 1) *
          costaPhysicalHoleWeightedSourceValue hHM ε hε α u q *
          costaPhysicalHoleWeightedSourceValue hHM ε hε α v q := by
  unfold costaArticlePhysicalHoleShiftedInteriorPairingDensity
    costaArticlePhysicalHoleJacobiPairingDensity
  ring

theorem costaArticlePhysicalHoleJacobiPairingDensity_integrable
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u v : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    Integrable (costaArticlePhysicalHoleJacobiPairingDensity hHM ε hε α u v)
      (costaPhysicalHoleFlatAreaMeasure ε) := by
  letI : IsFiniteMeasure (costaPhysicalHoleFlatAreaMeasure ε) :=
    costaPhysicalHoleFlatAreaMeasure_isFinite ε
  have hu (w : ℂ) : Continuous (fun q : CostaPhysicalHoleCarrier ε => u.val.2.1 q w) :=
    (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp u.val.2.1.continuous
  have hv (w : ℂ) : Continuous (fun q : CostaPhysicalHoleCarrier ε => v.val.2.1 q w) :=
    (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp v.val.2.1.continuous
  have hval := costaPhysicalHoleWeightedSourceValue_continuous hHM ε hε α
  have hc : Continuous
      (costaArticlePhysicalHoleJacobiPairingDensity hHM ε hε α u v) :=
    ((hu 1).mul (hv 1) |>.add ((hu Complex.I).mul (hv Complex.I))).sub
      (((costaPhysicalHolePotential ε).continuous.mul (hval u)).mul (hval v))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The positive shift contributes exactly the flat-area mass pairing. -/
theorem costaArticlePhysicalHoleShiftedPairing_split
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM) (α : ℝ≥0)
    (u v : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaArticlePhysicalHoleShiftedPairing hHM ε hε hεatlas α u v =
      (∫ q, costaArticlePhysicalHoleJacobiPairingDensity hHM ε hε α u v q
        ∂costaPhysicalHoleFlatAreaMeasure ε) +
      (costaCompactifiedPotentialSup + 1) *
        (∫ q, costaPhysicalHoleWeightedSourceValue hHM ε hε α u q *
          costaPhysicalHoleWeightedSourceValue hHM ε hε α v q
            ∂costaPhysicalHoleFlatAreaMeasure ε) +
      (∫ q, costaArticlePhysicalHoleShiftedBoundaryPairingDensity
        hHM ε hε hεatlas α u v q ∂costaPhysicalHoleBoundaryRiemannianMeasure
          hHM ε hε hεatlas) := by
  let μ := costaPhysicalHoleFlatAreaMeasure ε
  letI : IsFiniteMeasure μ := costaPhysicalHoleFlatAreaMeasure_isFinite ε
  let U := costaPhysicalHoleWeightedSourceValue hHM ε hε α u
  let V := costaPhysicalHoleWeightedSourceValue hHM ε hε α v
  have hUV : Integrable (fun q => U q * V q) μ :=
    (U.continuous.mul V.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hJ := costaArticlePhysicalHoleJacobiPairingDensity_integrable hHM ε hε α u v
  unfold costaArticlePhysicalHoleShiftedPairing
  congr 1
  have he : costaArticlePhysicalHoleShiftedInteriorPairingDensity hHM ε hε α u v =
      fun q => costaArticlePhysicalHoleJacobiPairingDensity hHM ε hε α u v q +
        (costaCompactifiedPotentialSup + 1) * (U q * V q) := by
    funext q
    rw [costaArticlePhysicalHoleShiftedInteriorPairingDensity_eq]
    ring
  rw [he, integral_add hJ (hUV.const_mul _), integral_const_mul]

/-- The integration-by-parts identity needed on a fixed hole. The inputs
are the actual Jacobi and Robin readings. The predicate is stated for classical sources and tests. -/
def costaArticlePhysicalHoleGreenIdentity
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (f : C(CostaPhysicalHoleCarrier ε, ℝ))
    (g : C(CostaPhysicalHoleBoundary ε, ℝ)) : Prop :=
  ∀ v : CostaPhysicalHoleWeightedSource hHM ε hε α,
    (∫ q, ((u.val.2.1 q 1) * (v.val.2.1 q 1) +
      (u.val.2.1 q Complex.I) * (v.val.2.1 q Complex.I))
        ∂costaPhysicalHoleFlatAreaMeasure ε) =
      -(∫ q, (f q - costaPhysicalHolePotential ε q *
        costaPhysicalHoleWeightedSourceValue hHM ε hε α u q) *
          costaPhysicalHoleWeightedSourceValue hHM ε hε α v q
            ∂costaPhysicalHoleFlatAreaMeasure ε) +
      ∫ q, Real.exp (costaConformalLogFactor
          (costaPhysicalBoundaryToRegular hHM ε hεatlas q)) *
        (g q - ε⁻¹ * costaWeightedSourceBoundaryValue hHM ε hε α u q) *
        costaWeightedSourceBoundaryValue hHM ε hε α v q
          ∂costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas

/-- Green's identity converts the unshifted readings to the shifted weak
form with the same Robin datum and the shifted volume datum. -/
theorem costaArticlePhysicalHoleShiftedPairing_of_green
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM) (α : ℝ≥0)
    (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (f : C(CostaPhysicalHoleCarrier ε, ℝ))
    (g : C(CostaPhysicalHoleBoundary ε, ℝ))
    (hgreen : costaArticlePhysicalHoleGreenIdentity hHM ε hε hεatlas α u f g) :
    costaArticlePhysicalHoleShiftedPairing hHM ε hε hεatlas α u v =
      (∫ q, ((costaCompactifiedPotentialSup + 1) *
        costaPhysicalHoleWeightedSourceValue hHM ε hε α u q - f q) *
        costaPhysicalHoleWeightedSourceValue hHM ε hε α v q
          ∂costaPhysicalHoleFlatAreaMeasure ε) +
      ∫ q, Real.exp (costaConformalLogFactor
        (costaPhysicalBoundaryToRegular hHM ε hεatlas q)) * g q *
        costaWeightedSourceBoundaryValue hHM ε hε α v q
          ∂costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas := by
  let μ := costaPhysicalHoleFlatAreaMeasure ε
  let ν := costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas
  letI : IsFiniteMeasure μ := costaPhysicalHoleFlatAreaMeasure_isFinite ε
  letI : IsFiniteMeasure ν := costaPhysicalHoleBoundaryRiemannianMeasure_isFinite hHM ε hε hεatlas
  let U := costaPhysicalHoleWeightedSourceValue hHM ε hε α u
  let V := costaPhysicalHoleWeightedSourceValue hHM ε hε α v
  let b := costaWeightedSourceBoundaryValue hHM ε hε α u
  let c := costaWeightedSourceBoundaryValue hHM ε hε α v
  let e : C(CostaPhysicalHoleBoundary ε, ℝ) :=
    costaArticlePhysicalHoleShiftedRobinExponential hHM ε hε hεatlas
  let W : ℝ := costaCompactifiedPotentialSup + 1
  let D := fun q : CostaPhysicalHoleCarrier ε =>
    (u.val.2.1 q 1) * (v.val.2.1 q 1) +
      (u.val.2.1 q Complex.I) * (v.val.2.1 q Complex.I)
  have hD : Continuous D := by
    have hu (w : ℂ) : Continuous (fun q : CostaPhysicalHoleCarrier ε => u.val.2.1 q w) :=
      (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp u.val.2.1.continuous
    have hv (w : ℂ) : Continuous (fun q : CostaPhysicalHoleCarrier ε => v.val.2.1 q w) :=
      (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp v.val.2.1.continuous
    exact ((hu 1).mul (hv 1)).add ((hu _).mul (hv _))
  let P := costaPhysicalHolePotential ε
  have hint {F : CostaPhysicalHoleCarrier ε → ℝ} (hF : Continuous F) : Integrable F μ :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hbint {F : CostaPhysicalHoleBoundary ε → ℝ} (hF : Continuous F) : Integrable F ν :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h0 := hint ((f.continuous.sub (P.continuous.mul U.continuous)).mul V.continuous)
  have h1 := hint (((continuous_const : Continuous (fun _ : CostaPhysicalHoleCarrier ε => W)).sub
      P.continuous).mul U.continuous |>.mul V.continuous)
  have h2 := hbint ((e.continuous.mul
    (g.continuous.sub ((continuous_const : Continuous (fun _ : CostaPhysicalHoleBoundary ε => ε⁻¹)).mul b.continuous))).mul c.continuous)
  have h3 := hbint ((e.continuous.mul (continuous_const : Continuous (fun _ : CostaPhysicalHoleBoundary ε => ε⁻¹))).mul (b.continuous.mul c.continuous))
  have h4 := hbint ((e.continuous.mul g.continuous).mul c.continuous)
  have hG : ∫ q, D q ∂μ = -(∫ q, (f q - P q * U q) * V q ∂μ) +
      ∫ q, e q * (g q - ε⁻¹ * b q) * c q ∂ν := hgreen v
  change (∫ q, (D q + (W - P q) * U q * V q) ∂μ) +
      (∫ q, ε⁻¹ * e q * b q * c q ∂ν) =
    (∫ q, (W * U q - f q) * V q ∂μ) + ∫ q, e q * g q * c q ∂ν
  have hi : (∫ q, (W * U q - f q) * V q ∂μ) =
      (∫ q, (W - P q) * U q * V q ∂μ) -
      (∫ q, (f q - P q * U q) * V q ∂μ) := by
    have h1' : Integrable (fun q => (W - P q) * U q * V q) μ := h1
    have h0' : Integrable (fun q => (f q - P q * U q) * V q) μ := h0
    rw [← integral_sub h1' h0']
    apply integral_congr_ae
    filter_upwards [] with q
    skip
    ring
  have hb : (∫ q, e q * (g q - ε⁻¹ * b q) * c q ∂ν) +
      (∫ q, ε⁻¹ * e q * b q * c q ∂ν) = ∫ q, e q * g q * c q ∂ν := by
    have h5 := hbint (((continuous_const : Continuous (fun _ : CostaPhysicalHoleBoundary ε => ε⁻¹)).mul
      e.continuous |>.mul b.continuous).mul c.continuous)
    change Integrable (fun q => ε⁻¹ * e q * b q * c q) ν at h5
    change Integrable (fun q => e q * (g q - ε⁻¹ * b q) * c q) ν at h2
    rw [← integral_add h2 h5]
    apply integral_congr_ae
    filter_upwards [] with q
    ring
  change Integrable (fun q => (W - P q) * U q * V q) μ at h1
  rw [integral_add (hint hD) h1, hG, hi]
  linarith

end SteklovLean.Costa
