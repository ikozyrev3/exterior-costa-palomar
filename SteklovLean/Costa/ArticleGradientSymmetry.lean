module

public import SteklovLean.Costa.ArticlePhysicalMeasureSymmetry
public import SteklovLean.Costa.ArticleRobinShiftedForm
public import SteklovLean.Costa.PhysicalHoleRobinCovariance

@[expose] public section

/-! Invariance of the actual interior energy density under raw pullback. -/
noncomputable section
set_option maxHeartbeats 800000
namespace SteklovLean.Costa
open Complex
open scoped NNReal

lemma costaComplexCovectorGradientVector_precompose
    (S : ℂ ≃ₗᵢ[ℝ] ℂ) (B : ℂ →L[ℝ] ℝ) :
    complexCovectorGradientVector (B.comp S.toContinuousLinearMap) =
      S.symm (complexCovectorGradientVector B) := by
  simpa using complexCovectorGradientVector_comp_isometry S.symm B

lemma costaCovectorPairing_eq_inner (A B : ℂ →L[ℝ] ℝ) :
    A 1 * B 1 + A I * B I =
      inner ℝ (complexCovectorGradientVector A) (complexCovectorGradientVector B) := by
  rw [complexCovectorGradientVector_apply A 1, complexCovectorGradientVector_apply B 1,
    complexCovectorGradientVector_apply A I, complexCovectorGradientVector_apply B I]
  simp [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma costaCovectorPairing_precompose (S : ℂ ≃ₗᵢ[ℝ] ℂ) (A B : ℂ →L[ℝ] ℝ) :
    (A.comp S.toContinuousLinearMap) 1 * (B.comp S.toContinuousLinearMap) 1 +
      (A.comp S.toContinuousLinearMap) I * (B.comp S.toContinuousLinearMap) I =
    A 1 * B 1 + A I * B I := by
  rw [costaCovectorPairing_eq_inner, costaCovectorPairing_eq_inner,
    costaComplexCovectorGradientVector_precompose, costaComplexCovectorGradientVector_precompose,
    S.symm.inner_map_map]

theorem costaArticlePhysicalHoleShiftedInteriorDensity_pullback
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (e : costaArticleSymmetryGroup)
    (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleCarrier ε) :
    costaArticlePhysicalHoleShiftedInteriorPairingDensity hHM ε hε α
      (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e u)
      (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e v) q =
    costaArticlePhysicalHoleShiftedInteriorPairingDensity hHM ε hε α u v
      (costaPhysicalHoleAction ε e q) := by
  have hu := costaPhysicalHoleWeightedSourceValuePullback_eq hHM ε hε α e u
  have hv := costaPhysicalHoleWeightedSourceValuePullback_eq hHM ε hε α e v
  change costaPhysicalHoleWeightedSourceValue hHM ε hε α
    (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e u) = _ at hu
  change costaPhysicalHoleWeightedSourceValue hHM ε hε α
    (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e v) = _ at hv
  have huq := congrArg (fun f : C(CostaPhysicalHoleCarrier ε, ℝ) => f q) hu
  have hvq := congrArg (fun f : C(CostaPhysicalHoleCarrier ε, ℝ) => f q) hv
  change costaPhysicalHoleWeightedSourceValue hHM ε hε α
    (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e u) q =
    costaPhysicalHoleWeightedSourceValue hHM ε hε α u (costaPhysicalHoleAction ε e q) at huq
  change costaPhysicalHoleWeightedSourceValue hHM ε hε α
    (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e v) q =
    costaPhysicalHoleWeightedSourceValue hHM ε hε α v (costaPhysicalHoleAction ε e q) at hvq
  have hd (w : CostaPhysicalHoleWeightedSource hHM ε hε α) :
      (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e w).val.2.1 q =
        (w.val.2.1 (costaPhysicalHoleAction ε e q)).comp
          (costaPhysicalHolePlaneIsometry e).toContinuousLinearMap := rfl
  let A := (u.val.2.1 (costaPhysicalHoleAction ε e q))
  let B := (v.val.2.1 (costaPhysicalHoleAction ε e q))
  let S := (costaPhysicalHolePlaneIsometry e).toContinuousLinearMap
  let x := costaPhysicalHoleWeightedSourceValue hHM ε hε α u (costaPhysicalHoleAction ε e q)
  let y := costaPhysicalHoleWeightedSourceValue hHM ε hε α v (costaPhysicalHoleAction ε e q)
  let c := costaCompactifiedPotentialSup + 1 -
    costaPhysicalHolePotential ε (costaPhysicalHoleAction ε e q)
  have hcalc : (A.comp S) 1 * (B.comp S) 1 + (A.comp S) Complex.I * (B.comp S) Complex.I +
      c * x * y = A 1 * B 1 + A Complex.I * B Complex.I + c * x * y := by
    rw [costaCovectorPairing_precompose]
  have h₁ := hd u
  have h₂ := hd v
  have hc := costaPhysicalHolePotential_action ε e q
  change
    ((costaPhysicalHoleWeightedSourcePullback hHM ε hε α e u).val.2.1 q) 1 *
        ((costaPhysicalHoleWeightedSourcePullback hHM ε hε α e v).val.2.1 q) 1 +
      ((costaPhysicalHoleWeightedSourcePullback hHM ε hε α e u).val.2.1 q) Complex.I *
        ((costaPhysicalHoleWeightedSourcePullback hHM ε hε α e v).val.2.1 q) Complex.I +
      (costaCompactifiedPotentialSup + 1 - costaPhysicalHolePotential ε q) *
        costaPhysicalHoleWeightedSourceValue hHM ε hε α
          (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e u) q *
        costaPhysicalHoleWeightedSourceValue hHM ε hε α
          (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e v) q =
      A 1 * B 1 + A Complex.I * B Complex.I + c * x * y
  calc
    _ = (A.comp S) 1 * (B.comp S) 1 + (A.comp S) Complex.I * (B.comp S) Complex.I +
        c * x * y := by
      have ht : (((costaPhysicalHoleWeightedSourcePullback hHM ε hε α e u).val.2.1 q,
            (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e v).val.2.1 q),
          (costaCompactifiedPotentialSup + 1 - costaPhysicalHolePotential ε q,
           costaPhysicalHoleWeightedSourceValue hHM ε hε α
             (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e u) q,
           costaPhysicalHoleWeightedSourceValue hHM ε hε α
             (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e v) q)) =
          ((A.comp S, B.comp S), (c, x, y)) := by
        exact Prod.ext (Prod.ext h₁ h₂)
          (Prod.ext (congrArg (fun t : ℝ => costaCompactifiedPotentialSup + 1 - t) hc.symm)
            (Prod.ext huq hvq))
      exact congrArg (fun p : ((ℂ →L[ℝ] ℝ) × (ℂ →L[ℝ] ℝ)) × (ℝ × ℝ × ℝ) =>
        p.1.1 1 * p.1.2 1 + p.1.1 Complex.I * p.1.2 Complex.I +
          p.2.1 * p.2.2.1 * p.2.2.2) ht

    _ = _ := hcalc

/-- The interior part of the shifted pairing is invariant on the actual
physical domain, including its potential term. -/
theorem costaArticlePhysicalHoleShiftedInteriorIntegral_pullback
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (e : costaArticleSymmetryGroup)
    (u v : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    (∫ q, costaArticlePhysicalHoleShiftedInteriorPairingDensity hHM ε hε α
      (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e u)
      (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e v) q
        ∂costaPhysicalHoleFlatAreaMeasure ε) =
    ∫ q, costaArticlePhysicalHoleShiftedInteriorPairingDensity hHM ε hε α u v q
      ∂costaPhysicalHoleFlatAreaMeasure ε := by
  calc
    _ = ∫ q, costaArticlePhysicalHoleShiftedInteriorPairingDensity hHM ε hε α u v
          (costaPhysicalHoleAction ε e q) ∂costaPhysicalHoleFlatAreaMeasure ε := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [] with q
      exact costaArticlePhysicalHoleShiftedInteriorDensity_pullback hHM ε hε α e u v q
    _ = _ := costaPhysicalHoleAction_integral_comp ε e _

end SteklovLean.Costa
