module

public import SteklovLean.Costa.ArticleRobinShiftedEnergy
public import SteklovLean.Costa.SquareCellPolar

@[expose] public section

/-! Exact saddle-centered polar coordinates for the article's physical-hole
domain and for its canonical flat-area measure on the subtype carrier. -/

noncomputable section
namespace SteklovLean.Costa

open MeasureTheory

/-- The physical-hole domain's polar region retains the exact invariant saddle
scale condition along each saddle-centered ray. -/
theorem costaPhysicalHoleSaddlePolar_mem_iff
    (ε r θ : ℝ) (hr : 0 < r) (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    (r, θ) ∈ costaPolarPreimage
        (costaSaddleCenteredTorusRegion (costaPhysicalHoleDomain ε)) ↔
      r ≤ costaSquarePolarRadius θ ∧
        -(1 / 2 : ℝ) < r * Real.cos θ ∧
        -(1 / 2 : ℝ) < r * Real.sin θ ∧
        ε ≤ costaInvariantTorusSaddleScale
          (costaTorusProjection (Complex.polarCoord.symm (r, θ) + omega)) := by
  simpa only [costaPhysicalHoleDomain, Set.mem_ofPred_eq] using
    costaSaddleCenteredTorusRegion_polar_mem_iff
      (costaPhysicalHoleDomain ε) r θ hr hθ

/-- The actual flat-area integral on the physical-hole subtype carrier is the
saddle-centered polar integral over the exact preimage of that domain. -/
theorem costaPhysicalHoleFlatAreaMeasure_integral_eq_saddlePolar
    (ε : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : CostaParameterTorus → F) :
    (∫ q : CostaPhysicalHoleCarrier ε, f q.val ∂costaPhysicalHoleFlatAreaMeasure ε) =
      ∫ p in costaPolarPreimage
          (costaSaddleCenteredTorusRegion (costaPhysicalHoleDomain ε)),
        p.1 • f (costaTorusProjection (Complex.polarCoord.symm p + omega)) := by
  let hD : MeasurableSet (costaPhysicalHoleDomain ε) :=
    (costaPhysicalHoleDomain_isClosed ε).measurableSet
  let hEmb : MeasurableEmbedding
      (fun q : CostaPhysicalHoleCarrier ε => q.val) :=
    MeasurableEmbedding.subtype_coe hD
  calc
    _ = ∫ q, f q ∂(costaPhysicalHoleFlatAreaMeasure ε).map
          (fun q : CostaPhysicalHoleCarrier ε => q.val) :=
      (hEmb.integral_map f).symm
    _ = ∫ q in costaPhysicalHoleDomain ε, f q ∂costaTorusHaarProbability := by
      rw [costaPhysicalHoleFlatAreaMeasure_map_subtypeVal]
    _ = _ := costaTorusHaar_setIntegral_eq_saddlePolar
      (costaPhysicalHoleDomain ε)
      (costaPhysicalHoleDomain_isClosed ε).measurableSet f


end SteklovLean.Costa


