module

public import SteklovLean.HalfSpaceGreenDensityTransfer
public import SteklovLean.HalfSpaceWeakFirstTrace

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.HalfSpaceWithinGreen
end SteklovLean.HalfSpaceWithinGreen

@[expose] public section

/-! # First-order Green, locality and classical reading of the weak trace

The constructed trace satisfies the actual half-plane integration-by-parts
identity. Locality and agreement with C1 representatives up to the boundary
follow from that identity. Only value and first weak derivatives are used.
-/
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology ContDiff ENNReal

namespace SteklovLean.HalfSpaceWeakFirstGreen
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWeakFirstApprox
open HalfSpaceWeakFirstTrace HalfSpaceGreenDensityTransfer HalfSpaceSmoothGreenWitness
open HalfSpaceWithinGreen

variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}

/-- Both first Green identities, including the outward normal minus sign,
hold for the boundary value constructed from interior first-order data. -/
theorem firstGreen (A : Approx f g) (i : Fin 2)
    {φ : CoordinatePlane → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ x, f x * fderiv ℝ φ x (coordinateAxis i) ∂(volume.restrict upperHalfPlane) =
      -(if i = 0 then boundaryPairing (trace A) φ else 0) -
        ∫ x, g i x * φ x ∂(volume.restrict upperHalfPlane) := by
  have hdφ : MemLp (fun x ↦ fderiv ℝ φ x (coordinateAxis i)) 2
      (volume.restrict upperHalfPlane) :=
    ((EuclideanClosable.contDiff_fderiv_apply hφ (coordinateAxis i)).continuous.memLp_of_hasCompactSupport
      (EuclideanClosable.hasCompactSupport_fderiv_apply hφc (coordinateAxis i))).restrict _
  have hφμ : MemLp φ 2 (volume.restrict upperHalfPlane) :=
    (hφ.continuous.memLp_of_hasCompactSupport hφc).restrict _
  have hφbd := memLp_boundaryComp hφ.continuous hφc
  have hseqbd := fun n ↦ HalfSpaceWeakTraceOperator.traceMemLp (smoothCore A n)
  have limL := integral_mul_tendsto hdφ A.seq_value_memLp A.value_memLp A.tendsto_value
  have limR := integral_mul_tendsto hφμ (fun n ↦ A.seq_first_memLp n i)
    (A.first_memLp i) (A.tendsto_first i)
  have limB := integral_mul_tendsto hφbd hseqbd (Lp.memLp (trace A)) (tendsto_boundary A)
  have green : ∀ n, ∫ x, A.seq n x * fderiv ℝ φ x (coordinateAxis i)
        ∂(volume.restrict upperHalfPlane) =
      -(if i = 0 then ∫ t, A.seq n (boundaryPoint t) * φ (boundaryPoint t) else 0) -
        ∫ x, fderiv ℝ (A.seq n) x (coordinateAxis i) * φ x
          ∂(volume.restrict upperHalfPlane) :=
    fun n ↦ green_of_smooth (A.seq_contDiff n) (A.seq_hasCompactSupport n) i hφ hφc
  have limIf : Tendsto (fun n ↦ if i = 0 then
      ∫ t, A.seq n (boundaryPoint t) * φ (boundaryPoint t) else (0 : ℝ)) atTop
      (𝓝 (if i = 0 then boundaryPairing (trace A) φ else 0)) := by
    by_cases hi : i = 0
    · simp only [ite_eq_left hi]
      exact limB
    · simp only [ite_eq_right hi]
      exact tendsto_const_nhds
  exact tendsto_nhds_unique (Filter.Tendsto.congr green limL) (limIf.neg.sub limR)


end SteklovLean.HalfSpaceWeakFirstGreen


