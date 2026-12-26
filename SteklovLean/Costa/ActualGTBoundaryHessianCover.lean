module

public import SteklovLean.Costa.ActualGTReconstructedHessianBoundaryBall

@[expose] public section

/-! The global actual GT family supplies a chart-centered Hessian ball at every
point of the true physical-hole boundary. The chart center is identified using
the actual radial graph and its uniqueness theorem. -/

noncomputable section
set_option maxHeartbeats 2000000
namespace SteklovLean.Costa

open Set Metric
open scoped NNReal Topology ContDiff


/-- A reconstructed physical Hessian estimate on a ball controls the exact
weighted quotient for every article pair contained in that ball. The center
weight and target exponent are the ones in the Costa local Holder space. -/
theorem costaActualGTPhysicalHessian_holder_ball_controls_weighted_pair
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleCarrier ε) (r : ℝ) (Kball : ℝ≥0)
    (hHolder : HolderOnWith Kball α
      (costaActualGTPhysicalHessianCarrierField hHM ε hε α u)
      (ball q (r * costaPhysicalHoleWeight hHM ε q)))
    (p : LocalWeightedHolderPairs (CostaPhysicalHoleCarrier ε)
      (fun z => costaPhysicalHoleWeight hHM ε z / (8 * Real.pi)))
    (hpcenter : p.val.1 = q)
    (hx : p.val.2.1 ∈ ball q (r * costaPhysicalHoleWeight hHM ε q))
    (hy : p.val.2.2 ∈ ball q (r * costaPhysicalHoleWeight hHM ε q)) :
    ‖localWeightedHolderDifference α
      (fun z => costaPhysicalHoleWeight hHM ε z ^ (1 + (α : ℝ)))
      (fun z => costaPhysicalHoleWeight hHM ε z / (8 * Real.pi))
      (costaActualGTPhysicalHessianCarrierField hHM ε hε α u)
      p‖ ≤
      (Kball : ℝ) *
        costaPhysicalHoleWeight hHM ε q ^ (1 + (α : ℝ)) := by
  let w := costaPhysicalHoleWeight hHM ε
  let H := costaActualGTPhysicalHessianCarrierField hHM ε hε α u
  have hqpos : 0 < w q := costaPhysicalHoleWeight_pos hHM ε hε q
  have hK : 0 ≤ (Kball : ℝ) := Kball.coe_nonneg
  have hHolderReal : HolderOnWith (Real.toNNReal (Kball : ℝ)) α H
      (ball q (r * w q)) := by
    simpa using hHolder
  have hdistBound :
      ‖H p.val.2.1 - H p.val.2.2‖ ≤
        (Kball : ℝ) * dist p.val.2.1 p.val.2.2 ^ (α : ℝ) := by
    have h := hHolderReal p.val.2.1 hx p.val.2.2 hy
    rw [edist_dist, edist_dist, ENNReal.ofNNReal_toNNReal,
      ENNReal.ofReal_rpow_of_nonneg (dist_nonneg) α.coe_nonneg,
      ← ENNReal.ofReal_mul hK] at h
    rw [ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hK (Real.rpow_nonneg (dist_nonneg) _))] at h
    simpa only [dist_eq_norm] using h
  have hdistpos : 0 < dist p.val.2.1 p.val.2.2 :=
    dist_pos.mpr p.property.1
  have hpowpos : 0 < dist p.val.2.1 p.val.2.2 ^ (α : ℝ) :=
    Real.rpow_pos_of_pos hdistpos _
  have hweightpow : 0 ≤ w q ^ (1 + (α : ℝ)) :=
    Real.rpow_nonneg hqpos.le _
  change ‖localWeightedHolderDifference α
      (fun z => w z ^ (1 + (α : ℝ)))
      (fun z => w z / (8 * Real.pi)) H p‖ ≤
      (Kball : ℝ) * w q ^ (1 + (α : ℝ))
  rw [localWeightedHolderDifference_norm α
    (fun z : CostaPhysicalHoleCarrier ε => w z ^ (1 + (α : ℝ)))
    (fun z => w z / (8 * Real.pi))
    (by intro z; exact Real.rpow_nonneg (costaPhysicalHoleWeight_pos hHM ε hε z).le _)
    H p]
  rw [hpcenter]
  apply (div_le_iff₀ hpowpos).2
  calc
    w q ^ (1 + (α : ℝ)) * ‖H p.val.2.1 - H p.val.2.2‖ ≤
        w q ^ (1 + (α : ℝ)) *
          ((Kball : ℝ) * dist p.val.2.1 p.val.2.2 ^ (α : ℝ)) :=
      mul_le_mul_of_nonneg_left hdistBound hweightpow
    _ = ((Kball : ℝ) * w q ^ (1 + (α : ℝ))) *
        dist p.val.2.1 p.val.2.2 ^ (α : ℝ) := by ring


end SteklovLean.Costa
