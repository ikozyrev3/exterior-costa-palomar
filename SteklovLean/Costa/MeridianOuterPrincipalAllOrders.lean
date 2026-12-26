module

public import SteklovLean.Costa.MeridianOuterHolderDilationAllOrders

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 30000
set_option maxSynthPendingDepth 8

/-- The principal matrix of the actual twice-scaled problem inherits a
finite-order Hölder jet from one higher continuous jet of the original. -/
theorem costaGTOuter_twiceScaledPrincipal_CnHolder
    (n : ℕ) (K K' : CostaGTFlatObliqueControls) (Q : CostaGTFlatObliqueProblem K)
    (R : CostaGTFlatObliqueProblem K')
    (h11 : R.a11 = costaGTScaledA11 (1/4) (costaGTScaledA11 (1/4) Q.a11))
    (h12 : R.a12 = costaGTScaledA12 (1/4) (costaGTScaledA12 (1/4) Q.a12))
    (h22 : R.a22 = costaGTScaledA22 (1/4) (costaGTScaledA22 (1/4) Q.a22))
    (hA : ContDiffOn ℝ (n+1) (fun q => (Q.a11 (costaGTSpatialDilation (1/4) q),
      Q.a12 (costaGTSpatialDilation (1/4) q),Q.a22 (costaGTSpatialDilation (1/4) q)))
      costaGTQuarterHalfSquare) :
    let A := fun z => (R.a11 z,R.a12 z,R.a22 z)
    ContDiffOn ℝ n A costaGTOuterHalfSquare ∧
    ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ n A costaGTOuterHalfSquare)
      costaGTOuterHalfSquare := by
  intro A
  let S := costaGTQuarterHalfSquare
  let P := fun q => (Q.a11 (costaGTSpatialDilation (1/4) q),
    Q.a12 (costaGTSpatialDilation (1/4) q),Q.a22 (costaGTSpatialDilation (1/4) q))
  have hlow : ContDiffOn ℝ 1 (iteratedFDerivWithin ℝ n P S) S := by
    intro z hz
    exact (hA z hz).iteratedFDerivWithin_right costaGTQuarter_uniqueDiffOn (by push_cast; simp [add_comm]) hz
  have hcompact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hconv : Convex ℝ S := (convex_Icc _ _).prod (convex_Icc _ _)
  obtain ⟨C,hC⟩ := hlow.exists_lipschitzOnWith one_ne_zero hconv hcompact
  obtain ⟨C',hCH⟩ := HolderOnWith.exists_holderOnWith_of_le ⟨C,hC.holderOnWith⟩ K.alpha_lt_one.le hcompact.isBounded
  have hPn : ContDiffOn ℝ n P S := hA.of_le (by exact_mod_cast Nat.le_succ n)
  obtain ⟨hscaled,M,hholder⟩ := costaGTOuter_dilation_CnHolder n K.alpha C' P hPn hCH
  have heq : A = fun z => P (costaGTSpatialDilation (1/4) z) := by
    funext z
    simp [A,P,h11,h12,h22,costaGTScaledA11,costaGTScaledA12,costaGTScaledA22]
  rw [heq]
  exact ⟨hscaled,M,hholder⟩

end SteklovLean.Costa
