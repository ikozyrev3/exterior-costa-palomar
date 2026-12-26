module

public import SteklovLean.Costa.BoundaryTangentialDifference

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set
open scoped NNReal

/-- A quarter-size half-square whose small tangential translates stay inside
the inner square on which the Schauder Hessian estimate is available. -/
def costaGTQuarterHalfSquare : Set CostaGTPlane :=
  Icc (-(1/128:ℝ)) (1/128) ×ˢ Icc (-(1/128:ℝ)) 0

theorem costaGTQuarterHalfSquare_subset_inner :
    costaGTQuarterHalfSquare ⊆ costaGTInnerHalfSquare := by
  intro z hz
  rcases hz with ⟨⟨hl,hr⟩,hb,ht⟩
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,ht⟩⟩

theorem costaGTQuarterHalfSquare_shift_subset_inner
    (h : ℝ) (hh : |h| ≤ 1/256) :
    MapsTo (costaGTTangentialShift h) costaGTQuarterHalfSquare costaGTInnerHalfSquare := by
  have hh' := abs_le.mp hh
  intro z hz
  rcases hz with ⟨⟨hl,hr⟩,hb,ht⟩
  simp only [costaGTTangentialShift,costaGTInnerHalfSquare,mem_prod,mem_Icc,
    Prod.fst_add,Prod.snd_add,add_zero]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,ht⟩⟩

/-- The available inner-square Hessian Hölder estimate remains valid for
all such shifted Hessian traces on the fixed quarter-square, with the same
constant and exponent. -/
theorem costaGTQuarter_shifted_hessian_holder
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (L : ℝ≥0) (h : ℝ) (hh : |h| ≤ 1/256)
    (hH : HolderOnWith L K.alpha P.solutionHessian costaGTInnerHalfSquare) :
    HolderOnWith L K.alpha (P.solutionHessian ∘ costaGTTangentialShift h) costaGTQuarterHalfSquare := by
  intro x hx y hy
  have he := hH _ (costaGTQuarterHalfSquare_shift_subset_inner h hh hx)
    _ (costaGTQuarterHalfSquare_shift_subset_inner h hh hy)
  simpa [costaGTTangentialShift,Function.comp_def] using he


end SteklovLean.Costa
