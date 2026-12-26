module

public import SteklovLean.Costa.FlowSaddleAnnulus

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric

/-- Every lift of a point in an actual sufficiently small saddle carrier ball
is a regular Costa parameter and avoids the ambient origin. -/
theorem costaSaddleCarrier_all_lifts_regular_nonzero
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground) :
    ∃ c > 0, ∀ ε (hε : 0 < ε) (p x : CostaPhysicalHoleCarrier ε),
      let r := costaPhysicalHoleWeight H ε p
      r < c → x ∈ ball p (r/(8*Real.pi)) →
      ∀ a : ℂ, costaTorusProjection a = x.val →
        a ∈ costaRegularParameters ∧ costaEuclideanCover a ≠ 0 := by
  obtain ⟨c,hc,hgeom⟩ := costaSaddleAnnulus_lift H D
  refine ⟨c,hc,?_⟩
  intro ε hε p x r hr hx a hax
  obtain ⟨z,hz,hzx,hzball,hzreg,hzpos,hzinner,_⟩ := hgeom ε hε p hr x hx
  let z₀ := omega+r • z
  have hproj : costaTorusProjection a = costaTorusProjection z₀ := hax.trans hzx.symm
  let l : squareLattice := ⟨a-z₀,QuotientAddGroup.eq_iff_sub_mem.mp hproj⟩
  have heq : a = z₀+(l : ℂ) := (add_sub_cancel z₀ a).symm
  constructor
  · rw [heq,costaRegularParameters_add_period]
    exact hzreg
  · rw [heq,costaEuclideanCover_add_period hzreg.1]
    exact hzpos

end SteklovLean.Costa
