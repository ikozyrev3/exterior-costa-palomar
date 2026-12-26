module

public import SteklovLean.Costa.ActualGTRobinPhysicalCurve

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold
open scoped NNReal ContDiff Manifold Topology
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- On any admissible article radial-root curve, the oriented unit normal is
the actual physical-hole outward flat normal at the same frontier point. -/
theorem costaArticleBoundary_radialRoot_flatNormal
    (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ e > 0, ∀ s (hs : 0 < s), s < e → ∀ y : ℂ, ‖y‖ = 1 →
      ∀ radius : ℝ → ℝ,
        (∀ t : ℝ, radius t ∈ Ioo (1/2) (3/2) ∧
          s • (radius t • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
          ‖s • (radius t • saddleUnitCircleDirection y t)‖^2 +
            saddleGraphHeight (s • (radius t • saddleUnitCircleDirection y t))^2 = s^2) →
      ∀ hfront : ∀ t : ℝ, costaTorusProjection
        (omega + ((s / Real.pi : ℝ) : ℂ) * saddleRescaledBoundaryArticleCoordinate s radius y t) ∈
          frontier (costaPhysicalHoleDomain s),
      ∀ t : ℝ,
        saddleRescaledBoundaryArticleUnitNormal s radius y t =
          costaBoundaryFlatOutwardNormal s
            (costaPhysicalHoleFrontierCurve s
              (fun z => omega + ((s / Real.pi : ℝ) : ℂ) *
                saddleRescaledBoundaryArticleCoordinate s radius y z) hfront t) := by
  obtain ⟨a,ha,hgeom⟩ := costaPhysicalHoleBoundary_article_curve_arclength_chain_rule H
  obtain ⟨b,hb,hroot⟩ := saddleRescaledSphereLevel_existsUnique_radial_root
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro s hs he y hy radius hspec hfront t
  obtain ⟨_,r,_,hrspec,_,hrfront,hnormal,_⟩ := hgeom s hs (he.trans_le (min_le_left _ _)) y hy
  have hradius : radius = r := by
    funext z
    obtain ⟨_,_,hu⟩ := hroot s hs (he.trans_le (min_le_right _ _))
      (saddleUnitCircleDirection y z) (saddleUnitCircleDirection_norm hy z)
    exact (hu _ (hspec z)).trans (hu _ (hrspec z)).symm
  let q := costaPhysicalHoleFrontierCurve s
    (fun z => omega + ((s / Real.pi : ℝ) : ℂ) * saddleRescaledBoundaryArticleCoordinate s radius y z) hfront t
  let q' := costaPhysicalHoleFrontierCurve s
    (fun z => omega + ((s / Real.pi : ℝ) : ℂ) * saddleRescaledBoundaryArticleCoordinate s r y z) hrfront t
  have hq : q = q' := by
    apply Subtype.ext
    change costaTorusProjection (omega + ((s/Real.pi:ℝ):ℂ) *
      saddleRescaledBoundaryArticleCoordinate s radius y t) = _
    rw [hradius]
    rfl
  change saddleRescaledBoundaryArticleUnitNormal s radius y t = costaBoundaryFlatOutwardNormal s q
  calc
    _ = saddleRescaledBoundaryArticleUnitNormal s r y t := by rw [hradius]
    _ = costaBoundaryFlatOutwardNormal s q' := hnormal t
    _ = costaBoundaryFlatOutwardNormal s q := congrArg (costaBoundaryFlatOutwardNormal s) hq.symm

end SteklovLean.Costa
