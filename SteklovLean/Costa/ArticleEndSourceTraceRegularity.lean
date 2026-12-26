module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import SteklovLean.Costa.WeightedOpenLiftSource

@[expose] public section

/-! Transfer the actual weighted source's compatible second derivatives to
the three source traces along the article's actual Costa end parameters. -/
noncomputable section
namespace SteklovLean.Costa

open Filter Set Bornology
open scoped ContDiff Topology NNReal

/-- A regular actual Costa parameter whose Euclidean position lies strictly
outside the physical radius is an interior point of the physical-hole
carrier. Continuity is used only on the genuine regular torus domain. -/
theorem costaPhysicalHoleInteriorLift_of_regular_position_gt
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hεscale : ε < costaArticleScaleRadius hHM) (z : ℂ)
    (hzreg : z ∈ costaRegularParameters)
    (hposition : ε < ‖costaEuclideanCover z‖) :
    z ∈ costaPhysicalHoleInteriorLift ε := by
  let U : Set CostaParameterTorus := costaRegularTorusDomain
  let f : U → ℝ := fun q => costaTorusPositionNorm q.val
  have hcontinuousOn : ContinuousOn costaTorusPositionNorm U := by
    change ContinuousOn (fun q => ‖costaTorusPosition q‖) U
    exact continuousOn_costaTorusPosition.norm
  have hf : Continuous f :=
    continuousOn_iff_continuous_domRestrict.mp hcontinuousOn
  let V : Set U := {q | ε < f q}
  have hVopen : IsOpen V := by
    dsimp [V]
    exact isOpen_Ioi.preimage hf
  have himageOpen : IsOpen (Subtype.val '' V) :=
    isOpen_costaRegularTorusDomain.isOpenMap_subtype_val V hVopen
  have hVsubset : Subtype.val '' V ⊆ costaPhysicalHoleDomain ε := by
    intro q hq
    obtain ⟨r, hr, rfl⟩ := hq
    rw [costaPhysicalHoleDomain_eq_physical hHM ε hεscale]
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    intro hbad
    exact (not_lt_of_ge (le_of_lt hr)) hbad.2
  have hzreg' : costaTorusProjection z ∈ U :=
    (mem_costaRegularTorusDomain z).2 hzreg
  have hzpos : ε < f ⟨costaTorusProjection z, hzreg'⟩ := by
    change ε < costaTorusPositionNorm (costaTorusProjection z)
    rw [costaTorusPositionNorm_coe hzreg]
    exact hposition
  have hzopen : costaTorusProjection z ∈ Subtype.val '' V :=
    ⟨⟨costaTorusProjection z, hzreg'⟩, hzpos, rfl⟩
  have hzinterior : costaTorusProjection z ∈ interior (costaPhysicalHoleDomain ε) :=
    himageOpen.subset_interior_iff.mpr hVsubset hzopen
  exact hzinterior


end SteklovLean.Costa
end
