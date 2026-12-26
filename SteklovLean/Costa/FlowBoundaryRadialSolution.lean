module

public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Liouville
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.RingTheory.Complex
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Costa.ChallengeMeridianBoundary

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Set Manifold
open scoped Topology ContDiff NNReal Manifold
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- The actual meridian equation forces the radial vector into the tangent
range on the physical boundary, without assuming a smooth surface immersion. -/
theorem costaWeighted_boundary_radial_of_meridian (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s (hs : 0 < s), s < δ →
      ∀ hr : s < costaExteriorAtlasRadius H, ∀ α (u : CostaPhysicalHoleWeightedSource H s hs α),
      letI := costaExteriorChartedSpace H s hs hr
      letI := costaExteriorChartedSpace_isManifold H s hs hr
      let X := costaChallengeWeightedSurface H s hs α u D ∘
        costaRegularExteriorHomeomorph H s (hr.trans_le (costaExteriorAtlasRadius_le H))
      (∀ p : costaRegularExteriorSet s, SurfaceModel.IsBoundaryPoint p →
        costaChallengeMeridianEquation D (fun q : costaRegularExteriorSet s => D.position q.val)
          (fun q => D.normal q.val) (fun q => costaChallengeWeightedValue H s hs α u q.val)
          (fun q => D.theta q.val) p) →
      ∀ p : costaRegularExteriorSet s, SurfaceModel.IsBoundaryPoint p →
        X p ∈ Set.range (mvfderiv SurfaceModel X p) := by
  obtain ⟨r,hr,hR⟩ := costaChallengeWeightedSurface_radial_iff H D ha
  let δ := min r (min (costaPhysicalHoleFrontierRadius H) (2 * D.radius))
  have hδ : 0 < δ := lt_min hr (lt_min (costaPhysicalHoleFrontierRadius_pos H)
    (mul_pos (by norm_num) D.radius_pos))
  refine ⟨δ,hδ,?_⟩
  intro s hs hsmall hρ α u
  letI := costaExteriorChartedSpace H s hs hρ
  letI := costaExteriorChartedSpace_isManifold H s hs hρ
  intro X hm p hp
  obtain ⟨hsr,hsfront,hsinner⟩ := (lt_min_iff.mp hsmall).imp_right lt_min_iff.mp
  apply (hR s hs hsr hρ α u p).mpr
  exact (costaChallenge_boundary_transport_iff_meridian H D ha s hs hρ hsfront hsinner
    (fun q => costaChallengeWeightedValue H s hs α u q.val) p hp).mpr (hm p hp)

/-- The actual weighted surface is a closed embedding into the exterior; its
sphere contact locus is exactly the manifold boundary. -/
theorem costaWeighted_closed_embedding_boundary (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (H : HoffmanMeeks1985CostaEmbeddedness)
    (C : ℝ) (hC : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s (hs : 0 < s), s < δ →
      ∀ hr : s < costaExteriorAtlasRadius H, ∀ α (u : CostaPhysicalHoleWeightedSource H s hs α),
      ‖u‖ ≤ C*s →
      letI := costaExteriorChartedSpace H s hs hr
      letI := costaExteriorChartedSpace_isManifold H s hs hr
      let X := costaChallengeWeightedSurface H s hs α u D ∘
        costaRegularExteriorHomeomorph H s (hr.trans_le (costaExteriorAtlasRadius_le H))
      Topology.IsClosedEmbedding X ∧
        (∀ p, 1 ≤ ‖X p‖) ∧ (∀ p, ‖X p‖ = 1 ↔ SurfaceModel.IsBoundaryPoint p) := by
  obtain ⟨r,hr,_,hemb⟩ := costaChallengeWeightedSurface_embedding H D ha C hC
  let δ := min r (costaPhysicalHoleFrontierRadius H)
  refine ⟨δ,lt_min hr (costaPhysicalHoleFrontierRadius_pos H),?_⟩
  intro s hs hsmall hρ α u hu
  letI := costaExteriorChartedSpace H s hs hρ
  letI := costaExteriorChartedSpace_isManifold H s hs hρ
  intro X
  obtain ⟨hsr,hsfront⟩ := lt_min_iff.mp hsmall
  let e := costaRegularExteriorHomeomorph H s (hρ.trans_le (costaExteriorAtlasRadius_le H))
  obtain ⟨hc,ht⟩ := hemb s hs hsr α u hu
  refine ⟨hc.comp e.isClosedEmbedding,?_,?_⟩
  · intro p
    exact (ht (e p)).1
  · intro p
    change ‖costaChallengeWeightedSurface H s hs α u D (e p)‖ = 1 ↔ _
    rw [(ht (e p)).2,costaRegularExterior_boundary_iff H s hs hρ hsfront p]
    change ‖costaEuclideanTorusMap (e p).val‖ = s ↔ ‖s⁻¹ • costaEuclideanTorusMap (e p).val‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
    constructor
    · intro h; rw [h,inv_mul_cancel₀ hs.ne']
    · intro h; simpa [← mul_assoc,mul_inv_cancel₀ hs.ne'] using congrArg (fun t => s*t) h


end SteklovLean.Costa
