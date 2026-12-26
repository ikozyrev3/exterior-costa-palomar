module

public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Liouville
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.RingTheory.Complex
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Costa.ActualGTUniformProblemFamily
public import SteklovLean.Costa.MeridianTimeObliqueProfile

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Manifold
open scoped Topology ContDiff Manifold NNReal RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- The exact physical flow-time oblique direction transfers by the inverse
of the actual assembled GT chart differential. The correction to the pulled
back conormal has size O(s²/ρ), uniformly in the source and chart. -/
theorem costaChallenge_weighted_flow_time_oblique_assembled_flat
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (β : ℝ≥0) (Kflat : CostaGTFlatObliqueControls) :
    ∃ K > 0, ∃ δ > 0, ∀ s (hs : 0 < s), s < δ →
    ∀ (hr : s < costaExteriorAtlasRadius H) (hn : s < costaBoundaryNormalRadius H),
      letI := costaExteriorChartedSpace H s hs hr
      letI := costaExteriorChartedSpace_isManifold H s hs hr
      let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
      letI := costaPhysicalBoundaryChartedSpace H s hs hat
      ∃ g G : C(CostaPhysicalHoleBoundary s,ℂ),
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ g ∧
        (∀ q, mvfderiv 𝓘(ℝ, ℝ) g q (costaBoundaryCanonicalTangent H s hs hn q) = G q) ∧
        (∀ α : ℝ≥0, α ≤ 1 → MemHolder α g ∧ MemHolder α G ∧
          costaScaledHolderSize s α g + s * costaScaledHolderSize s α G ≤ K * s^3) ∧
        ∀ (p : costaRegularExteriorSet s) (hp : SurfaceModel.IsBoundaryPoint p)
          (α : ℝ≥0) (w : CostaPhysicalHoleWeightedSource H s hs α)
          (u : CostaPhysicalHoleWeightedSource H s hs β) (t₀ : ℝ)
          (W : CostaActualGTChartAssembly H s hs β u t₀ Kflat)
          (a : CostaGTPlane) (ha : a ∈ costaGTOuterHalfSquare),
          p.val = costaTorusProjection (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart a) →
          ∃ hpfront : p.val ∈ frontier (costaPhysicalHoleDomain s),
          let z : CostaPhysicalHoleBoundary s := ⟨p.val,hpfront⟩
          let X := fun q : costaRegularExteriorSet s => D.position q.val
          let n := fun q : costaRegularExteriorSet s => D.normal q.val
          let θ := fun q : costaRegularExteriorSet s => D.theta q.val
          let U := fun q : costaRegularExteriorSet s => costaChallengeWeightedValue H s hs α w q.val
          let t := fun q : costaRegularExteriorSet s => U q / θ q
          let b := inner ℝ (n p) (X p)
          let N : ℂ := costaBoundaryMUnitConormal H s hat z
          let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
            W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound a ha
          costaChallengeTransportedEquation D X n U θ p ↔
            ∃! v : Plane,
              mvfderiv SurfaceModel X p v = X p - (b/θ p) • D.field (X p) ∧
              mvfderiv SurfaceModel t p v - t p = b/θ p ∧
              inner ℝ (X p) (mvfderiv SurfaceModel X p v) = s^2 ∧
              let V : ℂ := mfderiv SurfaceModel 𝓘(ℝ, ℂ)
                (Subtype.val : costaRegularExteriorSet s → CostaParameterTorus) p v
              V = -s • N + g z ∧
              E (E.symm V) = V ∧
              E.symm V = (-s) • E.symm N + E.symm (g z) ∧
              ‖E.symm (g z)‖ ≤ (4 * Real.pi * K / W.rho) * s^2 := by
  obtain ⟨K,hK,δ,hδ,h⟩ := costaChallenge_weighted_flow_time_oblique_profile H D ha
  refine ⟨K,hK,δ,hδ,?_⟩
  intro s hs he hr hn
  letI := costaExteriorChartedSpace H s hs hr
  letI := costaExteriorChartedSpace_isManifold H s hs hr
  letI := costaPhysicalBoundaryChartedSpace H s hs (hn.trans_le (costaBoundaryNormalRadius_le H))
  obtain ⟨g,G,hg,hG,hbound,hprofile⟩ := h s hs he hr hn
  refine ⟨g,G,hg,hG,hbound,?_⟩
  intro p hp α w u t₀ W a ha hpoint
  obtain ⟨hpfront,hiff⟩ := hprofile p hp α w
  refine ⟨hpfront,?_⟩
  intro z X n θ U t b N E
  have hgsize : ‖g‖ ≤ K * s^3 := by
    obtain ⟨_,_,hbd⟩ := hbound 1 (by norm_num)
    have hGn : 0 ≤ costaScaledHolderSize s 1 G := by unfold costaScaledHolderSize; positivity
    have hgn : ‖g‖ ≤ costaScaledHolderSize s 1 g := by
      unfold costaScaledHolderSize
      exact le_add_of_nonneg_right (by positivity)
    nlinarith [mul_nonneg hs.le hGn]
  have hρ := W.rho_pos
  have hcor : ‖E.symm (g z)‖ ≤ (4 * Real.pi * K / W.rho) * s^2 := by
    obtain ⟨v,hv,hvbound⟩ := costaGTPhysicalArticleMap_fderiv_preimage_bound
      s hs W.rho W.rho_pos W.rho_le W.gamma W.gamma_smooth t₀ W.chart
      W.speed_lower W.acceleration_bound a ha (g z)
    have heq : E.symm (g z) = v := by
      apply E.injective
      rw [E.apply_symm_apply]
      exact hv.symm
    rw [heq]
    calc
      ‖v‖ ≤ (4 * Real.pi / (s * W.rho)) * ‖g z‖ := hvbound
      _ ≤ (4 * Real.pi / (s * W.rho)) * (K * s^3) :=
        mul_le_mul_of_nonneg_left ((g.norm_coe_le_norm z).trans hgsize) (by positivity)
      _ = (4 * Real.pi * K / W.rho) * s^2 := by field_simp [ne_of_gt hs,ne_of_gt hρ]
  have hlin : E.symm ((-s : ℝ) • N + g z) = (-s) • E.symm N + E.symm (g z) := by
    rw [map_add, map_smul]
  constructor
  · intro ht
    obtain ⟨v,⟨hv,hscl,hrad,hcoord⟩,huniq⟩ := hiff.mp ht
    refine ⟨v,⟨hv,hscl,hrad,hcoord,E.apply_symm_apply _,?_,hcor⟩,?_⟩
    · exact (congrArg E.symm hcoord).trans hlin
    · intro v' hv'
      exact huniq v' ⟨hv'.1,hv'.2.1,hv'.2.2.1,hv'.2.2.2.1⟩
  · rintro ⟨v,⟨hv,hscl,hrad,hcoord,_,_,_⟩,huniq⟩
    apply hiff.mpr
    refine ⟨v,⟨hv,hscl,hrad,hcoord⟩,?_⟩
    intro v' hv'
    apply huniq v'
    refine ⟨hv'.1,hv'.2.1,hv'.2.2.1,hv'.2.2.2,E.apply_symm_apply _,?_,hcor⟩
    exact (congrArg E.symm hv'.2.2.2).trans hlin

end SteklovLean.Costa
