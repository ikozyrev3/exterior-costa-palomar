module

public import SteklovLean.Costa.MeridianDirectionProfile
public import SteklovLean.Costa.MeridianRobinEstimate

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Manifold
open scoped Manifold ContDiff NNReal RealInnerProductSpace
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 150000


def traceDifference {E F : Type} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Module ℝ F] [IsTopologicalAddGroup F] (a b : E →L[ℝ] F) : E →L[ℝ] F := a - b

def costaMeridianTraceMap (H : HoffmanMeeks1985CostaEmbeddedness) (s : ℝ) (hs : 0 < s)
    (α : ℝ≥0) (P : C(CostaPhysicalHoleBoundary s,ℂ)) (Z : C(CostaPhysicalHoleBoundary s,ℝ)) :
    CostaPhysicalHoleWeightedSource H s hs α →L[ℝ] C(CostaPhysicalHoleBoundary s,ℝ) :=
  traceDifference (E := ↥(CostaPhysicalHoleWeightedSource H s hs α)) ((continuousCovectorApplyFixed (F := ℝ) P).comp (costaWeightedSourceBoundaryGradientTrace H s hs α))
    ((ContinuousLinearMap.mul ℝ C(CostaPhysicalHoleBoundary s,ℝ) Z).comp
      (costaWeightedSourceBoundaryValueTrace H s hs α))

lemma costaMeridianTraceMap_apply (H : HoffmanMeeks1985CostaEmbeddedness) (s : ℝ) (hs : 0 < s)
    (α : ℝ≥0) (P : C(CostaPhysicalHoleBoundary s,ℂ)) (Z : C(CostaPhysicalHoleBoundary s,ℝ))
    (u : CostaPhysicalHoleWeightedSource H s hs α) (z : CostaPhysicalHoleBoundary s) :
    costaMeridianTraceMap H s hs α P Z u z = costaWeightedSourceBoundaryGradient H s hs α u z (P z) -
        Z z * costaWeightedSourceBoundaryValue H s hs α u z := rfl

def costaMeridianCorrection (H : HoffmanMeeks1985CostaEmbeddedness) (s : ℝ) (hs : 0 < s)
    (α : ℝ≥0) (P : C(CostaPhysicalHoleBoundary s,ℂ)) (Z : C(CostaPhysicalHoleBoundary s,ℝ))
    (u : CostaPhysicalHoleWeightedSource H s hs α) : C(CostaPhysicalHoleBoundary s,ℝ) :=
  costaMeridianTraceMap H s hs α P Z u


/-- A single correction operator with values in continuous traces and a
stronger scaled first-order estimate on all increments. -/
theorem costa_meridian_correction_operator (H : HoffmanMeeks1985CostaEmbeddedness)
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D) :
    ∃ K > 0, ∃ δ > 0, ∀ s (hs : 0 < s), s < δ →
    ∀ (hr : s < costaExteriorAtlasRadius H) (hn : s < costaBoundaryNormalRadius H),
    letI := costaExteriorChartedSpace H s hs hr
    letI := costaExteriorChartedSpace_isManifold H s hs hr
    let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
    ∀ α : ℝ≥0, α ≤ 1 →
    ∃ (P : C(CostaPhysicalHoleBoundary s,ℂ)) (Z : C(CostaPhysicalHoleBoundary s,ℝ)),
      (∀ u : CostaPhysicalHoleWeightedSource H s hs α, costaRobinTraceBound H s hs hn α (costaMeridianCorrection H s hs α P Z u) (K*s^3*‖u‖)) ∧
      ∀ (p : costaRegularExteriorSet s) (hp : p.val ∈ frontier (costaPhysicalHoleDomain s)),
        let X := fun q : costaRegularExteriorSet s => D.position q.val
        let θ := fun q : costaRegularExteriorSet s => D.theta q.val
        let b := inner ℝ (D.normal p.val) (X p)
        ∀ v : Plane, mvfderiv SurfaceModel X p v = X p - (b / θ p) • D.field (X p) →
          let V : ℂ := mfderiv SurfaceModel 𝓘(ℝ, ℂ)
            (Subtype.val : costaRegularExteriorSet s → CostaParameterTorus) p v
          let z : CostaPhysicalHoleBoundary s := ⟨p.val,hp⟩
          let N : ℂ := costaBoundaryMUnitConormal H s hat z
          ∀ u, costaMeridianCorrection H s hs α P Z u z = costaWeightedSourceBoundaryGradient H s hs α u z (V + s • N) -
            (costaChallengeWeightedValue H s hs α u p.val / θ p) * mvfderiv SurfaceModel θ p v := by
  obtain ⟨A,hA,a,ha',hg⟩ := costa_meridian_gradient_first_order H D ha
  obtain ⟨B,hB,b,hb,ht⟩ := costa_meridian_theta_correction_first_order H D ha
  obtain ⟨_,_,c,hc,hv⟩ := costaChallenge_meridian_direction_cubic H D ha
  obtain ⟨_,_,d,hd,hP⟩ := costa_meridian_direction_first_order H D ha
  obtain ⟨_,_,e,he,hZ⟩ := costa_meridian_log_theta_first_order H D ha
  refine ⟨A+B,by positivity,min (min a b) (min c (min d e)),by positivity,?_⟩
  intro s hs h hr hn
  let := costaExteriorChartedSpace H s hs hr
  let := costaExteriorChartedSpace_isManifold H s hs hr
  intro hat α hα
  let := costaPhysicalBoundaryChartedSpace H s hs hat
  simp only [lt_min_iff] at h
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄,h₅⟩ := h
  obtain ⟨P,_,hp,_⟩ := hP s hs h₄ hr hn
  obtain ⟨Z,_,hz,_⟩ := hZ s hs h₅ hr hn
  let L := costaMeridianCorrection H s hs α P Z
  have formula (u : CostaPhysicalHoleWeightedSource H s hs α) (z : CostaPhysicalHoleBoundary s) :
      costaMeridianCorrection H s hs α P Z u z =
        costaWeightedSourceBoundaryGradient H s hs α u z (P z) -
        Z z * costaWeightedSourceBoundaryValue H s hs α u z :=
    costaMeridianTraceMap_apply H s hs α P Z u z
  have bound (u : CostaPhysicalHoleWeightedSource H s hs α) :
      costaRobinTraceBound H s hs hn α (L u) ((A+B)*s^3*‖u‖) := by
    obtain ⟨g,G,hg',hG,dg,mg,mG,bg⟩ := hg s hs h₁ hr hn α hα u
    obtain ⟨t,T,ht',hT,dt,mt,mT,bt⟩ := ht s hs h₂ hr hn α hα u
    have eq : L u = g - t := by
      apply ContinuousMap.ext
      intro z
      let p : costaRegularExteriorSet s := ⟨z.val,
        costaPhysicalHoleDomain_frontier_subset_regular H s
          (hr.trans_le (costaExteriorAtlasRadius_le H)) z.property,
        (costaPhysicalBoundaryToHole s z).property⟩
      obtain ⟨_,_,v,⟨hv',_,_,_⟩,_⟩ := hv s hs h₃ hr p z.property
      have hu : costaWeightedSourceBoundaryValue H s hs α u z =
          costaChallengeWeightedValue H s hs α u p.val :=
        (costaChallengeWeightedValue_carrier H s hs α u p).symm
      unfold L
      rw [formula,ContinuousMap.sub_apply]
      change _ = g ⟨p.val,z.property⟩ - t ⟨p.val,z.property⟩
      rw [hg' p z.property v hv',ht' p z.property v hv',← hp p z.property v hv',hu]
      apply congrArg (fun a : ℝ => costaWeightedSourceBoundaryGradient H s hs α u z (P z) - a)
      change Z ⟨p.val,z.property⟩ * _ = _
      rw [hz p z.property v hv',div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm]
    rw [eq,show (A+B)*s^3*‖u‖ = A*s^3*‖u‖ + B*s^3*‖u‖ from
      (show ∀ x : ℝ, (A+B)*s^3*x = A*s^3*x + B*s^3*x by intro x; ring) ‖u‖]
    exact costaRobinTraceBound_sub ⟨G,hG,dg,mg,mG,bg⟩ ⟨T,hT,dt,mt,mT,bt⟩
  refine ⟨P,Z,bound,?_⟩
  intro p hq X θ β v hvel V z N u
  have hu : costaWeightedSourceBoundaryValue H s hs α u z =
      costaChallengeWeightedValue H s hs α u p.val :=
    (costaChallengeWeightedValue_carrier H s hs α u p).symm
  rw [formula,hu]
  change costaWeightedSourceBoundaryGradient H s hs α u z (P ⟨p.val,hq⟩) -
    Z ⟨p.val,hq⟩ * _ = _
  rw [hp p hq v hvel,hz p hq v hvel,div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm]


end SteklovLean.Costa
