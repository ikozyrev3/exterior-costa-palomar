module

public import SteklovLean.Costa.ChallengeMeridianBoundary

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Filter Manifold
open scoped Topology Manifold ContDiff NNReal RealInnerProductSpace

def costaExteriorCarrier (ε : ℝ) (q : costaRegularExteriorSet ε) :
    CostaPhysicalHoleCarrier ε := ⟨q.val,q.property.2⟩

theorem costaChallengeWeightedValue_carrier
    (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource H ε hε α)
    (q : costaRegularExteriorSet ε) :
    costaChallengeWeightedValue H ε hε α u q.val =
      costaPhysicalHoleWeightedSourceValue H ε hε α u (costaExteriorCarrier ε q) := by
  unfold costaChallengeWeightedValue
  split
  · rfl
  · rename_i hn
    exact (hn q.property.2).elim

set_option maxHeartbeats 2000000 in
theorem costaChallenge_exterior_boundary_jet (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε (hε : 0 < ε), ε < ρ →
    ∀ (hr : ε < costaExteriorAtlasRadius H) (q : costaRegularExteriorSet ε),
      q.val ∈ frontier (costaPhysicalHoleDomain ε) →
      letI := costaExteriorChartedSpace H ε hε hr
      letI := costaExteriorChartedSpace_isManifold H ε hε hr
      ∀ α (u : CostaPhysicalHoleWeightedSource H ε hε α) (v : Plane),
        mvfderiv SurfaceModel (fun p : costaRegularExteriorSet ε =>
          costaChallengeWeightedValue H ε hε α u p.val) q v =
          u.val.2.1 (costaExteriorCarrier ε q)
            (mfderiv SurfaceModel 𝓘(ℝ, ℂ)
              (Subtype.val : costaRegularExteriorSet ε → CostaParameterTorus) q v) := by
  obtain ⟨ρ,hρ,_,hc⟩ :=
    costa_exists_weighted_source_closed_boundary_coordinates_with_local_derivative_bounds H
  refine ⟨ρ,hρ,?_⟩
  intro ε hε hερ hεa q hq
  let := costaExteriorChartedSpace H ε hε hεa
  let := costaExteriorChartedSpace_isManifold H ε hε hεa
  intro α u
  obtain ⟨d,r,V,W',ψ,c,C,hr,hqs,hcenter,hd,_,_,hside,hV,_,_,hbox,_,_,hWV,hψ,hproj,
    hT,hU,_,_,_,_⟩ := hc ε hε hερ q.val hq
  have hSV := hbox.trans hWV
  let f := costaPhysicalHoleWeightedSourceValue H ε hε α u
  let D := u.val.2.1
  let g : costaRegularExteriorSet ε → ℝ × ℝ := fun p => d p.val
  have hg : ContMDiffAt SurfaceModel 𝓘(ℝ, ℝ × ℝ) ∞ g q :=
    (hd.contMDiffAt (d.open_source.mem_nhds hqs)).comp q
      (costaChallenge_exterior_inclusion_smooth H ε hεa hε q)
  let W := {p : costaRegularExteriorSet ε | p.val ∈ d.source ∧
    g p ∈ Iio (ε+r) ×ˢ Ioo (-r) r}
  have hW : W ∈ 𝓝 q := by
    apply inter_mem (continuous_subtype_val.continuousAt.preimage_mem_nhds
      (d.open_source.mem_nhds hqs))
    apply hg.continuousAt.preimage_mem_nhds
    apply (isOpen_Iio.prod isOpen_Ioo).mem_nhds
    unfold g
    rw [hcenter]
    exact ⟨by simpa using hr,neg_lt_zero.mpr hr,hr⟩
  have hmaps : MapsTo g W (closure (costaBoundaryCoordinateBox ε r)) := by
    intro p hp
    rw [costaBoundaryCoordinateBox_closure ε r hr]
    exact ⟨⟨(hside p.val hp.1).mp p.property.2,le_of_lt hp.2.1⟩,
      le_of_lt hp.2.2.1,le_of_lt hp.2.2.2⟩
  have hqg : g q ∈ closure (costaBoundaryCoordinateBox ε r) := by
    change d q.val ∈ _
    rw [hcenter]
    exact costaBoundaryCoordinateBox_center_mem_closure ε r hr
  let L : costaRegularExteriorSet ε → ℂ := ψ ∘ g
  have hp : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ ψ (g q) :=
    (hψ.contDiffAt (hV.mem_nhds (hSV hqg))).contMDiffAt
  have hL : ContMDiffAt SurfaceModel 𝓘(ℝ, ℂ) ∞ L q := hp.comp q hg
  have hLp : ∀ᶠ p in 𝓝 q, costaTorusProjection (L p) = p.val := by
    filter_upwards [hW] with p hpw
    exact (hproj (g p) (hSV (hmaps hpw))).trans (d.left_inv hpw.1)
  have he : (costaTorusProjection ∘ L) =ᶠ[𝓝 q]
      (Subtype.val : costaRegularExteriorSet ε → CostaParameterTorus) := hLp
  have hflat := he.mfderiv_eq (I := SurfaceModel) (I' := 𝓘(ℝ, ℂ))
  rw [mfderiv_comp q ((contMDiff_costaTorusProjection _).mdifferentiableAt (by simp))
    (hL.mdifferentiableAt (by simp)), mfderiv_costaTorusProjection_id] at hflat
  have hz := hT hqg
  have hpoint : costaPhysicalHoleClosedReading ε ⟨ψ (g q), hz⟩ = costaExteriorCarrier ε q := by
    apply Subtype.ext
    have hq : q ∈ {p | costaTorusProjection (L p) = p.val} := mem_of_mem_nhds hLp
    exact hq
  have hF := hasFDerivWithinAt_pullback_closure_of_lifted_derivative
    (costaPhysicalHoleInteriorLift ε) (costaPhysicalHoleClosedLift ε)
    (costaPhysicalHoleInteriorLift_isOpen ε) (costaPhysicalHoleInteriorLift_subset_closed ε)
    (costaPhysicalHoleClosedReading ε) (costaPhysicalHoleClosedReading_continuous ε)
    f D u.property.1 _ V (costaBoundaryCoordinateBox_isOpen ε r) (costaBoundaryCoordinateBox_convex ε r)
    hV hSV ψ (hψ.of_le (by simp)) hT hU hqg
  have hcomp := (hF.hasMFDerivWithinAt.comp q
    ((hg.mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt) hmaps).hasMFDerivAt hW
  have heq : (fun p => f (costaExteriorCarrier ε p)) =ᶠ[𝓝 q]
      ((openLiftReading (costaPhysicalHoleClosedLift ε) (costaPhysicalHoleClosedReading ε) f ∘ ψ) ∘ g) := by
    filter_upwards [hW] with p hpw
    have hzp := hT (hmaps hpw)
    have hpointp : costaPhysicalHoleClosedReading ε ⟨ψ (g p), hzp⟩ = costaExteriorCarrier ε p := by
      apply Subtype.ext
      exact (hproj (g p) (hSV (hmaps hpw))).trans (d.left_inv hpw.1)
    change f (costaExteriorCarrier ε p) = openLiftReading _ _ f (ψ (g p))
    rw [show openLiftReading _ _ f (ψ (g p)) =
      f (costaPhysicalHoleClosedReading ε ⟨ψ (g p), hzp⟩) from openLiftReading_mem _ _ f ⟨ψ (g p), hzp⟩,
      hpointp]
  have hdf := (hcomp.congr_of_eventuallyEq heq).mfderiv
  have hDL := mfderiv_comp q (hp.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv (f := ψ) (x := g q)] at hDL
  rw [show (fun p : costaRegularExteriorSet ε => costaChallengeWeightedValue H ε hε α u p.val) =
    (fun p => f (costaExteriorCarrier ε p)) from funext (costaChallengeWeightedValue_carrier H ε hε α u)]
  intro v
  have hflatv : mvfderiv SurfaceModel L q v = mfderiv SurfaceModel 𝓘(ℝ, ℂ)
      (Subtype.val : costaRegularExteriorSet ε → CostaParameterTorus) q v :=
    DFunLike.congr_fun hflat v
  rw [← hflatv]
  have hdfv := congrArg (fun A => (show ℝ from A v)) hdf
  have hDLv := congrArg (fun A => (show ℂ from A v)) hDL
  change (mvfderiv SurfaceModel (fun p => f (costaExteriorCarrier ε p)) q) v = _
  change (mvfderiv SurfaceModel (fun p => f (costaExteriorCarrier ε p)) q) v =
    openLiftReading _ _ D (ψ (g q)) (fderiv ℝ ψ (g q) (mfderiv SurfaceModel 𝓘(ℝ, ℝ × ℝ) g q v)) at hdfv
  rw [show openLiftReading _ _ D (ψ (g q)) = D (costaExteriorCarrier ε q) from
    (openLiftReading_mem _ _ D ⟨ψ (g q), hz⟩).trans (congrArg D hpoint)] at hdfv
  change (mvfderiv SurfaceModel L q) v =
    fderiv ℝ ψ (g q) (mfderiv SurfaceModel 𝓘(ℝ, ℝ × ℝ) g q v) at hDLv
  exact hdfv.trans (congrArg (D (costaExteriorCarrier ε q)) hDLv.symm)

theorem costaChallenge_exterior_flat_bijective (H : HoffmanMeeks1985CostaEmbeddedness)
    (s : ℝ) (hs : 0 < s) (hr : s < costaExteriorAtlasRadius H) :
    letI := costaExteriorChartedSpace H s hs hr
    letI := costaExteriorChartedSpace_isManifold H s hs hr
    ∀ p : costaRegularExteriorSet s, Function.Bijective
      (mfderiv SurfaceModel 𝓘(ℝ, ℂ)
        (Subtype.val : costaRegularExteriorSet s → CostaParameterTorus) p) := by
  let := costaExteriorChartedSpace H s hs hr
  let := costaExteriorChartedSpace_isManifold H s hs hr
  intro p
  let A : Plane →L[ℝ] ℂ := mfderiv SurfaceModel 𝓘(ℝ, ℂ)
    (Subtype.val : costaRegularExteriorSet s → CostaParameterTorus) p
  let Z : SurfaceImmersion (costaRegularExteriorSet s) :=
    ⟨costaRegularExteriorPosition s,costaRegularExteriorPosition_isImmersion H s hs hr⟩
  let g := fun z : CostaParameterTorus => s⁻¹ • costaTorusPosition z
  have hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Space) g p.val :=
    ((contDiff_id.const_smul s⁻¹).contMDiff.contMDiffAt.comp p.val
      (contMDiffOn_costaTorusPosition.contMDiffAt
        (isOpen_costaRegularTorusDomain.mem_nhds p.property.1))).mdifferentiableAt (by simp)
  have hi := (costaChallenge_exterior_inclusion_smooth H s hr hs p).mdifferentiableAt (by simp)
  have he (v : Plane) : mvfderiv SurfaceModel Z.toFun p v =
      mvfderiv 𝓘(ℝ, ℂ) g p.val (A v) :=
    congrArg (fun B => B v) (mfderiv_comp (g := g) p hg hi)
  have hin : Function.Injective A := by
    intro v w hv
    apply surfaceDifferential_injective Z p
    exact (he v).trans ((congrArg (mvfderiv 𝓘(ℝ, ℂ) g p.val) hv).trans (he w).symm)
  have hd : Module.finrank ℝ Plane = Module.finrank ℝ ℂ := by simp [Plane]
  exact ⟨hin,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := A.toLinearMap) hd).mp hin⟩

theorem costaChallenge_exterior_robin_trace (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ s (hs : 0 < s), s < ρ →
    ∀ (hr : s < costaExteriorAtlasRadius H) (ha : s < costaBoundaryAtlasRadius H)
      (q : costaRegularExteriorSet s) (hq : q.val ∈ frontier (costaPhysicalHoleDomain s)),
      letI := costaExteriorChartedSpace H s hs hr
      letI := costaExteriorChartedSpace_isManifold H s hs hr
      let b : CostaPhysicalHoleBoundary s := ⟨q.val,hq⟩
      ∃! ν : Plane, (show ℂ from mfderiv SurfaceModel 𝓘(ℝ, ℂ)
        (Subtype.val : costaRegularExteriorSet s → CostaParameterTorus) q ν) =
        (show ℂ from costaBoundaryMUnitConormal H s ha b) ∧
        ∀ α (u : CostaPhysicalHoleWeightedSource H s hs α),
          let U := fun p : costaRegularExteriorSet s => costaChallengeWeightedValue H s hs α u p.val
          costaWeightedSourceBoundaryRobinReading H s hs ha α u b =
            mvfderiv SurfaceModel U q ν + s⁻¹ * U q := by
  obtain ⟨ρ,hρ,h⟩ := costaChallenge_exterior_boundary_jet H
  refine ⟨ρ,hρ,?_⟩
  intro s hs hsr hr ha q hq
  let := costaExteriorChartedSpace H s hs hr
  let := costaExteriorChartedSpace_isManifold H s hs hr
  intro b
  have hi := costaChallenge_exterior_flat_bijective H s hs hr q
  obtain ⟨ν,hν⟩ := hi.2 (show ℂ from costaBoundaryMUnitConormal H s ha b)
  refine ⟨ν,⟨hν,?_⟩,fun w hw => hi.1 (hw.1.trans hν.symm)⟩
  intro α u U
  unfold U
  rw [h s hs hsr hr q hq α u ν,costaChallengeWeightedValue_carrier H s hs α u q]
  erw [hν]
  change _ = u.val.2.1 (costaExteriorCarrier s q)
    (costaBoundaryConormalScale H s ha b • costaBoundaryFlatOutwardNormal s b) + _
  rw [map_smul]
  rfl

set_option maxHeartbeats 2400000 in
/-- Exact correction to the weighted Robin trace. The vector inside the
stored gradient is the difference between the inward oblique direction
and the inward conormal, both scaled by the hole radius. -/
theorem costaChallenge_meridian_robin_iff (H : HoffmanMeeks1985CostaEmbeddedness)
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ s (hs : 0 < s), s < ρ →
    ∀ (hr : s < costaExteriorAtlasRadius H) (hat : s < costaBoundaryAtlasRadius H)
      (_hf : s < costaPhysicalHoleFrontierRadius H),
      letI := costaExteriorChartedSpace H s hs hr
      letI := costaExteriorChartedSpace_isManifold H s hs hr
      ∀ q : costaRegularExteriorSet s, SurfaceModel.IsBoundaryPoint q →
      let X := fun p : costaRegularExteriorSet s => D.position p.val
      let θ := fun p : costaRegularExteriorSet s => D.theta p.val
      let n := fun p : costaRegularExteriorSet s => D.normal p.val
      let b := inner ℝ (n q) (X q)
      ∃ hq : q.val ∈ frontier (costaPhysicalHoleDomain s),
      ∃ v : Plane, mvfderiv SurfaceModel X q v = X q - (b / θ q) • D.field (X q) ∧
        ∀ α (u : CostaPhysicalHoleWeightedSource H s hs α),
        let U := fun p : costaRegularExteriorSet s => costaChallengeWeightedValue H s hs α u p.val
        let z : CostaPhysicalHoleBoundary s := ⟨q.val,hq⟩
        let V : ℂ := mfderiv SurfaceModel 𝓘(ℝ, ℂ)
          (Subtype.val : costaRegularExteriorSet s → CostaParameterTorus) q v
        let N : ℂ := costaBoundaryMUnitConormal H s hat z
        costaChallengeMeridianEquation D X n U θ q ↔
          s * costaWeightedSourceBoundaryRobinReading H s hs hat α u z =
            costaWeightedSourceBoundaryGradient H s hs α u z (V + s • N) -
              (U q / θ q) * mvfderiv SurfaceModel θ q v - b := by
  obtain ⟨r,hr₀,hjet⟩ := costaChallenge_exterior_boundary_jet H
  obtain ⟨R,hR,htrace⟩ := costaChallenge_exterior_robin_trace H
  refine ⟨min D.radius (min r R),lt_min D.radius_pos (lt_min hr₀ hR),?_⟩
  intro s hs hsr hr hat hf
  let := costaExteriorChartedSpace H s hs hr
  let := costaExteriorChartedSpace_isManifold H s hs hr
  intro q hp X θ n b
  have hx : ‖X q‖ = s := by
    have h := (costaRegularExterior_boundary_iff H s hs hr hf q).mp hp
    change ‖s⁻¹ • costaEuclideanTorusMap ⟨q.val,q.property.1⟩‖ = 1 at h
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)] at h
    unfold X
    rw [ha.1]
    have hh := congrArg (fun t => s*t) h
    simp only [← mul_assoc,mul_inv_cancel₀ hs.ne',one_mul,mul_one] at hh
    exact hh
  have hq : q.val ∈ frontier (costaPhysicalHoleDomain s) := by
    rw [costaPhysicalHoleDomain_frontier_eq_sphere H s hs hf]
    unfold X at hx
    rw [ha.1] at hx
    exact ⟨q.property.1,hx⟩
  have hi : ‖X q‖ ≤ 2 * D.radius := by rw [hx]; linarith [(lt_min_iff.mp hsr).1]
  obtain ⟨v,⟨hv,hrv⟩,huniq⟩ := costaChallenge_meridian_direction H D ha s hs hr q hi
  obtain ⟨ν,⟨hν,hB⟩,_⟩ := htrace s hs (lt_min_iff.mp (lt_min_iff.mp hsr).2).2 hr hat q hq
  refine ⟨hq,v,hv,?_⟩
  intro α u U z V N
  have hgrad := hjet s hs (lt_min_iff.mp (lt_min_iff.mp hsr).2).1 hr q hq α u
  have hG : costaWeightedSourceBoundaryGradient H s hs α u z (V + s • N) =
      mvfderiv SurfaceModel U q v + s * mvfderiv SurfaceModel U q ν := by
    unfold U
    rw [map_add,map_smul,hgrad v,hgrad ν]
    exact congrArg (fun a : ℂ => u.val.2.1 (costaExteriorCarrier s q) V +
      s * u.val.2.1 (costaExteriorCarrier s q) a) hν.symm
  have hR' : s * costaWeightedSourceBoundaryRobinReading H s hs hat α u z =
      s * mvfderiv SurfaceModel U q ν + U q := by
    rw [hB α u,mul_add,← mul_assoc,mul_inv_cancel₀ hs.ne',one_mul]
  rw [hR',hG]
  constructor
  · rintro ⟨w,hw,he⟩
    have hwv : w = v := huniq w ⟨hw,by rw [hw]; rw [hv] at hrv; exact hrv⟩
    subst w
    change mvfderiv SurfaceModel U q v - U q / θ q * mvfderiv SurfaceModel θ q v - U q = b at he
    linarith
  · intro he
    refine ⟨v,hv,?_⟩
    change mvfderiv SurfaceModel U q v - U q / θ q * mvfderiv SurfaceModel θ q v - U q = b
    linarith

end SteklovLean.Costa
