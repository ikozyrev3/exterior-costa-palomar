module

public import SteklovLean.Costa.MeridianRobinOperator

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Filter Manifold
open scoped Manifold ContDiff RealInnerProductSpace NNReal Topology
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 100000
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
attribute [local instance] boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
attribute [local instance] weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace

theorem costaMeridian_support_character (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (e : costaArticleSymmetryGroup)
    (p : CostaParameterTorus) (hp : p ∈ costaRegularTorusDomain) :
    inner ℝ (D.normal (costaArticleFullTorusAction e p)) (D.position (costaArticleFullTorusAction e p)) =
      costaArticleCharacter e * inner ℝ (D.normal p) (D.position p) := by
  rw [ha.1,ha.2.1]
  let q : costaRegularTorusOpen := ⟨p,hp⟩
  have hx : costaChallengePosition (costaArticleFullTorusAction e p) =
      e.val (costaChallengePosition p) := costaArticleFullTorusAction_position e q
  have hn : costaTorusGaussNormal (costaArticleFullTorusAction e p) =
      costaArticleCharacter e • e.val (costaTorusGaussNormal p) := costaArticleFullTorusAction_normal e q
  rw [hx,hn,real_inner_smul_left,e.val.inner_map_map]

def ambientTheta (D : CostaBackground) (x : Space) :=
  inner ℝ (D.field x) (D.normalExtension x)

lemma ambientTheta_diff (D : CostaBackground) (x : Space) (hx : x ≠ 0) :
    DifferentiableAt ℝ (ambientTheta D) x :=
  ((D.field_smooth.differentiableOn (by simp) x hx).differentiableAt
    (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hx)).inner ℝ
      (D.normalExtension_smooth.differentiable (by simp) x)

lemma ambientTheta_eq (D : CostaBackground)
    (p : CostaParameterTorus) (hp : p ∈ costaRegularTorusDomain) :
    ambientTheta D (D.position p) = D.theta p := by
  have hr : p ∈ costaRegular := by rw [costaChallenge_regular]; exact hp
  unfold ambientTheta
  rw [D.normalExtension_eq p hr,D.theta_eq p hr]

lemma field_action (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (he : costaChallengeEquivariantExtension D) (e : costaArticleSymmetryGroup) (x : Space) :
    D.field (e.val x) = costaArticleCharacter e • e.val (D.field x) := by
  rw [ha.2.2.2.2.2.1]
  exact costaArticleCutoffField_endLabel_equivariant e _ _ _ (he e) x

lemma ambientTheta_action (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (he : costaChallengeEquivariantExtension D) (e : costaArticleSymmetryGroup) (x : Space) :
    ambientTheta D (e.val x) = ambientTheta D x := by
  unfold ambientTheta
  rw [field_action D ha he,he e,real_inner_smul_left,real_inner_smul_right,
    e.val.inner_map_map,← mul_assoc,← sq,costaArticleCharacter_sq,one_mul]

lemma ambientTheta_deriv_action (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (he : costaChallengeEquivariantExtension D) (e : costaArticleSymmetryGroup)
    (x y : Space) (hx : x ≠ 0) :
    fderiv ℝ (ambientTheta D) (e.val x) (e.val y) = fderiv ℝ (ambientTheta D) x y := by
  have h := (ambientTheta_diff D (e.val x) (by simpa using hx)).hasFDerivAt.comp x
    (e.val.toContinuousLinearMap.hasFDerivAt)
  have hfun : ambientTheta D ∘ e.val = ambientTheta D :=
    funext (ambientTheta_action D ha he e)
  rw [hfun] at h
  exact DFunLike.congr_fun h.fderiv.symm y

lemma differential_action (e : costaArticleSymmetryGroup)
    (p : CostaParameterTorus) (hp : p ∈ costaRegularTorusDomain) (v : ℂ) :
    costaEuclideanDifferential (Quotient.out (costaArticleFullTorusAction e p))
      (costaPhysicalHolePlaneIsometry e v) =
      e.val (costaEuclideanDifferential (Quotient.out p) v) := by
  let z := Quotient.out p
  let S := costaPhysicalHolePlaneIsometry e
  let q := costaArticleFullTorusAction e p
  have hz : costaTorusProjection z = p := Quotient.out_eq p
  have hq : costaTorusProjection (S z) = q := by
    rw [costaPhysicalHolePlaneIsometry_projection,hz]
  have hlat : Quotient.out q - S z ∈ squareLattice :=
    QuotientAddGroup.eq_iff_sub_mem.mp ((Quotient.out_eq q).trans hq.symm)
  have hper := costaEuclideanDifferential_periodic ⟨_,hlat⟩ (S z)
  simp only [add_sub_cancel] at hper
  have hr : z ∈ costaRegularParameters := costa_chart_center_regular ⟨p,hp⟩
  have hr' : S z ∈ costaRegularParameters := (mem_costaRegularTorusDomain _).mp
    (by change costaTorusProjection (S z) ∈ _; rw [hq]; exact (costaArticleFullTorusAction_regular e p).mpr hp)
  have h := costaEuclideanCover_plane_action_fderiv e hr
  rw [fderiv_costaEuclideanCover hr',fderiv_costaEuclideanCover hr] at h
  change costaEuclideanDifferential (Quotient.out q) (S v) = _
  rw [hper]
  exact DFunLike.congr_fun h v

lemma theta_chain (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (s : ℝ) (hs : 0 < s)
    (hr : s < costaExteriorAtlasRadius H) :
    letI := costaExteriorChartedSpace H s hs hr
    letI := costaExteriorChartedSpace_isManifold H s hs hr
    ∀ p : costaRegularExteriorSet s, D.position p.val ≠ 0 → ∀ v : Plane,
    mvfderiv SurfaceModel (fun q : costaRegularExteriorSet s => D.theta q.val) p v =
      fderiv ℝ (ambientTheta D) (D.position p.val)
        (mvfderiv SurfaceModel (fun q : costaRegularExteriorSet s => D.position q.val) p v) := by
  let := costaExteriorChartedSpace H s hs hr
  let := costaExteriorChartedSpace_isManifold H s hs hr
  intro p hx v
  let X := fun q : costaRegularExteriorSet s => D.position q.val
  have hX : MDifferentiableAt SurfaceModel 𝓘(ℝ, Space) X p := by
    unfold X
    rw [ha.1]
    exact ((contMDiffOn_costaTorusPosition.contMDiffAt
      (isOpen_costaRegularTorusDomain.mem_nhds p.property.1)).comp p
      (costaChallenge_exterior_inclusion_smooth H s hr hs p)).mdifferentiableAt (by simp)
  have h := mvfderiv_comp_apply (f := X) (g := ambientTheta D) p
    (mdifferentiableAt_iff_differentiableAt.mpr (ambientTheta_diff D _ hx)) hX v
  have hfun : ambientTheta D ∘ X = fun q : costaRegularExteriorSet s => D.theta q.val :=
    funext fun q => ambientTheta_eq D _ q.property.1
  rw [hfun,mvfderiv,mvfderiv,mfderiv_eq_fderiv] at h
  exact h

def oblique (D : CostaBackground) (p : CostaParameterTorus) : Space :=
  D.position p - (inner ℝ (D.normal p) (D.position p) / D.theta p) • D.field (D.position p)

lemma oblique_action (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (he : costaChallengeEquivariantExtension D) (e : costaArticleSymmetryGroup)
    (p : CostaParameterTorus) (hp : p ∈ costaRegularTorusDomain) :
    let q := costaArticleFullTorusAction e p
    D.position q = e.val (D.position p) ∧ D.theta q = D.theta p ∧
      oblique D q = e.val (oblique D p) := by
  intro q
  have hx : D.position q = e.val (D.position p) := by
    rw [ha.1]; exact costaArticleFullTorusAction_position e ⟨p,hp⟩
  have ht : D.theta q = D.theta p := by
    rw [← ambientTheta_eq D q ((costaArticleFullTorusAction_regular e p).mpr hp),hx,
      ambientTheta_action D ha he,ambientTheta_eq D p hp]
  refine ⟨hx,ht,?_⟩
  have hb : inner ℝ (D.normal q) (D.position q) =
      costaArticleCharacter e * inner ℝ (D.normal p) (D.position p) :=
    costaMeridian_support_character D ha e p hp
  unfold oblique
  rw [hb,ht,hx,field_action D ha he,smul_smul,map_sub,map_smul]
  congr 2
  rw [div_mul_eq_mul_div,mul_right_comm,← sq,costaArticleCharacter_sq,one_mul]

def directionRead (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (s : ℝ) (hs : 0 < s) (hat : s < costaBoundaryAtlasRadius H)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource H s hs α)
    (z : CostaPhysicalHoleBoundary s) (v : ℂ) : ℝ :=
  let N : ℂ := costaBoundaryMUnitConormal H s hat z
  costaWeightedSourceBoundaryGradient H s hs α u z (v + s • N) -
    (costaWeightedSourceBoundaryValue H s hs α u z / D.theta z.val) *
      fderiv ℝ (ambientTheta D) (D.position z.val) (oblique D z.val)

lemma directionRead_action (H : HoffmanMeeks1985CostaEmbeddedness)
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (he : costaChallengeEquivariantExtension D)
    (s : ℝ) (hs : 0 < s) (hat : s < costaBoundaryAtlasRadius H)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource H s hs α)
    (e : costaArticleSymmetryGroup) (z : CostaPhysicalHoleBoundary s)
    (hz : z.val ∈ costaRegularTorusDomain) (hx : D.position z.val ≠ 0) (v : ℂ) :
    directionRead H D s hs hat α u (costaPhysicalBoundaryAction s e z)
      (costaPhysicalHolePlaneIsometry e v) =
    directionRead H D s hs hat α (costaPhysicalHoleWeightedSourcePullback H s hs α e u) z v := by
  let y := costaPhysicalBoundaryAction s e z
  let S := costaPhysicalHolePlaneIsometry e
  have hN : (show ℂ from costaBoundaryMUnitConormal H s hat y) =
      S (show ℂ from costaBoundaryMUnitConormal H s hat z) := by
    change costaBoundaryConormalScale H s hat y • costaBoundaryFlatOutwardNormal s y =
      S (costaBoundaryConormalScale H s hat z • costaBoundaryFlatOutwardNormal s z)
    unfold y
    rw [costaBoundaryConormalScale_action,costaBoundaryFlatOutwardNormal_pullback s hs,map_smul]
  obtain ⟨h₁,h₂,h₃⟩ := oblique_action D ha he e z.val hz
  change D.position y.val = _ at h₁
  change D.theta y.val = _ at h₂
  change oblique D y.val = _ at h₃
  unfold directionRead
  dsimp only
  rw [costaWeightedSourceBoundaryGradient_pullback_apply,costaWeightedSourceBoundaryValue_pullback_apply]
  change costaWeightedSourceBoundaryGradient H s hs α u y
      (S v + s • (show ℂ from costaBoundaryMUnitConormal H s hat y)) -
      (costaWeightedSourceBoundaryValue H s hs α u y / D.theta y.val) *
        fderiv ℝ (ambientTheta D) (D.position y.val) (oblique D y.val) =
    costaWeightedSourceBoundaryGradient H s hs α u y
      (S (v + s • (show ℂ from costaBoundaryMUnitConormal H s hat z))) - _
  rw [h₁,h₂,h₃,ambientTheta_deriv_action D ha he e _ _ hx,hN,map_add S,map_smul S]

def costaMeridianPullback (H : HoffmanMeeks1985CostaEmbeddedness) (s : ℝ) (hs : 0 < s) (α : ℝ≥0)
    (e : costaArticleSymmetryGroup) (u : CostaPhysicalHoleWeightedSource H s hs α) :
    CostaPhysicalHoleWeightedSource H s hs α := costaPhysicalHoleWeightedSourcePullback H s hs α e u

lemma correction_action (H : HoffmanMeeks1985CostaEmbeddedness)
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (he : costaChallengeEquivariantExtension D)
    (s : ℝ) (hs : 0 < s) (hr : s < costaExteriorAtlasRadius H)
    (hat : s < costaBoundaryAtlasRadius H) (α : ℝ≥0)
    (P : C(CostaPhysicalHoleBoundary s,ℂ)) (Z : C(CostaPhysicalHoleBoundary s,ℝ))
    (hrep : ∀ z : CostaPhysicalHoleBoundary s, ∃ v : ℂ,
      costaEuclideanDifferential (Quotient.out z.val) v = oblique D z.val ∧
      ∀ u, costaMeridianCorrection H s hs α P Z u z = directionRead H D s hs hat α u z v)
    (e : costaArticleSymmetryGroup) (u : CostaPhysicalHoleWeightedSource H s hs α)
    (z : CostaPhysicalHoleBoundary s) :
    costaMeridianCorrection H s hs α P Z u (costaPhysicalBoundaryAction s e z) =
      costaMeridianCorrection H s hs α P Z
        (costaMeridianPullback H s hs α e u) z := by
  let y := costaPhysicalBoundaryAction s e z
  obtain ⟨v,hv,h⟩ := hrep z
  obtain ⟨w,hw,h'⟩ := hrep y
  obtain ⟨hz,hx⟩ := costaPhysicalHoleDomain_frontier_subset_sphere H s
    (hr.trans_le (costaExteriorAtlasRadius_le H)) z.property
  have hpos : D.position z.val ≠ 0 := by
    rw [ha.1]
    exact norm_pos_iff.mp (show 0 < costaTorusPositionNorm z.val by rw [hx]; exact hs)
  have hy : y.val ∈ costaRegularTorusDomain := (costaArticleFullTorusAction_regular e _).mpr hz
  have hd := differential_action e z.val hz v
  rw [hv,← (oblique_action D ha he e z.val hz).2.2] at hd
  have hw' : w = costaPhysicalHolePlaneIsometry e v :=
    costaEuclideanDifferential_injective (costa_chart_center_regular ⟨y.val,hy⟩) (hw.trans hd.symm)
  change costaMeridianCorrection H s hs α P Z u y = _
  rw [h',h,hw']
  exact directionRead_action H D ha he s hs hat α u e z hz hpos v

theorem costaMeridian_character_frontier (H : HoffmanMeeks1985CostaEmbeddedness)
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D) :
    costaChallengeEquivariantExtension D →
    ∃ B > 0, ∃ δ > 0, ∀ s (hs : 0 < s), s < δ →
    ∀ (hn : s < costaBoundaryNormalRadius H) (hr : s < costaExteriorAtlasRadius H),
    letI := costaExteriorChartedSpace H s hs hr
    letI := costaExteriorChartedSpace_isManifold H s hs hr
    let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
    ∀ (α : ℝ≥0), α ≤ 1 →
    ∃ (P : C(CostaPhysicalHoleBoundary s,ℂ)) (Z : C(CostaPhysicalHoleBoundary s,ℝ)),
      (∀ u : CostaPhysicalHoleWeightedSource H s hs α,
        costaRobinTraceBound H s hs hn α (costaMeridianCorrection H s hs α P Z u) (B*s^3*‖u‖)) ∧
      (∀ (e : costaArticleSymmetryGroup) (u : CostaPhysicalHoleWeightedSource H s hs α)
          (z : CostaPhysicalHoleBoundary s),
        costaMeridianCorrection H s hs α P Z u (costaPhysicalBoundaryAction s e z) =
          costaMeridianCorrection H s hs α P Z
            (costaMeridianPullback H s hs α e u) z) ∧
      ∀ u, (∀ z : CostaPhysicalHoleBoundary s,
        s*costaWeightedSourceBoundaryRobinReading H s hs hat α u z +
          inner ℝ (D.normal z.val) (D.position z.val) = costaMeridianCorrection H s hs α P Z u z) ↔
        ∀ p : costaRegularExteriorSet s, SurfaceModel.IsBoundaryPoint p →
          costaChallengeMeridianEquation D (fun q : costaRegularExteriorSet s => D.position q.val)
            (fun q => D.normal q.val) (fun q => costaChallengeWeightedValue H s hs α u q.val)
            (fun q => D.theta q.val) p := by
  intro he
  obtain ⟨B,hB,b,hb,hL⟩ := costa_meridian_correction_operator H D ha
  obtain ⟨c,hc,hi⟩ := costaChallenge_meridian_robin_iff H D ha
  refine ⟨B,hB,min (min b D.radius) (min c (costaPhysicalHoleFrontierRadius H)),
    lt_min (lt_min hb D.radius_pos) (lt_min hc (costaPhysicalHoleFrontierRadius_pos H)),?_⟩
  intro s hs h hn hr
  let := costaExteriorChartedSpace H s hs hr
  let := costaExteriorChartedSpace_isManifold H s hs hr
  intro hat α hα
  simp only [lt_min_iff] at h
  obtain ⟨⟨h₂,hD⟩,h₃,h₄⟩ := h
  obtain ⟨P,Z,hl,hval⟩ := hL s hs h₂ hr hn α hα
  refine ⟨P,Z,hl,?_,?_⟩
  · apply correction_action H D ha he s hs hr hat α P Z
    intro z
    let p : costaRegularExteriorSet s := ⟨z.val,
      costaPhysicalHoleDomain_frontier_subset_regular H s
        (hr.trans_le (costaExteriorAtlasRadius_le H)) z.property,
      (costaPhysicalBoundaryToHole s z).property⟩
    have hx : ‖D.position p.val‖ = s := by
      rw [ha.1]
      exact (costaPhysicalHoleDomain_frontier_subset_sphere H s
        (hr.trans_le (costaExteriorAtlasRadius_le H)) z.property).2
    obtain ⟨v,⟨hv,_⟩,_⟩ := costaChallenge_meridian_direction H D ha s hs hr p (by linarith)
    let V : ℂ := mfderiv SurfaceModel 𝓘(ℝ, ℂ)
      (Subtype.val : costaRegularExteriorSet s → CostaParameterTorus) p v
    refine ⟨V,(costaMeridian_exterior_position_readout H D ha s hs hr p v).trans hv,?_⟩
    intro u
    have hh := hval p z.property v hv u
    have hpos := norm_pos_iff.mp (hx.symm ▸ hs : 0 < ‖D.position p.val‖)
    rw [theta_chain H D ha s hs hr p hpos v,hv,costaChallengeWeightedValue_carrier H s hs α u p] at hh
    exact hh
  intro u
  have point (p : costaRegularExteriorSet s) (hp : SurfaceModel.IsBoundaryPoint p) :
      ∃ hq : p.val ∈ frontier (costaPhysicalHoleDomain s),
        let z : CostaPhysicalHoleBoundary s := ⟨p.val,hq⟩
        costaChallengeMeridianEquation D (fun q : costaRegularExteriorSet s => D.position q.val)
          (fun q => D.normal q.val) (fun q => costaChallengeWeightedValue H s hs α u q.val)
          (fun q => D.theta q.val) p ↔
            s*costaWeightedSourceBoundaryRobinReading H s hs hat α u z +
              inner ℝ (D.normal z.val) (D.position z.val) = costaMeridianCorrection H s hs α P Z u z := by
    obtain ⟨hq,v,hv,hiff⟩ := hi s hs h₃ hr hat h₄ p hp
    refine ⟨hq,?_⟩
    intro z
    rw [hval p hq v hv u,← eq_sub_iff_add_eq]
    exact hiff α u
  constructor
  · intro hu p hp
    obtain ⟨hq,hiff⟩ := point p hp
    exact hiff.mpr (hu ⟨p.val,hq⟩)
  · intro hu z
    let p : costaRegularExteriorSet s := ⟨z.val,
      costaPhysicalHoleDomain_frontier_subset_regular H s
        (hr.trans_le (costaExteriorAtlasRadius_le H)) z.property,
      (costaPhysicalBoundaryToHole s z).property⟩
    have hp : SurfaceModel.IsBoundaryPoint p := by
      rw [costaRegularExterior_boundary_iff H s hs hr h₄ p]
      have hz : p.val ∈ frontier (costaPhysicalHoleDomain s) := z.property
      rw [costaPhysicalHoleDomain_frontier_eq_sphere H s hs h₄] at hz
      unfold costaRegularExteriorPosition
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
      exact (congrArg (fun x : ℝ => s⁻¹*x) hz.2).trans (inv_mul_cancel₀ hs.ne')
    obtain ⟨_,hiff⟩ := point p hp
    exact hiff.mp (hu p hp)

end SteklovLean.Costa
