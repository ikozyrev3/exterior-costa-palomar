module

public import SteklovLean.Costa.IndexRegularExterior

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Filter Manifold
open scoped Topology ContDiff Manifold

/-- A smooth ambient coordinate map on a neighbourhood of a parameter plane
with a transverse real coordinate. -/
def costaPlaneStraightening (B : (CostaChallenge.Plane × ℝ) ≃L[ℝ] CostaAmbient)
    (e : OpenPartialHomeomorph (CostaChallenge.Plane × ℝ) CostaAmbient) :
    OpenPartialHomeomorph CostaAmbient CostaAmbient :=
  e.symm.trans B.toHomeomorph.toOpenPartialHomeomorph

lemma costaPlaneStraightening_atlas
    (B : (CostaChallenge.Plane × ℝ) ≃L[ℝ] CostaAmbient)
    (e : OpenPartialHomeomorph (CostaChallenge.Plane × ℝ) CostaAmbient)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target) :
    costaPlaneStraightening B e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CostaAmbient) ∞ CostaAmbient := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · have hh : ContMDiffOn 𝓘(ℝ, CostaAmbient) 𝓘(ℝ, CostaAmbient) ∞
        (fun x => B (e.symm x)) e.target :=
      B.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_iff_contDiffOn.mpr hi)
    exact hh.mono (fun _ h => h.1)
  · have hh : ContMDiffOn 𝓘(ℝ, CostaAmbient) 𝓘(ℝ, CostaAmbient) ∞
        (fun x => e (B.symm x)) (B.symm ⁻¹' e.source) :=
      (contMDiffOn_iff_contDiffOn.mpr he).comp
        B.symm.contDiff.contMDiff.contMDiffOn (fun _ h => h)
    exact hh.mono (fun _ h => h.2)

/-- Extend an injective plane differential to a linear isomorphism in space. -/
lemma costaPlaneDifferential_extension
    (A : CostaChallenge.Plane →L[ℝ] CostaAmbient) (hA : Function.Injective A) :
    ∃ B : (CostaChallenge.Plane × ℝ) ≃L[ℝ] CostaAmbient,
      ∀ v, B (v, 0) = A v := by
  obtain ⟨K, hK⟩ := (LinearMap.range A.toLinearMap).exists_isCompl
  let eA := LinearEquiv.ofInjective A.toLinearMap hA
  have hdim : Module.finrank ℝ K = 1 := by
    have h := Submodule.finrank_add_eq_of_isCompl hK
    rw [← eA.finrank_eq] at h
    norm_num [CostaChallenge.Plane, CostaAmbient, finrank_euclideanSpace] at h ⊢
    omega
  let eK : ℝ ≃ₗ[ℝ] K := LinearEquiv.ofFinrankEq ℝ K (by simpa using hdim.symm)
  let B : (CostaChallenge.Plane × ℝ) ≃L[ℝ] CostaAmbient :=
    ((eA.prodCongr eK).trans (Submodule.prodEquivOfIsCompl _ _ hK)).toContinuousLinearEquiv
  refine ⟨B, ?_⟩
  intro v
  change (eA v : CostaAmbient) + (eK 0 : K) = A v
  simp [eA]

/-- The local straightening of a smooth parametrized surface. -/
lemma costaPlaneMap_normal_chart (f : CostaChallenge.Plane → CostaAmbient)
    (y : CostaChallenge.Plane) (U : Set CostaChallenge.Plane) (hU : IsOpen U)
    (hy : y ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (hi : Function.Injective (fderiv ℝ f y)) :
    ∃ B : (CostaChallenge.Plane × ℝ) ≃L[ℝ] CostaAmbient,
      ∃ e : OpenPartialHomeomorph (CostaChallenge.Plane × ℝ) CostaAmbient,
        (y, 0) ∈ e.source ∧ (∀ w, e (w, 0) = f w) ∧
        ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  obtain ⟨B, hB⟩ := costaPlaneDifferential_extension (fderiv ℝ f y) hi
  let F : CostaChallenge.Plane × ℝ → CostaAmbient := fun p => f p.1 + B (0, p.2)
  have hfy : ContDiffAt ℝ ∞ f y := (hf.contDiffWithinAt hy).contDiffAt (hU.mem_nhds hy)
  have hF : ContDiffOn ℝ ∞ F (Prod.fst ⁻¹' U) := by
    exact (hf.comp contDiffOn_fst (fun _ h => h)).add
      (B.contDiff.comp_contDiffOn (contDiffOn_const.prodMk contDiffOn_snd))
  have hd : HasFDerivAt F B.toContinuousLinearMap (y, 0) := by
    have h₁ := hfy.differentiableAt (by simp) |>.hasFDerivAt.comp
      (y, (0 : ℝ)) (hasFDerivAt_fst (𝕜 := ℝ))
    have h₂ := B.hasFDerivAt.comp (y, (0 : ℝ))
      ((hasFDerivAt_const (0 : CostaChallenge.Plane) (y, (0 : ℝ))).prodMk hasFDerivAt_snd)
    convert! h₁.add h₂ using 1
    apply ContinuousLinearMap.ext
    intro p
    change B p = fderiv ℝ f y p.1 + B (0, p.2)
    rw [← hB p.1, ← map_add]
    congr 1
    ext <;> simp
  obtain ⟨e, he, heq, hediff, heinv⟩ := exists_smooth_inverse_chart B
    (Prod.fst ⁻¹' U) (hU.preimage continuous_fst) hy hF hd
  refine ⟨B, e, he, ?_, hediff, heinv⟩
  intro w
  rw [heq]
  simp [F]

/-- A differentiable local left inverse certifies injectivity of the differential. -/
lemma costa_fderiv_injective_of_local_left_inverse
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {g : F → E} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x))
    (h : (g ∘ f) =ᶠ[𝓝 x] id) : Function.Injective (fderiv ℝ f x) := by
  have he : (fderiv ℝ g (f x)).comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ E := by
    rw [← fderiv_comp x hg hf, h.fderiv_eq]
    simp
  intro u v huv
  have hh := congrArg (fun L : E →L[ℝ] E => L u) he
  have hh' := congrArg (fun L : E →L[ℝ] E => L v) he
  change (fderiv ℝ g (f x)) ((fderiv ℝ f x) u) = u at hh
  change (fderiv ℝ g (f x)) ((fderiv ℝ f x) v) = v at hh'
  rw [huv] at hh
  exact hh.symm.trans hh'

/-- Smooth local coordinate changes on the torus have injective differentials. -/
lemma costa_chart_lift_differential_injective
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (hd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ d d.source)
    (hdi : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ d.symm d.target)
    (y : CostaChallenge.Plane) (hy : costaPairPlane.symm y ∈ d.target) :
    let q := d.symm (costaPairPlane.symm y)
    let c := costaTorusChart q
    Function.Injective
      (fderiv ℝ (fun w => c (d.symm (costaPairPlane.symm w))) y) := by
  dsimp only
  let q := d.symm (costaPairPlane.symm y)
  let c := costaTorusChart q
  let g : CostaChallenge.Plane → ℂ := fun w => c (d.symm (costaPairPlane.symm w))
  let l : ℂ → CostaChallenge.Plane := fun z => costaPairPlane (d (c.symm z))
  have hq : q ∈ d.source := d.map_target hy
  have hc : q ∈ c.source := mem_costaTorusChart_source q
  have hcsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c c.source :=
    contMDiffOn_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (show c ∈ atlas ℂ CostaParameterTorus from ⟨q, rfl⟩))
  have hcsi : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (show c ∈ atlas ℂ CostaParameterTorus from ⟨q, rfl⟩))
  have hg : DifferentiableAt ℝ g y := by
    have h := hcsm.contMDiffAt (c.open_source.mem_nhds hc)
    have h' := hdi.contMDiffAt (d.open_target.mem_nhds hy)
    have hh : ContMDiffAt 𝓘(ℝ, CostaChallenge.Plane) 𝓘(ℝ, ℂ) ∞ g y :=
      (h.comp _ h').comp y costaPairPlane.symm.contDiff.contMDiff.contMDiffAt
    exact hh.contDiffAt.differentiableAt (by simp)
  have hl : DifferentiableAt ℝ l (g y) := by
    have h := hcsi.contMDiffAt (c.open_target.mem_nhds (c.map_source hc))
    have h' := hd.contMDiffAt (d.open_source.mem_nhds hq)
    have h'' : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ d (c.symm (g y)) := by
      rw [show c.symm (g y) = q from c.left_inv hc]; exact h'
    have hh : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, CostaChallenge.Plane) ∞ l (g y) :=
      costaPairPlane.contDiff.contMDiff.contMDiffAt.comp _
        (h''.comp _ (by rw [show g y = c q from rfl]; exact h))
    exact hh.contDiffAt.differentiableAt (by simp)
  have he : (l ∘ g) =ᶠ[𝓝 y] id := by
    have h1 := costaPairPlane.symm.continuous.continuousAt (x := y)
    have h2 : ContinuousAt (fun w => d.symm (costaPairPlane.symm w)) y :=
      (d.symm.continuousAt hy).comp h1
    filter_upwards [h2.eventually (c.open_source.mem_nhds hc),
      h1.eventually (d.open_target.mem_nhds hy)] with w hw hw'
    change costaPairPlane (d (c.symm (c (d.symm (costaPairPlane.symm w))))) = w
    rw [c.left_inv hw, d.right_inv hw', costaPairPlane.apply_symm_apply]
  exact costa_fderiv_injective_of_local_left_inverse hg hl he

/-- The extended physical coordinate position has injective differential
at each regular point of an adapted chart. -/
lemma costa_exterior_coordinate_injective
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (hd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ d d.source)
    (hi : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ d.symm d.target)
    (ε : ℝ) (hε : ε ≠ 0) (y : CostaChallenge.Plane)
    (hy : costaPairPlane.symm y ∈ d.target)
    (hr : d.symm (costaPairPlane.symm y) ∈ costaRegularTorusDomain) :
    Function.Injective (fderiv ℝ
      (fun w => ε⁻¹ • costaTorusPosition (d.symm (costaPairPlane.symm w))) y) := by
  let q := d.symm (costaPairPlane.symm y)
  let c := costaTorusChart q
  let g : CostaChallenge.Plane → ℂ := fun w => c (d.symm (costaPairPlane.symm w))
  have hc : q ∈ c.source := mem_costaTorusChart_source q
  have hcsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c c.source :=
    contMDiffOn_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (show c ∈ atlas ℂ CostaParameterTorus from ⟨q, rfl⟩))
  have hg : ContDiffAt ℝ ∞ g y := by
    have h := hcsm.contMDiffAt (c.open_source.mem_nhds hc)
    have h' := hi.contMDiffAt (d.open_target.mem_nhds hy)
    have hh : ContMDiffAt 𝓘(ℝ, CostaChallenge.Plane) 𝓘(ℝ, ℂ) ∞ g y :=
      (h.comp _ h').comp y costaPairPlane.symm.contDiff.contMDiff.contMDiffAt
    exact hh.contDiffAt
  have hgi : Function.Injective (fderiv ℝ g y) :=
    costa_chart_lift_differential_injective d hd hi y hy
  have hp : costaTorusProjection (g y) = q := by
    rw [← costaTorusChart_symm q]
    exact c.left_inv hc
  have hreg : g y ∈ costaRegularParameters :=
    (mem_costaRegularTorusDomain (g y)).mp (by
      change costaTorusProjection (g y) ∈ costaRegularTorusDomain
      rw [hp]
      exact hr)
  have he : (fun w => ε⁻¹ • costaTorusPosition (d.symm (costaPairPlane.symm w))) =ᶠ[𝓝 y]
      (fun w => ε⁻¹ • costaEuclideanCover (g w)) := by
    have hgc := hg.continuousAt
    filter_upwards [hgc.eventually (isOpen_costaRegularParameters.mem_nhds hreg),
      (hi.continuousOn.continuousAt (d.open_target.mem_nhds hy)).comp
        costaPairPlane.symm.continuous.continuousAt |>.eventually (c.open_source.mem_nhds hc)] with w hw hw'
    have hp' : costaTorusProjection (g w) = d.symm (costaPairPlane.symm w) := by
      rw [← costaTorusChart_symm q]
      exact c.left_inv hw'
    change ε⁻¹ • costaTorusPosition (d.symm (costaPairPlane.symm w)) = _
    rw [← hp']
    change ε⁻¹ • costaTorusPosition (↑(g w) : CostaParameterTorus) = _
    rw [costaTorusPosition_coe hw]
  rw [he.fderiv_eq]
  have hder := ((hasFDerivAt_costaEuclideanCover hreg).comp y
    (hg.differentiableAt (by simp)).hasFDerivAt).const_smul ε⁻¹
  change Function.Injective (fderiv ℝ (ε⁻¹ • (costaEuclideanCover ∘ g)) y)
  rw [hder.fderiv]
  intro u v huv
  change ε⁻¹ • (costaEuclideanDifferential (g y)) ((fderiv ℝ g y) u) =
    ε⁻¹ • (costaEuclideanDifferential (g y)) ((fderiv ℝ g y) v) at huv
  exact hgi ((costaEuclideanDifferential_injective hreg)
    ((smul_right_injective CostaAmbient (inv_ne_zero hε)) huv))

/-- An immersion criterion using a smooth extension in a half-space chart.
The extension is defined on an open set in the model plane. -/
lemma costa_half_chart_isImmersion
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold CostaChallenge.SurfaceModel ∞ M]
    (f : M → CostaAmbient) (hf : Continuous f) (q : M)
    (a : OpenPartialHomeomorph M (EuclideanHalfSpace 2))
    (ha : a ∈ IsManifold.maximalAtlas CostaChallenge.SurfaceModel ∞ M)
    (hq : q ∈ a.source)
    (V : Set CostaChallenge.Plane) (hV : IsOpen V)
    (hy : CostaChallenge.SurfaceModel (a q) ∈ V)
    (F : CostaChallenge.Plane → CostaAmbient)
    (hF : ContDiffOn ℝ ∞ F V)
    (hFi : Function.Injective (fderiv ℝ F (CostaChallenge.SurfaceModel (a q))))
    (heq : ∀ p ∈ a.source, f p = F (CostaChallenge.SurfaceModel (a p))) :
    IsImmersionAtOfComplement ℝ CostaChallenge.SurfaceModel 𝓘(ℝ, CostaAmbient) ∞ f q := by
  let I := CostaChallenge.SurfaceModel
  let y := I (a q)
  obtain ⟨B, e, he, heq', heD, hei⟩ := costaPlaneMap_normal_chart F y V hV hy hF hFi
  let c := costaPlaneStraightening B e
  have hc := costaPlaneStraightening_atlas B e heD hei
  let k : M → CostaChallenge.Plane × ℝ := fun p => (I (a p), 0)
  let U := a.source ∩ k ⁻¹' e.source
  have hk : ContinuousOn k a.source :=
    ((I.continuous.comp_continuousOn a.continuousOn).prodMk continuousOn_const)
  have hU : IsOpen U := hk.isOpen_inter_preimage a.open_source e.open_source
  let D := a.restrOpen U hU
  have hqD : q ∈ D.source := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hq, hq, he⟩
  have hD : D ∈ IsManifold.maximalAtlas I ∞ M := by
    have hDE : D = a.restr U := by
      change a.restrOpen U hU = a.restrOpen (interior U) isOpen_interior
      simp only [hU.interior_eq]
    rw [hDE]
    exact restr_mem_maximalAtlas (contDiffGroupoid ∞ I) ha hU
  have hqc : f q ∈ c.source := by
    change f q ∈ e.target ∩ e.symm ⁻¹' univ
    refine ⟨?_, mem_univ _⟩
    rw [heq q hq, ← heq' y]
    exact e.map_source he
  apply IsImmersionAtOfComplement.mk_of_continuousAt hf.continuousAt B D c hqD hqc hD hc
  intro w hw
  have hw' : w ∈ I.symm ⁻¹' D.target ∩ range I := by
    simpa only [OpenPartialHomeomorph.extend_target] using hw
  have hwt : I.symm w ∈ D.target := hw'.1
  have hwp := D.map_target hwt
  have hwa : D.symm (I.symm w) ∈ a.source := by
    rw [OpenPartialHomeomorph.restrOpen_source] at hwp
    exact hwp.1
  have hwk : k (D.symm (I.symm w)) ∈ e.source := by
    rw [OpenPartialHomeomorph.restrOpen_source] at hwp
    exact hwp.2.2
  have hval : a (D.symm (I.symm w)) = I.symm w := D.right_inv hwt
  have hIw : I (I.symm w) = w := I.right_inv hw'.2
  have hplane : (w, (0 : ℝ)) ∈ e.source := by
    change (I (a (D.symm (I.symm w))), 0) ∈ e.source at hwk
    rwa [hval, hIw] at hwk
  change c (f (D.symm (I.symm w))) = B (w, 0)
  rw [heq _ hwa, hval, hIw, ← heq' w]
  change B (e.symm (e (w, 0))) = _
  rw [e.left_inv hplane]

/-- The scaled regular exterior is a smooth immersion in the constructed
half-space atlas. -/
theorem costaRegularExteriorPosition_isImmersion
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaExteriorAtlasRadius hHM) :
    letI := costaExteriorChartedSpace hHM ε hε hερ
    letI := costaExteriorChartedSpace_isManifold hHM ε hε hερ
    IsImmersion CostaChallenge.SurfaceModel 𝓘(ℝ, CostaAmbient) ∞
      (costaRegularExteriorPosition ε) := by
  letI := costaExteriorChartedSpace hHM ε hε hερ
  letI := costaExteriorChartedSpace_isManifold hHM ε hε hερ
  apply IsImmersionOfComplement.isImmersion (F := ℝ)
  intro q
  let d := costaExteriorAtlasChart hHM ε hε hερ q
  have hs := costaExteriorAtlasChart_spec hHM ε hε hερ q
  let a := costaHalfChart (costaRegularExteriorSet ε) d q hs.2.1
  have ha : a ∈ IsManifold.maximalAtlas CostaChallenge.SurfaceModel ∞
      (costaRegularExteriorSet ε) :=
    IsManifold.subset_maximalAtlas (show a ∈ atlas (EuclideanHalfSpace 2)
      (costaRegularExteriorSet ε) from ⟨q, rfl⟩)
  let g : CostaChallenge.Plane → CostaParameterTorus := fun w => d.symm (costaPairPlane.symm w)
  let T := costaPairPlane.symm ⁻¹' d.target
  have hT : IsOpen T := d.open_target.preimage costaPairPlane.symm.continuous
  have hg : ContMDiffOn 𝓘(ℝ, CostaChallenge.Plane) 𝓘(ℝ, ℂ) ∞ g T :=
    hs.2.2.2.comp costaPairPlane.symm.contDiff.contMDiff.contMDiffOn (fun _ h => h)
  let V := T ∩ g ⁻¹' costaRegularTorusDomain
  have hV : IsOpen V := hg.continuousOn.isOpen_inter_preimage hT isOpen_costaRegularTorusDomain
  let F : CostaChallenge.Plane → CostaAmbient := fun w => ε⁻¹ • costaTorusPosition (g w)
  have hF : ContDiffOn ℝ ∞ F V := by
    have hh := contMDiffOn_costaTorusPosition.comp (hg.mono inter_subset_left)
      (show V ⊆ g ⁻¹' costaRegularTorusDomain from inter_subset_right)
    have hh' := (contMDiffOn_iff_contDiffOn.mp hh).const_smul ε⁻¹
    exact hh'
  have hpair (p : costaRegularExteriorSet ε) (hp : p ∈ a.source) :
      costaPairPlane.symm (CostaChallenge.SurfaceModel (a p)) = d p.val := by
    have hh := costaHalfChart_forward_eq _ d q hs.2.1 p hp
    change costaPairPlane.symm (CostaChallenge.SurfaceModel
      ((𝓡∂ 2).symm (costaPairPlane (d p.val)))) = _
    rw [hh]
    change costaPairPlane.symm (costaPairPlane (d p.val)) = _
    exact costaPairPlane.symm_apply_apply _
  have hdy : costaPairPlane.symm (CostaChallenge.SurfaceModel (a q)) ∈ d.target := by
    rw [hpair q hs.1]
    exact d.map_source hs.1
  have hreg : g (CostaChallenge.SurfaceModel (a q)) ∈ costaRegularTorusDomain := by
    change d.symm (costaPairPlane.symm (CostaChallenge.SurfaceModel (a q))) ∈ _
    rw [hpair q hs.1, d.left_inv hs.1]
    exact q.property.1
  have hy : CostaChallenge.SurfaceModel (a q) ∈ V := ⟨hdy, hreg⟩
  have hFi : Function.Injective (fderiv ℝ F (CostaChallenge.SurfaceModel (a q))) :=
    costa_exterior_coordinate_injective d hs.2.2.1 hs.2.2.2 ε hε.ne' _ hdy hreg
  have heq (p : costaRegularExteriorSet ε) (hp : p ∈ a.source) :
      costaRegularExteriorPosition ε p = F (CostaChallenge.SurfaceModel (a p)) := by
    have hpd : p.val ∈ d.source := hp
    change ε⁻¹ • costaTorusPosition p.val =
      ε⁻¹ • costaTorusPosition (d.symm (costaPairPlane.symm (CostaChallenge.SurfaceModel (a p))))
    rw [hpair p hp, d.left_inv hpd]
  exact costa_half_chart_isImmersion (costaRegularExteriorPosition ε)
    (contMDiff_costaRegularExteriorPosition hHM ε hε hερ).continuous q a ha hs.1
    V hV hy F hF hFi heq


end SteklovLean.Costa
