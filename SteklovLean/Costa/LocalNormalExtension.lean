module

public import SteklovLean.Costa.ArticleCutoffActualSpeed

@[expose] public section

/-! Smooth local extensions of the actual Gauss normal from normal-coordinate charts. -/
noncomputable section
namespace SteklovLean.Costa

open Set Filter Topology Manifold
open scoped ContDiff Topology

/-- An embedding sends a source neighborhood to a relative neighborhood in
its image. The ambient neighborhood form is convenient when local extensions
are glued around a closed embedded image. -/
lemma exists_nhds_inter_range_subset_image_of_isEmbedding
    {M : Type*} [TopologicalSpace M] {f : M → CostaAmbient}
    (hf : IsEmbedding f) {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) :
    ∃ V ∈ 𝓝 (f x), V ∩ Set.range f ⊆ f '' U := by
  have hUnhds : U ∈ 𝓝 x := hU.mem_nhds hx
  have hpre : f ⁻¹' (f '' U) = U := by
    ext y
    constructor
    · rintro ⟨z, hzU, hzy⟩
      have hEq : z = y := hf.injective hzy
      simpa [hEq] using hzU
    · intro hy
      exact ⟨y, hy, rfl⟩
  have himage : f '' U ∈ Filter.map f (𝓝 x) := by
    rw [Filter.mem_map]
    rw [hpre]
    exact hUnhds
  have hwithin : f '' U ∈ 𝓝[Set.range f] (f x) := by
    rw [← hf.map_nhds_eq x]
    exact himage
  exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hwithin

/-- The explicit Gauss normal is smooth on the regular parameter set. -/
lemma costaGaussNormal_contDiffOn_regular :
    ContDiffOn ℝ ∞ costaGaussNormal costaRegularParameters := by
  intro z hz
  exact (contDiffAt_costaGaussNormal hz).contDiffWithinAt

/-- Around every regular parameter, the actual Costa normal has a smooth ambient
extension on a genuine open neighborhood of the image point. The neighborhood
is obtained from the inverse chart of the normal augmentation and is restricted
so its first coordinate stays in the regular Weierstrass locus. On the local
surface sheet the extension is exactly the Gauss normal. -/
theorem exists_costa_local_normal_extension {z : ℂ} (hz : z ∈ costaRegularParameters) :
    ∃ B : (ℂ × ℝ) ≃L[ℝ] CostaAmbient,
      (∀ v : ℂ, B (v, 0) = costaEuclideanDifferential z v) ∧
      ∃ e : OpenPartialHomeomorph (ℂ × ℝ) CostaAmbient,
        (z, 0) ∈ e.source ∧
        (e : (ℂ × ℝ) → CostaAmbient) = costaNormalAugmentation B ∧
        ContDiffOn ℝ ∞ (fun x : CostaAmbient => costaGaussNormal (e.symm x).1) e.target ∧
        (∀ w : ℂ, (w, 0) ∈ e.source →
          costaGaussNormal (e.symm (costaEuclideanCover w)).1 = costaGaussNormal w) := by
  obtain ⟨B, hB, e, he0, he, hc, hi⟩ := exists_costa_smooth_normal_chart hz
  let S : Set (ℂ × ℝ) := Prod.fst ⁻¹' costaRegularParameters
  have hS : IsOpen S := isOpen_costaRegularParameters.preimage continuous_fst
  let e' := e.restrOpen S hS
  have he' : (e' : (ℂ × ℝ) → CostaAmbient) = costaNormalAugmentation B := by
    simpa [e'] using he
  have he0' : (z, 0) ∈ e'.source := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨he0, by simpa [S] using hz⟩
  have htarget : e'.target ⊆ e.target := by
    intro y hy
    have hsrc' : e'.symm y ∈ e'.source := e'.map_target hy
    rw [OpenPartialHomeomorph.restrOpen_source] at hsrc'
    have hsrc : e'.symm y ∈ e.source := hsrc'.1
    have hright : e (e'.symm y) = y := by
      simpa [e'] using e'.right_inv hy
    rw [← hright]
    exact e.map_source hsrc
  have hi' : ContDiffOn ℝ ∞ e'.symm e'.target := by
    intro y hy
    have hy' : ContDiffWithinAt ℝ ∞ e.symm e'.target y :=
      (hi y (htarget hy)).mono htarget
    simpa [e'] using hy'
  have hfirst : ContDiffOn ℝ ∞ (fun p : ℂ × ℝ => p.1) univ := by
    exact contDiff_fst.contDiffOn
  have hcoord : ContDiffOn ℝ ∞ (fun y : CostaAmbient => (e'.symm y).1) e'.target := by
    have hc' := hfirst.comp hi' (mapsTo_univ _ _)
    simpa [Function.comp_def] using hc'
  have hregular : MapsTo (fun y : CostaAmbient => (e'.symm y).1)
      e'.target costaRegularParameters := by
    intro y hy
    have hsrc' : e'.symm y ∈ e'.source := e'.map_target hy
    rw [OpenPartialHomeomorph.restrOpen_source] at hsrc'
    exact hsrc'.2
  have hnormal : ContDiffOn ℝ ∞
      (fun y : CostaAmbient => costaGaussNormal (e'.symm y).1) e'.target := by
    exact costaGaussNormal_contDiffOn_regular.comp hcoord hregular
  have hagree : ∀ w : ℂ, (w, 0) ∈ e'.source →
      costaGaussNormal (e'.symm (costaEuclideanCover w)).1 = costaGaussNormal w := by
    intro w hw
    have hw' : (w, 0) ∈ e.source := by
      have h := hw
      rw [OpenPartialHomeomorph.restrOpen_source] at h
      exact h.1
    rw [e.coe_restrOpen_symm hS]
    rw [costa_normal_chart_surface_readout B e he (w := w) hw']
  exact ⟨B, hB, e', he0', he', hnormal, hagree⟩


/-- Smooth local ambient extensions which agree on a closed set glue to a
global smooth extension by the same partition-of-unity construction. -/
theorem exists_costaCinf_extension_of_local_extensions
    (S : Set CostaAmbient) (hS : IsClosed S) (g : CostaAmbient → CostaAmbient)
    (hlocal : ∀ x ∈ S, ∃ U ∈ 𝓝 x, ∃ φ : CostaAmbient → CostaAmbient,
      ContDiffOn ℝ ∞ φ U ∧ ∀ y, y ∈ U → y ∈ S → φ y = g y) :
    ∃ F : CostaAmbient → CostaAmbient,
      ContMDiff 𝓘(ℝ, CostaAmbient) 𝓘(ℝ, CostaAmbient) ∞ F ∧
      ∀ x ∈ S, F x = g x := by
  classical
  let t : CostaAmbient → Set CostaAmbient := fun x => if x ∈ S then {g x} else univ
  have ht : ∀ x, Convex ℝ (t x) := by
    intro x
    by_cases hx : x ∈ S
    · simpa [t, hx] using (convex_singleton (g x) : Convex ℝ ({g x} : Set CostaAmbient))
    · simpa [t, hx] using (convex_univ : Convex ℝ (Set.univ : Set CostaAmbient))
  have hneighborhood : ∀ x : CostaAmbient,
      ∃ U ∈ 𝓝 x, ∃ φ : CostaAmbient → CostaAmbient,
        ContMDiffOn 𝓘(ℝ, CostaAmbient) 𝓘(ℝ, CostaAmbient) ∞ φ U ∧
        ∀ y ∈ U, φ y ∈ t y := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨U, hU, φ, hφ, hmatch⟩ := hlocal x hx
      refine ⟨U, hU, φ, hφ.contMDiffOn, ?_⟩
      intro y hy
      by_cases hyS : y ∈ S
      · simpa [t, hyS] using hmatch y hy hyS
      · simp [t, hyS]
    · refine ⟨Sᶜ, hS.isOpen_compl.mem_nhds hx, fun _ => 0,
        contDiffOn_const.contMDiffOn, ?_⟩
      intro y hy
      have hyS : y ∉ S := by simpa using hy
      simp [t, hyS]
  obtain ⟨F, hF⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    (I := 𝓘(ℝ, CostaAmbient)) (n := (⊤ : ℕ∞)) ht hneighborhood
  refine ⟨F, F.contMDiff, ?_⟩
  intro x hx
  have hmem := hF x
  simpa [t, hx] using hmem

/-- The actual Costa Gauss normal admits a global smooth ambient extension under the premise that the
Costa surface is embedded. Local extensions come from the
inverse charts of the actual normal augmentation; embeddedness is used only
to exclude other image sheets from each chosen ambient neighborhood. -/
theorem exists_costaCinf_ambient_normal_extension
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ F : CostaAmbient → CostaAmbient,
      ContMDiff 𝓘(ℝ, CostaAmbient) 𝓘(ℝ, CostaAmbient) ∞ F ∧
      ∀ q : costaRegularTorusOpen, F (costaEuclideanTorusMap q) = costaUnitNormal q := by
  let S : Set CostaAmbient := Set.range costaEuclideanTorusMap
  have hS : IsClosed S := by simpa [S] using isClosed_costaEuclideanTorusMap_range
  have hEmbedding : IsEmbedding costaEuclideanTorusMap :=
    costa_isEmbedding_of_HoffmanMeeks1985 hHM
  have hlocal : ∀ x ∈ S, ∃ U ∈ 𝓝 x, ∃ φ : CostaAmbient → CostaAmbient,
      ContDiffOn ℝ ∞ φ U ∧ ∀ y, y ∈ U → y ∈ S → φ y = costaImageNormalField y := by
    intro x hx
    obtain ⟨q, rfl⟩ := hx
    let d := chartAt ℂ q
    let z := d q
    have hz : z ∈ costaRegularParameters := by
      rw [show z = Quotient.out (q : CostaParameterTorus) from costa_source_chart_center q]
      exact costa_chart_center_regular q
    obtain ⟨B, hB, e, he0, he, hnormal, hagree⟩ :=
      exists_costa_local_normal_extension hz
    let localSheet : Set costaRegularTorusOpen :=
      d.source ∩ {r | (d r, (0 : ℝ)) ∈ e.source}
    have hlocalSheet : localSheet ∈ 𝓝 q := by
      have hcoord : ContinuousAt (fun r : costaRegularTorusOpen => (d r, (0 : ℝ))) q := by
        exact (d.continuousAt (mem_chart_source ℂ q)).prodMk continuousAt_const
      have hsecond : {r | (d r, (0 : ℝ)) ∈ e.source} ∈ 𝓝 q :=
        hcoord.preimage_mem_nhds (e.open_source.mem_nhds he0)
      have hfirst : d.source ∈ 𝓝 q := d.open_source.mem_nhds (mem_chart_source ℂ q)
      exact inter_mem hfirst hsecond
    have hqLocal : q ∈ interior localSheet :=
      mem_interior_iff_mem_nhds.mpr hlocalSheet
    obtain ⟨V, hV, hVsheet⟩ :=
      exists_nhds_inter_range_subset_image_of_isEmbedding hEmbedding
        isOpen_interior hqLocal
    have hposition : costaEuclideanTorusMap q = costaEuclideanCover z := by
      have hread := costa_source_chart_readout q (d.map_source (mem_chart_source ℂ q))
      rw [d.left_inv (mem_chart_source ℂ q)] at hread
      exact hread
    let φ : CostaAmbient → CostaAmbient := fun y => costaGaussNormal (e.symm y).1
    let U : Set CostaAmbient := V ∩ e.target
    have hU : U ∈ 𝓝 (costaEuclideanTorusMap q) := by
      have hcenter : e (z, 0) = costaEuclideanCover z := by
        calc
          e (z, 0) = costaNormalAugmentation B (z, 0) := congrFun he (z, 0)
          _ = costaEuclideanCover z := by simp [costaNormalAugmentation]
      have htarget : e.target ∈ 𝓝 (costaEuclideanTorusMap q) := by
        rw [hposition]
        have hm := e.open_target.mem_nhds (e.map_source he0)
        rw [hcenter] at hm
        exact hm
      exact inter_mem hV htarget
    refine ⟨U, hU, φ, ?_, ?_⟩
    · exact hnormal.mono inter_subset_right
    · intro y hy hyS
      have hyImage : y ∈ Set.range costaEuclideanTorusMap := by simpa [S] using hyS
      obtain ⟨r, hrSheet, hry⟩ := hVsheet ⟨hy.1, hyImage⟩
      have hrSource : r ∈ d.source := (interior_subset hrSheet).1
      have hnormalSource : (d r, (0 : ℝ)) ∈ e.source :=
        (interior_subset hrSheet).2
      have hread := costa_source_chart_readout q (d.map_source hrSource)
      rw [d.left_inv hrSource] at hread
      have hcover : costaEuclideanCover (d r) = costaEuclideanTorusMap r := hread.symm
      have hφ : φ (costaEuclideanTorusMap r) = costaGaussNormal (d r) := by
        rw [← hcover]
        exact hagree (d r) hnormalSource
      have hregular : d r ∈ costaRegularParameters := by
        have hregTorus :
            ((d.symm (d r) : costaRegularTorusOpen) : CostaParameterTorus) ∈
              costaRegularTorusDomain := (d.symm (d r)).property
        rw [costa_source_chart_inverse_projection q (w := d r) (d.map_source hrSource)] at hregTorus
        exact (mem_costaRegularTorusDomain (d r)).mp hregTorus
      have hfield : costaUnitNormal r = costaGaussNormal (d r) :=
        costaUnitNormal_eq_costaGaussNormal_of_cover hHM r (d r)
          hregular
          hcover
      rw [← hry, costaImageNormalField_eq hHM r]
      exact hφ.trans hfield.symm
  obtain ⟨F, hF, htrace⟩ := exists_costaCinf_extension_of_local_extensions S hS
    costaImageNormalField hlocal
  refine ⟨F, hF, ?_⟩
  intro q
  have h := htrace (costaEuclideanTorusMap q) ⟨q, rfl⟩
  rw [costaImageNormalField_eq hHM q] at h
  exact h


end SteklovLean.Costa
