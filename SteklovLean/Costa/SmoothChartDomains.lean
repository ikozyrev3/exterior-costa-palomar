module

public import SteklovLean.Costa.PhysicalLevelCharts
public import SteklovLean.Costa.SmoothPhysicalLevelCharts
import all Mathlib.Analysis.Calculus.Implicit

@[expose] public section

/-! Fixed open smooth domains for genuine local inverse charts. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set Manifold
open scoped Topology ContDiff Manifold

lemma smooth_local_inverse_restrict_open
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : OpenPartialHomeomorph E F) {S : Set E} (hS : IsOpen S)
    (hf : ContDiffOn ℝ ∞ e S) {z : E} (hz : z ∈ e.source) (hzS : z ∈ S)
    (hD : (fderiv ℝ e z).IsInvertible) :
    ∃ d : OpenPartialHomeomorph E F,
      z ∈ d.source ∧ d.source ⊆ S ∧ (d : E → F) = e ∧ (d.symm : F → E) = e.symm ∧
        ContDiffOn ℝ ∞ d d.source ∧ ContDiffOn ℝ ∞ d.symm d.target := by
  have hC := hf.contDiffAt (hS.mem_nhds hzS)
  have hDf := hC.continuousAt_fderiv (by norm_num)
  obtain ⟨B, hB⟩ := hD
  have hnear : ∀ᶠ x in 𝓝 z, (fderiv ℝ e x).IsInvertible := by
    have hn : Set.range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) ∈ 𝓝 (fderiv ℝ e z) := by
      rw [← hB]
      exact B.nhds
    exact (hDf.eventually hn).mono (fun _ h => h)
  obtain ⟨U, hUsub, hU, hzU⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (hS.mem_nhds hzS) hnear)
  let d := e.restrOpen U hU
  have hsource : d.source = e.source ∩ U := rfl
  have hsub : d.source ⊆ S := fun x hx => (hUsub hx.2).1
  refine ⟨d, ⟨hz, hzU⟩, hsub, rfl, rfl, ?_, ?_⟩
  · exact hf.mono hsub
  · intro y hy
    have hx : d.symm y ∈ d.source := d.map_target hy
    have hCx : ContDiffAt ℝ ∞ e (d.symm y) := hf.contDiffAt (hS.mem_nhds (hsub hx))
    obtain ⟨C, hCeq⟩ := (hUsub hx.2).2
    have hd : HasFDerivAt d (C : E →L[ℝ] F) (d.symm y) := by
      change HasFDerivAt e (C : E →L[ℝ] F) (d.symm y)
      rw [hCeq]
      exact (hCx.differentiableAt (by simp)).hasFDerivAt
    exact (d.contDiffAt_symm hy hd hCx).contDiffWithinAt

lemma complex_scalar_regular_level_chart_on_open {f : ℂ → ℝ} {z : ℂ}
    (hSmooth : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ f w) (hD : fderiv ℝ f z ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ (ℝ × (fderiv ℝ f z).ker),
      z ∈ e.source ∧ e z = (f z, 0) ∧ (∀ w, (e w).1 = f w) ∧
        ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hf := hSmooth.self_of_nhds
  let L := fderiv ℝ f z
  have hL : L.toLinearMap ≠ 0 := by
    intro he
    apply hD
    ext v
    change L.toLinearMap v = 0
    rw [he]
    rfl
  have hsurj : L.range = ⊤ := Module.Dual.range_eq_top_of_ne_zero hL
  have hker := L.ker_closedComplemented_of_finiteDimensional_range
  have hstrict := hf.hasStrictFDerivAt' (hf.differentiableAt (by simp)).hasFDerivAt (by simp)
  let φ := hstrict.implicitFunctionDataOfComplemented f L hsurj hker
  obtain ⟨S, hSsub, hS, hzS⟩ := _root_.mem_nhds_iff.mp hSmooth
  have hprod (w : ℂ) (hw : w ∈ S) : ContDiffAt ℝ ∞ φ.prodFun w := by
    change ContDiffAt ℝ ∞ (fun v => (f v, Classical.choose hker (v-z))) w
    have hfw : ContDiffAt ℝ ∞ f w := hSsub hw
    exact hfw.prodMk ((Classical.choose hker).contDiff.contDiffAt.comp w
      (contDiffAt_id.sub contDiffAt_const))
  let B := L.equivProdOfSurjectiveOfIsCompl φ.rightDeriv φ.range_leftDeriv
    φ.range_rightDeriv φ.isCompl_ker
  have hd : HasFDerivAt φ.prodFun (B : ℂ →L[ℝ] ℝ × L.ker) z :=
    φ.hasStrictFDerivAt.hasFDerivAt
  let e := (hprod z hzS).toOpenPartialHomeomorph φ.prodFun hd (by simp)
  have hsource : z ∈ e.source := (hprod z hzS).mem_toOpenPartialHomeomorph_source hd (by simp)
  have hOn : ContDiffOn ℝ ∞ e S := fun w hw => (hprod w hw).contDiffWithinAt
  have hInv : (fderiv ℝ e z).IsInvertible := by
    change (fderiv ℝ φ.prodFun z).IsInvertible
    rw [hd.fderiv]
    exact ContinuousLinearMap.isInvertible_equiv
  obtain ⟨d, hdz, _, hde, hdinv, hdOn, hdinvOn⟩ :=
    smooth_local_inverse_restrict_open e hS hOn hsource hzS hInv
  refine ⟨d, hdz, ?_, ?_, hdOn, hdinvOn⟩
  · rw [hde]
    change (f z, Classical.choose hker (z-z)) = (f z, 0)
    simp
  · intro w
    rw [hde]
    rfl

lemma costaEuclideanPosition_norm_eventually_contDiffAt {z : ℂ}
    (hz : z ∈ costaRegularParameters) (hp : 0 < ‖costaEuclideanCover z‖) :
    ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (fun v => ‖costaEuclideanCover v‖) w := by
  have hreg : ∀ᶠ w in 𝓝 z, w ∈ costaRegularParameters :=
    isOpen_costaRegularParameters.mem_nhds hz
  have hpos : ∀ᶠ w in 𝓝 z, 0 < ‖costaEuclideanCover w‖ :=
    (hasFDerivAt_costaEuclideanCover hz).continuousAt.norm.eventually (lt_mem_nhds hp)
  filter_upwards [hreg, hpos] with w hw hwp
  exact (contDiffAt_costaEuclideanCover hw).norm ℝ (norm_pos_iff.mp hwp)

lemma costa_cover_trans_smooth_on
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : OpenPartialHomeomorph ℂ CostaParameterTorus)
    (hp : (p : ℂ → CostaParameterTorus) = costaTorusProjection)
    (e : OpenPartialHomeomorph ℂ F) (he : ContDiffOn ℝ ∞ e e.source)
    (hei : ContDiffOn ℝ ∞ e.symm e.target) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, F) ∞ (p.symm.trans e) (p.symm.trans e).source ∧
      ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, ℂ) ∞ (p.symm.trans e).symm (p.symm.trans e).target := by
  constructor
  · intro q hq
    have hqp : q ∈ p.target ∧ p.symm q ∈ e.source := hq
    have heA := he.contDiffAt (e.open_source.mem_nhds hqp.2)
    exact (heA.contMDiffAt.comp q (contMDiffAt_costa_cover_inverse p hp q hqp.1)).contMDiffWithinAt
  · intro y hy
    have hye : y ∈ e.target ∧ e.symm y ∈ p.source := hy
    have heiA := hei.contDiffAt (e.open_target.mem_nhds hye.1)
    have hpA : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ p (e.symm y) := by
      rw [hp]
      exact contMDiff_costaTorusProjection _
    exact (hpA.comp y heiA.contMDiffAt).contMDiffWithinAt

lemma costa_exists_physical_hole_open_level_chart_radius
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ costaPhysicalHoleFrontierRadius hHM ∧
      ∀ ε : ℝ, 0 < ε → ε < ρ → ∀ q ∈ frontier (costaPhysicalHoleDomain ε),
        ∃ z : ℂ, costaTorusProjection z = q ∧ z ∈ costaRegularParameters ∧
          Module.finrank ℝ (fderiv ℝ (fun w => ‖costaEuclideanCover w‖) z).ker = 1 ∧
          ∃ e : CostaPositionLevelChartAt z,
            z ∈ e.source ∧ e z = (ε, 0) ∧
              (∀ w, (e w).1 = ‖costaEuclideanCover w‖) ∧
              ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
              (∀ᶠ w in 𝓝 z,
                (costaTorusProjection w ∈ frontier (costaPhysicalHoleDomain ε) ↔ (e w).1 = ε) ∧
                (costaTorusProjection w ∈ costaPhysicalHoleDomain ε ↔ ε ≤ (e w).1)) := by
  obtain ⟨r, hr, _, hb⟩ := costa_exists_physical_radial_regular_radius hHM
  let ρ := min (costaPhysicalHoleFrontierRadius hHM) r
  refine ⟨ρ, lt_min (costaPhysicalHoleFrontierRadius_pos hHM) hr, min_le_left _ _,
    fun ε hε hερ q hq => ?_⟩
  have hεfront : ε < costaPhysicalHoleFrontierRadius hHM := hερ.trans_le (min_le_left _ _)
  have hs := hq
  rw [costaPhysicalHoleDomain_frontier_eq_sphere hHM ε hε hεfront] at hs
  let qreg : costaRegularTorusOpen := ⟨q, hs.1⟩
  have hqnorm : ‖costaEuclideanTorusMap qreg‖ = ε := hs.2
  have hεr : ε ≤ 4 * r := by
    have : ρ ≤ r := min_le_right _ _
    linarith
  obtain ⟨z, hproj, _, hz, _, hD⟩ := hb qreg (hqnorm ▸ hε) (hqnorm ▸ hεr)
  have hn : ‖costaEuclideanCover z‖ = ε :=
    ((costaTorusPositionNorm_coe hz).symm.trans (congrArg costaTorusPositionNorm hproj)).trans hs.2
  obtain ⟨e, hsource, hez, hefst, heC, heinv⟩ := complex_scalar_regular_level_chart_on_open
    (costaEuclideanPosition_norm_eventually_contDiffAt hz (hn ▸ hε)) hD
  refine ⟨z, hproj, hz, complex_scalar_regular_level_kernel_finrank hD,
    e, hsource, ?_, hefst, heC, heinv, ?_⟩
  · rw [hez, hn]
  · exact costaPositionLevelChart_side_germ hHM ε hε hεfront z hz e hefst

lemma costaPositionLevelChart_open_torus_transfer
    (ε : ℝ) (z : ℂ) (e : CostaPositionLevelChartAt z) (hz : z ∈ e.source)
    (hez : e z = (ε, 0)) (he : ContDiffOn ℝ ∞ e e.source)
    (hei : ContDiffOn ℝ ∞ e.symm e.target)
    (hside : ∀ᶠ w in 𝓝 z,
      (costaTorusProjection w ∈ frontier (costaPhysicalHoleDomain ε) ↔ (e w).1 = ε) ∧
      (costaTorusProjection w ∈ costaPhysicalHoleDomain ε ↔ ε ≤ (e w).1)) :
    ∃ d : OpenPartialHomeomorph CostaParameterTorus
        (ℝ × (fderiv ℝ (fun w => ‖costaEuclideanCover w‖) z).ker),
      costaTorusProjection z ∈ d.source ∧ d (costaTorusProjection z) = (ε, 0) ∧
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × (fderiv ℝ (fun w => ‖costaEuclideanCover w‖) z).ker) ∞ d d.source ∧
        ContMDiffOn 𝓘(ℝ, ℝ × (fderiv ℝ (fun w => ‖costaEuclideanCover w‖) z).ker) 𝓘(ℝ, ℂ) ∞ d.symm d.target ∧
        (∀ q ∈ d.source,
          (q ∈ frontier (costaPhysicalHoleDomain ε) ↔ (d q).1 = ε) ∧
          (q ∈ costaPhysicalHoleDomain ε ↔ ε ≤ (d q).1)) := by
  obtain ⟨p, hp, hf⟩ := isLocalHomeomorph_costaTorusProjection z
  have hpz : p z = costaTorusProjection z := congrFun hf.symm z
  have htarget : costaTorusProjection z ∈ p.target := hpz ▸ p.map_source hp
  have hinv : p.symm (costaTorusProjection z) = z := by rw [← hpz, p.left_inv hp]
  let c := p.symm.trans e
  have hcsource : costaTorusProjection z ∈ c.source := by
    change costaTorusProjection z ∈ p.target ∧ p.symm (costaTorusProjection z) ∈ e.source
    refine ⟨htarget, ?_⟩
    rw [hinv]
    exact hz
  have hcz : c (costaTorusProjection z) = (ε, 0) := by
    change e (p.symm (costaTorusProjection z)) = (ε, 0)
    rw [hinv]
    exact hez
  have hsmooth := costa_cover_trans_smooth_on p hf.symm e he hei
  have hs : ∀ᶠ q in 𝓝 (costaTorusProjection z),
      (q ∈ frontier (costaPhysicalHoleDomain ε) ↔ (c q).1 = ε) ∧
      (q ∈ costaPhysicalHoleDomain ε ↔ ε ≤ (c q).1) := by
    have hs' : ∀ᶠ q in 𝓝 (costaTorusProjection z),
        (costaTorusProjection (p.symm q) ∈ frontier (costaPhysicalHoleDomain ε) ↔ (e (p.symm q)).1 = ε) ∧
        (costaTorusProjection (p.symm q) ∈ costaPhysicalHoleDomain ε ↔ ε ≤ (e (p.symm q)).1) := by
      have ht := (p.symm.continuousAt htarget).tendsto
      rw [hinv] at ht
      exact ht.eventually hside
    filter_upwards [hs', p.open_target.mem_nhds htarget] with q hq hqt
    have hproj : costaTorusProjection (p.symm q) = q := by rw [hf]; exact p.right_inv hqt
    change (q ∈ frontier (costaPhysicalHoleDomain ε) ↔ (e (p.symm q)).1 = ε) ∧
      (q ∈ costaPhysicalHoleDomain ε ↔ ε ≤ (e (p.symm q)).1)
    simpa only [hproj] using hq
  obtain ⟨U, hUsub, hU, hzU⟩ := _root_.mem_nhds_iff.mp hs
  let d := c.restrOpen U hU
  refine ⟨d, ⟨hcsource, hzU⟩, hcz, ?_, ?_, ?_⟩
  · exact hsmooth.1.mono inter_subset_left
  · apply hsmooth.2.mono
    intro y hy
    exact hy.1
  · intro q hq
    exact hUsub hq.2

lemma costa_exists_smooth_physical_hole_open_torus_charts
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ costaPhysicalHoleFrontierRadius hHM ∧
      ∀ ε : ℝ, 0 < ε → ε < ρ → ∀ q ∈ frontier (costaPhysicalHoleDomain ε),
        ∃ z : ℂ, costaTorusProjection z = q ∧
          Module.finrank ℝ (fderiv ℝ (fun w => ‖costaEuclideanCover w‖) z).ker = 1 ∧
          ∃ d : OpenPartialHomeomorph CostaParameterTorus
              (ℝ × (fderiv ℝ (fun w => ‖costaEuclideanCover w‖) z).ker),
            q ∈ d.source ∧ d q = (ε, 0) ∧
              ContMDiffOn 𝓘(ℝ, ℂ)
                𝓘(ℝ, ℝ × (fderiv ℝ (fun w => ‖costaEuclideanCover w‖) z).ker) ∞ d d.source ∧
              ContMDiffOn 𝓘(ℝ, ℝ × (fderiv ℝ (fun w => ‖costaEuclideanCover w‖) z).ker)
                𝓘(ℝ, ℂ) ∞ d.symm d.target ∧
              (∀ p ∈ d.source,
                (p ∈ frontier (costaPhysicalHoleDomain ε) ↔ (d p).1 = ε) ∧
                (p ∈ costaPhysicalHoleDomain ε ↔ ε ≤ (d p).1)) := by
  obtain ⟨ρ, hρ, hρle, hb⟩ := costa_exists_physical_hole_open_level_chart_radius hHM
  refine ⟨ρ, hρ, hρle, fun ε hε hερ q hq => ?_⟩
  obtain ⟨z, hproj, _, hfin, e, hsource, hez, _, heOn, heinvOn, hside⟩ := hb ε hε hερ q hq
  obtain ⟨d, hdsource, hdz, hdOn, hdinvOn, hdside⟩ :=
    costaPositionLevelChart_open_torus_transfer ε z e hsource hez heOn heinvOn hside
  refine ⟨z, hproj, hfin, d, ?_, ?_, hdOn, hdinvOn, hdside⟩
  · simpa only [hproj] using hdsource
  · simpa only [hproj] using hdz

lemma costa_smooth_chart_transition_contDiffOn
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (c : OpenPartialHomeomorph CostaParameterTorus F)
    (d : OpenPartialHomeomorph CostaParameterTorus G)
    (hci : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, ℂ) ∞ c.symm c.target)
    (hd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, G) ∞ d d.source) :
    ContDiffOn ℝ ∞ (d ∘ c.symm) (c.target ∩ c.symm ⁻¹' d.source) := by
  apply contMDiffOn_iff_contDiffOn.mp
  exact hd.comp (hci.mono inter_subset_left) inter_subset_right

end SteklovLean.Costa
