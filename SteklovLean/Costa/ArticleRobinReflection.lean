module

public import SteklovLean.Costa.ArticleConformalTests

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory InnerProductSpace Laplacian Filter Set Metric
open scoped Topology ContDiff ComplexConjugate NNReal
set_option maxHeartbeats 1500000

local notation "D" => costaArticle_upperHalfDisk

def costaArticle_mirror_test (f : ℂ → ℝ) : ℂ → ℝ := f + f ∘ Complex.conjCLE

theorem costaArticle_mirror_test_calculus (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f)
    {a : ℝ} (ht : tsupport f ⊆ ball 0 a) :
    let g := costaArticle_mirror_test f
    ContDiff ℝ ∞ g ∧ tsupport g ⊆ ball 0 a ∧
      (∀ t : ℝ, g t = 2 * f t ∧ fderiv ℝ g t Complex.I = 0) ∧
      ∀ z : ℂ, Δ g z = Δ f z + Δ f (conj z) := by
  let L := Complex.conjCLE.toContinuousLinearMap
  have hc := hf.comp L.contDiff
  refine ⟨hf.add hc,(tsupport_add _ _).trans (union_subset ht ?_),?_,?_⟩
  · intro z hz
    have h := ht (tsupport_comp_subset_preimage f L.continuous hz)
    simpa [L,mem_ball] using h
  · intro t
    constructor
    · simp [costaArticle_mirror_test,two_mul]
    · have h := (hf.differentiable (by simp) (t : ℂ)).hasFDerivAt.add
        (((hf.differentiable (by simp) (L t)).hasFDerivAt).comp (t : ℂ) L.hasFDerivAt)
      change fderiv ℝ (f + f ∘ L) t Complex.I = 0
      rw [h.fderiv]
      simp [L]
  · intro z
    have h2 : ContDiff ℝ 2 f := hf.of_le (by simp)
    change Δ (f + f ∘ L) z = _
    rw [h2.contDiffAt.laplacian_add (h2.comp L.contDiff).contDiffAt,
      laplacian_eq_iteratedFDeriv_complexPlane (f ∘ L)]
    dsimp only
    rw [L.iteratedFDeriv_comp_right (i := 2) hf z (by simp),laplacian_eq_iteratedFDeriv_complexPlane f]
    simp [ContinuousMultilinearMap.compContinuousLinearMap_apply,iteratedFDeriv_two_apply,L,
      show (fun i : Fin 2 => conj (![Complex.I,Complex.I] i)) = ![-Complex.I,-Complex.I] by
        funext i; fin_cases i <;> simp]

def costaArticle_fold (z : ℂ) : ℂ := if 0 ≤ z.im then z else conj z

theorem costaArticle_fold_integral (r : ℝ) (g : ℂ → ℝ)
    (hg : IntegrableOn g (closedBall 0 r)) :
    (∫ z in closedBall 0 r, g z) = ∫ z in D r, g z + g (conj z) := by
  let K := Complex.conjLIE ⁻¹' D r
  have hu : D r ∪ K = closedBall 0 r := by
    ext z
    simp [K,costaArticle_upperHalfDisk,mem_closedBall]
    grind
  have hd : AEDisjoint volume (D r) K := by
    let S := LinearMap.ker Complex.imCLM.toLinearMap
    have hs : S ≠ ⊤ := by
      intro h
      have hi : Complex.I ∈ S := h.symm ▸ Submodule.mem_top
      have : Complex.I.im = 0 := hi
      simp at this
    refine measure_mono_null ?_ (Measure.addHaar_submodule volume S hs)
    intro z hz
    have h : z.im ≤ 0 := by simpa using hz.2.2
    exact le_antisymm h hz.1.2
  have hm := (costaArticle_upperHalfDisk_compact r).measurableSet
  have hk : MeasurableSet K := hm.preimage Complex.conjLIE.continuous.measurable
  have hi := hg.mono_set (show K ⊆ closedBall 0 r from hu ▸ subset_union_right)
  have hi' := hg.mono_set (show D r ⊆ closedBall 0 r from inter_subset_left)
  have hpre : Complex.conjLIE ⁻¹' K = D r := by ext; simp [K]
  have he := Complex.conjLIE.measurePreserving
  have hj := (he.restrict_preimage hk).integrable_comp_of_integrable hi.integrable
  rw [hpre] at hj
  change Integrable (fun z => g (conj z)) (volume.restrict (D r)) at hj
  rw [← hu,setIntegral_union₀ hd hk.nullMeasurableSet hi' hi,integral_add hi' hj]
  have hmap := he.setIntegral_preimage_emb (Complex.conjLIE.continuous.measurableEmbedding Complex.conjLIE.injective) g K
  rw [hpre] at hmap
  exact congrArg (_ + ·) hmap.symm

theorem costaArticle_fold_upper {r : ℝ} {z : ℂ} (hz : z ∈ D r) :
    costaArticle_fold z = z ∧ costaArticle_fold (conj z) = z := by
  refine ⟨by unfold costaArticle_fold; split; rfl; exact False.elim (by rename_i h; exact h hz.2),?_⟩
  unfold costaArticle_fold
  split
  · rename_i h
    have hi : z.im = 0 := le_antisymm (by simpa using h) hz.2
    apply Complex.ext <;> simp [hi]
  · simp

theorem costaArticle_fold_integrable {r : ℝ} {f : ℂ → ℝ} (h : IntegrableOn f (D r)) :
    IntegrableOn (f ∘ costaArticle_fold) (closedBall 0 r) := by
  let K := Complex.conjLIE ⁻¹' D r
  have hu : D r ∪ K = closedBall 0 r := by
    ext z
    simp [K,costaArticle_upperHalfDisk,mem_closedBall]
    grind
  have hm := (costaArticle_upperHalfDisk_compact r).measurableSet
  rw [← hu]
  apply IntegrableOn.union
  · apply h.congr_fun _ hm
    intro z hz
    simp [(costaArticle_fold_upper hz).1]
  · have hi := (Complex.conjLIE.measurePreserving.restrict_preimage hm).integrable_comp_of_integrable h.integrable
    apply IntegrableOn.congr_fun hi _ (hm.preimage Complex.conjLIE.continuous.measurable)
    intro z hz
    have he := (costaArticle_fold_upper hz).2
    change costaArticle_fold (conj (conj z)) = conj z at he
    simp only [starRingEnd_self_apply] at he
    exact congrArg f he.symm

variable {s : ℝ} {q : CostaPhysicalHoleBoundary s} (P : CostaArticleConformalPatch s q)

theorem CostaArticleConformalPatch.reading_integrable
    (v : CostaPhysicalHoleCarrier s → ℝ) (hv : Integrable v (costaPhysicalHoleFlatAreaMeasure s)) :
    IntegrableOn (costaArticle_patch_reading s v P.e) (D P.r) := by
  let j := fun z : ℂ => ENNReal.ofReal (‖deriv (⇑P.e) z‖ ^ 2)
  have hm := (costaArticle_upperHalfDisk_compact P.r).measurableSet
  have hi : IntegrableOn (costaArticle_patch_reading s v P.e) (D P.r) (volume.withDensity j) := by
    rw [integrableOn_iff_comap_subtypeVal hm]
    apply (P.area_map.integrable_comp_of_integrable hv.integrableOn).congr
    exact ae_of_all _ fun z => (costaArticle_patch_reading_apply s v P.e z.val
      ((P.side _ z.property.1).mpr z.property.2)).symm
  have hj : Measurable j := ((measurable_deriv (⇑P.e)).norm.pow_const 2).ennreal_ofReal
  rw [IntegrableOn,restrict_withDensity hm,
    integrable_withDensity_iff_integrable_smul' hj (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
  have hn (z : ℂ) (hz : z ∈ D P.r) : deriv (⇑P.e) z ≠ 0 := by
    have hd := (P.inverse z hz.1).differentiableAt.hasDerivAt.comp z
      (P.analytic z hz.1).differentiableAt.hasDerivAt
    have he : P.e.symm ∘ P.e =ᶠ[𝓝 z] id := by
      filter_upwards [P.e.open_source.mem_nhds (P.source hz.1)] with x hx
      exact P.e.left_inv hx
    have h1 := (hd.congr_of_eventuallyEq he.symm).unique (hasDerivAt_id _)
    intro h
    simp [h] at h1
  have hc : ContinuousOn (fun z => (‖deriv (⇑P.e) z‖ ^ 2)⁻¹) (D P.r) :=
    fun z hz => (((P.analytic z hz.1).deriv.continuousAt.norm.pow 2).inv₀
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (hn z hz)))).continuousWithinAt
  apply (IntegrableOn.mul_continuousOn hi hc (costaArticle_upperHalfDisk_compact _)).congr_fun _ hm
  intro z hz
  simp only [j,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
  field_simp [norm_ne_zero_iff.mpr (hn z hz)]

local notation "σ" => costaArticle_fold

theorem costaArticle_reflected_robin {r a s : ℝ} (u V F : ℂ → ℝ) (Y k g : ℝ → ℝ)
    (hu : IntegrableOn u (D r)) (hv : ContinuousOn V (D r)) (hf : IntegrableOn F (D r))
    (he : ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ ball 0 a →
      (∫ z in D r, (Δ ψ z + V z * ψ z) * u z - F z * ψ z) =
      ∫ t in closedBall (0 : ℝ) a, (-fderiv ℝ ψ t Complex.I + k t * s⁻¹ * ψ t) * Y t -
        k t * g t * ψ t)
    (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (ht : tsupport ψ ⊆ ball 0 a) :
    (∫ z in closedBall (0 : ℂ) r,
      Δ ψ z * u (σ z) - (F (σ z) - u (σ z) * V (σ z)) * ψ z) =
    ∫ t in closedBall (0 : ℝ) a, 2 * k t * (s⁻¹ * Y t - g t) * ψ t := by
  obtain ⟨hg,hs,ha,hd⟩ := costaArticle_mirror_test_calculus ψ hψ ht
  have h := he (costaArticle_mirror_test ψ) hg hs
  have hl := costaPlane_C2_laplacian_continuous ψ (hψ.of_le (by simp))
  have hi := (costaArticle_fold_integrable hu).mul_continuousOn hl.continuousOn
    (isCompact_closedBall _ _)
  have hj := (costaArticle_fold_integrable (hf.sub
    (hu.mul_continuousOn hv (costaArticle_upperHalfDisk_compact _)))).mul_continuousOn
      hψ.continuous.continuousOn (isCompact_closedBall _ _)
  have hi' : IntegrableOn (fun z => Δ ψ z * u (σ z)) (closedBall 0 r) := by
    simpa only [Function.comp_apply,mul_comm] using hi
  rw [costaArticle_fold_integral r (fun z => Δ ψ z * u (σ z) - (F (σ z) - u (σ z) * V (σ z)) * ψ z) (hi'.sub hj)]
  refine Eq.trans ?_ (h.trans ?_)
  · apply setIntegral_congr_fun (costaArticle_upperHalfDisk_compact _).measurableSet
    intro z hz
    obtain ⟨h1,h2⟩ := costaArticle_fold_upper hz
    dsimp only
    rw [h1,h2,hd z]
    simp only [costaArticle_mirror_test,Pi.add_apply,Function.comp_apply,Complex.conjCLE_apply]
    ring
  · apply setIntegral_congr_fun isClosed_closedBall.measurableSet
    intro t _
    dsimp only
    rw [(ha t).1,(ha t).2]
    ring

theorem costaArticle_reflected_weak_equation (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ > 0, ∀ s (hs : 0 < s), s < δ →
      ∀ (ha : s < costaBoundaryAtlasRadius H) (hn : s < costaBoundaryNormalRadius H)
        (q : CostaPhysicalHoleBoundary s), ∃ P : CostaArticleConformalPatch s q,
      ∃ a : ℝ, 0 < a ∧ a < P.r ∧ ∃ p : ℝ → CostaPhysicalHoleBoundary s, Continuous p ∧
        (∀ t, |t| ≤ a → (p t).val = costaTorusProjection (P.e t)) ∧
        ∀ (α : ℝ≥0), α ≤ 1 → ∀ (m : ℝ) (hm : 0 < m)
        (hf : ∀ x : CostaPhysicalHoleBoundary s, m ≤ Real.exp (costaConformalLogFactor
          (costaPhysicalBoundaryToRegular H s ha x)))
        (f : C(CostaPhysicalHoleCarrier s,ℝ)) (g : C(CostaPhysicalHoleBoundary s,ℝ))
        (U : costaArticlePhysicalHoleEnergyCompletion H s hs ha hn α),
      let W := costaArticlePhysicalHoleCompletedValueL2 H s hs ha hn α
      let Y := costaArticleCompletedTrace H s hs ha hn α m hm hf U
      (∀ v, inner ℝ U v - (costaCompactifiedPotentialSup + 1) * inner ℝ (W U) (W v) =
        (costaArticlePhysicalHoleMixedForcing H s hs ha hn m hm hf α (-f) g).fromCompletion v) →
      ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ ball 0 a →
      let j := fun z => ‖deriv (⇑P.e) z‖ ^ 2
      let k := fun t : ℝ => ‖deriv (⇑P.e) t‖ * costaArticlePhysicalHoleShiftedRobinExponential H s hs ha (p t)
      let u := costaArticle_patch_reading s (W U) P.e
      let F := costaArticle_patch_reading s f P.e
      (∫ z in closedBall (0 : ℂ) P.r, Δ ψ z * u (σ z) -
        (j (σ z) * F (σ z) - u (σ z) *
          (j (σ z) * costaCompactifiedPotential (costaTorusProjection (P.e (σ z))))) * ψ z) =
      ∫ t in closedBall (0 : ℝ) a, 2 * k t * (s⁻¹ * Y (p t) - g (p t)) * ψ t := by
  obtain ⟨δ,hδ,h⟩ := costaArticle_local_weak_robin H
  refine ⟨δ,hδ,?_⟩
  intro s hs hd ha hn q
  obtain ⟨P,a,hpos,hlt,p,hp,hval,he⟩ := h s hs hd ha hn q
  refine ⟨P,a,hpos,hlt,p,hp,hval,?_⟩
  intro α hl m hm hf f g U W Y hu ψ hψ ht j k u F
  let : IsFiniteMeasure (costaPhysicalHoleFlatAreaMeasure s) :=
    costaPhysicalHoleFlatAreaMeasure_isFinite s
  have hv := P.reading_integrable (W U) ((Lp.memLp (W U)).integrable (by norm_num))
  have hF := P.reading_integrable f (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hj : ContinuousOn j (D P.r) := fun z hz =>
    ((P.analytic z hz.1).deriv.continuousAt.norm.pow 2).continuousWithinAt
  have hV : ContinuousOn (fun z => j z * costaCompactifiedPotential (costaTorusProjection (P.e z)))
      (D P.r) := hj.mul ((continuous_costaCompactifiedPotential.comp
        isCoveringMap_costaTorusProjection.continuous).comp_continuousOn
          (P.e.continuousOn.mono (inter_subset_left.trans P.source)))
  have hF' : IntegrableOn (fun z => j z * F z) (D P.r) := by
    simpa only [mul_comm,F] using hF.mul_continuousOn hj (costaArticle_upperHalfDisk_compact _)
  exact costaArticle_reflected_robin u _ _ (Y ∘ p) k (g ∘ p) hv hV hF'
    (he α hl m hm hf f g U hu) ψ hψ ht

theorem CostaArticleConformalPatch.line_density_integrable
    (H : HoffmanMeeks1985CostaEmbeddedness) (hs : 0 < s) (ha : s < costaBoundaryAtlasRadius H)
    (a : ℝ) (ha' : 0 < a) (p : ℝ → CostaPhysicalHoleBoundary s)
    (hp : ∀ t, |t| ≤ a → (p t).val = costaTorusProjection (P.e t)) :
    ∃ b : ℝ, 0 < b ∧ b ≤ a ∧
      ∀ (Y : Lp ℝ 2 (costaPhysicalHoleBoundaryRiemannianMeasure H s hs ha))
        (g : C(CostaPhysicalHoleBoundary s,ℝ)),
      IntegrableOn (fun t : ℝ => 2 * (‖deriv (⇑P.e) t‖ *
        costaArticlePhysicalHoleShiftedRobinExponential H s hs ha (p t)) *
        (s⁻¹ * Y (p t) - g (p t))) (closedBall 0 b) := by
  obtain ⟨d,hd,_,p',_,hp',hm⟩ := P.length_map H hs ha
  let b := min d a
  let K := closedBall (0 : ℝ) b
  refine ⟨b,lt_min hd ha',min_le_right _ _,?_⟩
  intro Y g
  let μ := costaPhysicalHoleBoundaryRiemannianMeasure H s hs ha
  let : IsFiniteMeasure μ := costaPhysicalHoleBoundaryRiemannianMeasure_isFinite H s hs ha
  let E := costaArticlePhysicalHoleShiftedRobinExponential H s hs ha
  have ig : Integrable g μ :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hv : Integrable (fun x => 2 * E x * (s⁻¹ * Y x - g x)) μ := by
    have hi : IntegrableOn (fun x => s⁻¹ * Y x - g x) univ μ :=
      ((((Lp.memLp Y).integrable (by norm_num)).const_mul s⁻¹).sub ig).integrableOn
    simpa only [integrableOn_univ,Pi.mul_apply,mul_comm] using
      hi.mul_continuousOn ((continuous_const (y := (2:ℝ))).mul E.continuous).continuousOn isCompact_univ
  have h := (hm K (isCompact_closedBall _ _) (closedBall_subset_closedBall
    (min_le_left _ _))).2.integrable_comp_of_integrable hv.integrableOn
  have hj : Measurable (fun t : ℝ => ENNReal.ofReal ‖deriv (⇑P.e) t‖) :=
    ((measurable_deriv (⇑P.e)).comp Complex.measurable_ofReal).norm.ennreal_ofReal
  rw [integrable_withDensity_iff_integrable_smul' hj (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
  apply h.congr
  filter_upwards [ae_restrict_mem (isCompact_closedBall (0 : ℝ) b).measurableSet] with t ht
  have ht' : |t| ≤ min d a := by simpa [K,b,mem_closedBall] using ht
  have he : p' t = p t := Subtype.ext ((hp' t (le_min_iff.mp ht').1).trans
    (hp t (le_min_iff.mp ht').2).symm)
  simp only [Function.comp_apply,he,ENNReal.toReal_ofReal (norm_nonneg _),smul_eq_mul,E]
  ring

end SteklovLean.Costa
