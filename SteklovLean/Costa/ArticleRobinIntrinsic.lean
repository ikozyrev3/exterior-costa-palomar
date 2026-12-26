module

public import SteklovLean.Costa.ArticleRobinRegularity

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter Manifold Metric Set MeasureTheory
open scoped ContDiff Manifold Topology Bundle NNReal
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.style.haveILetI false

local notation "B" => CostaPhysicalHoleBoundary
local notation "π₀" => costaTorusProjection

-- The lift calculation follows ActualGTRobinPhysicalCurve, with signed speed
-- in place of the special orientation of the saddle parametrization.
theorem costaArticle_frontier_signed_deriv
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (z : ℝ → ℂ) (hz : ContDiff ℝ ∞ z)
    (hfront : ∀ t, π₀ (z t) ∈ frontier (costaPhysicalHoleDomain ε)) :
    let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
    letI := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
    letI := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
    let q := costaPhysicalHoleFrontierCurve ε z hfront
    ∀ f : B ε → ℝ, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f → ∀ s : ℝ,
      HasDerivAt (f ∘ q) (costaBoundaryArclengthDerivative hHM ε hε hεnormal f (q s) *
        inner ℝ (deriv z s) (complexCovectorUnitTangent (costaBoundaryFlatLevelCovector ε (q s)))) s := by
  intro hεatlas q f hf s
  letI := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  letI := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  let v := complexCovectorUnitTangent (costaBoundaryFlatLevelCovector ε (q s))
  let a := inner ℝ (deriv z s) v
  have hqmdiff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) q s :=
    (contMDiffAt_costaPhysicalHoleFrontierCurve hHM ε hε hεatlas
      z hz hfront s).mdifferentiableAt (by simp)
  have hfmdiff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f (q s) :=
    hf.mdifferentiableAt (by norm_num)
  have hchain := mvfderiv_comp_apply (f := q) s hfmdiff hqmdiff (1 : ℝ)
  have hderivComp : deriv (f ∘ q) s = mvfderiv 𝓘(ℝ, ℝ)
      (f ∘ q) s 1 := by
    rw [mvfderiv, mfderiv_eq_fderiv]
    exact (fderiv_apply_one_eq_deriv (f := f ∘ q) (x := s)).symm
  have hTangent : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) q s 1 =
      a • costaBoundaryCanonicalTangent hHM ε hε hεnormal (q s) := by
    obtain ⟨p, hp, hproj⟩ := isLocalHomeomorph_costaTorusProjection (z s)
    have hpz : p (z s) = (q s).val := by
      change p (z s) = costaTorusProjection (z s)
      exact congrFun hproj.symm (z s)
    have htarget : (q s).val ∈ p.target := hpz ▸ p.map_source hp
    let L : CostaPhysicalHoleBoundary ε → ℂ := fun r => p.symm r.val
    have hL : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ L (q s) := by
      have hInv := contMDiffAt_costa_cover_inverse p hproj.symm (q s).val htarget
      have hinc := (contMDiff_costaPhysicalBoundary_inclusion hHM ε hε hεatlas) (q s)
      simpa only [L, Function.comp_def] using hInv.comp (q s) hinc
    have hprojNear : ∀ᶠ r : CostaPhysicalHoleBoundary ε in 𝓝 (q s),
        costaTorusProjection (L r) = r.val := by
      have hnear := continuousAt_subtype_val.eventually
        (p.open_target.mem_nhds htarget)
      filter_upwards [hnear] with r hr
      calc
        costaTorusProjection (p.symm r.val) = p (p.symm r.val) := by rw [hproj]
        _ = r.val := p.right_inv hr
    have hLiftEq : (L ∘ q) =ᶠ[𝓝 s] z := by
      have hnear := hz.continuous.continuousAt.eventually (p.open_source.mem_nhds hp)
      filter_upwards [hnear] with u hu
      calc
        p.symm (costaTorusProjection (z u)) = p.symm (p (z u)) := by rw [hproj]
        _ = z u := p.left_inv hu
    have hLiftDeriv : deriv (L ∘ q) s = deriv z s := hLiftEq.deriv_eq
    have hqdiff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) q s := hqmdiff
    have hcompL := mfderiv_comp_apply (g := L) s
      (hL.mdifferentiableAt (by simp)) hqdiff (1 : ℝ)
    have hLiftMFDeriv' : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ)
        (L ∘ q) s 1 = deriv (L ∘ q) s := by
      rw [mfderiv_eq_fderiv]
      exact fderiv_apply_one_eq_deriv (f := L ∘ q) (x := s)
    have hLiftMFDeriv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) L (q s)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) q s 1) = deriv z s := by
      exact hcompL.symm.trans (hLiftMFDeriv'.trans hLiftDeriv)
    have hflatCurve : costaBoundaryFlatDifferential hHM ε hε hεatlas (q s)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) q s 1) = deriv z s := by
      rw [costaBoundaryFlatDifferential_eq_lift hHM ε hε hεatlas
        (q s) L hL hprojNear]
      exact hLiftMFDeriv
    let T := costaBoundaryCanonicalTangent hHM ε hε hεnormal (q s)
    have hv : ‖v‖ = 1 := complexCovectorUnitTangent_norm _
      (costaBoundaryFlatLevelCovector_ne_zero hHM ε hε hεnormal _)
    have him : costaBoundaryFlatDifferential hHM ε hε hεatlas (q s) T = v :=
      costaBoundaryCanonicalTangent_flat_image hHM ε hε hεnormal _
    have hn : T ≠ 0 := by
      intro h
      rw [← him,h,map_zero,norm_zero] at hv
      norm_num at hv
    have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℝ) (q s)) = 1 := Module.finrank_self ℝ
    obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' T hn).mp hdim
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) q s 1)
    rw [← hc,map_smul,him] at hflatCurve
    have he : a = c := by
      unfold a
      rw [← hflatCurve,real_inner_smul_left,real_inner_self_eq_norm_sq,hv]
      ring
    rw [he]
    exact hc.symm
  have hdiff : DifferentiableAt ℝ (f ∘ q) s :=
    mdifferentiableAt_iff_differentiableAt.mp (hfmdiff.comp s hqmdiff)
  convert hdiff.hasDerivAt using 1 <;> try rfl
  have hchain' : deriv (f ∘ q) s = mvfderiv 𝓘(ℝ, ℝ) f (q s)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) q s 1) := hderivComp.trans hchain
  rw [hchain',hTangent,map_smul]
  exact mul_comm _ _

variable {H : HoffmanMeeks1985CostaEmbeddedness} {s : ℝ} {α : ℝ≥0}

theorem costaArticle_frontier_load (hs : 0 < s) (hn : s < costaBoundaryNormalRadius H)
    (z : ℝ → ℂ) (hz : ContDiff ℝ ∞ z)
    (hfront : ∀ t, π₀ (z t) ∈ frontier (costaPhysicalHoleDomain s))
    (ha : 0 < α) (hl : α ≤ 1) (b : ℝ) :
    let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
    letI := costaPhysicalBoundaryChartedSpace H s hs hat
    letI := costaPhysicalBoundary_isManifold H s hs hat
    ∀ g : B s → ℝ, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 g →
      MemHolder α (costaBoundaryArclengthDerivative H s hs hn g) →
      CostaArticleC1On α b (g ∘ costaPhysicalHoleFrontierCurve s z hfront) := by
  intro hat g hg hd
  letI := costaPhysicalBoundaryChartedSpace H s hs hat
  letI := costaPhysicalBoundary_isManifold H s hs hat
  let p := costaPhysicalHoleFrontierCurve s z hfront
  let T := fun q => complexCovectorUnitTangent (costaBoundaryFlatLevelCovector s q)
  have hp : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ p :=
    contMDiffAt_costaPhysicalHoleFrontierCurve H s hs hat z hz hfront
  have ht : ContDiff ℝ ∞ (T ∘ p) :=
    contMDiff_iff_contDiff.mp ((contMDiff_costaBoundaryCanonicalFlatTangent H s hs hn).comp hp)
  have hv : ContDiff ℝ ∞ (fun t => inner ℝ (deriv z t) (T (p t))) :=
    ContDiff.inner ℝ (ContDiff.deriv' (by simpa using hz : ContDiff ℝ (∞+1) z)) ht
  obtain ⟨M,hM⟩ := hv.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : ℝ) b) (isCompact_closedBall _ _)
  obtain ⟨N,hN⟩ := hz.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : ℝ) b) (isCompact_closedBall _ _)
  have hpl : LipschitzOnWith (1*N) p (closedBall 0 b) :=
    fun _ hx _ hy => (costaTorusProjection_lipschitz.comp_lipschitzOnWith hN) hx hy
  have hh := hd.holderWith.comp_holderOnWith hpl.holderOnWith
  rw [mul_one] at hh
  refine ⟨_,fun t _ => costaArticle_frontier_signed_deriv H s hs hn z hz hfront g hg t,?_⟩
  exact CostaArticleHolderOn.mul ⟨_,hh⟩ (CostaArticleHolderOn.of_lip hM hl
    (isCompact_closedBall _ _)) ha (isCompact_closedBall _ _)

theorem costaArticle_smooth_C1On {d : ℝ} {f : ℝ → ℝ} (hl : α ≤ 1)
    (hf : ∀ t ∈ closedBall (0 : ℝ) d, ContDiffAt ℝ 2 f t) :
    CostaArticleC1On α d f := by
  have hd : ContDiffOn ℝ 1 (deriv f) (closedBall 0 d) := by
    intro t ht
    have hc : ContDiffAt ℝ 1 (fderiv ℝ f) t := (hf t ht).fderiv_right (by norm_num)
    simpa only [fderiv_apply_one_eq_deriv] using
      (hc.clm_apply (contDiffAt_const (c := (1:ℝ)))).contDiffWithinAt (s := closedBall 0 d)
  obtain ⟨M,hM⟩ := hd.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _)
    (isCompact_closedBall _ _)
  exact ⟨deriv f,fun t ht => ((hf t ht).differentiableAt (by norm_num)).hasDerivAt,
    CostaArticleHolderOn.of_lip hM hl (isCompact_closedBall _ _)⟩

theorem CostaArticleConformalPatch.intrinsic_data {q : B s} (P : CostaArticleConformalPatch s q)
    (hs : 0 < s) (hat : s < costaBoundaryAtlasRadius H) (hn : s < costaBoundaryNormalRadius H)
    (ha : 0 < α) (hl : α ≤ 1) {a : ℝ} (ha' : 0 < a) (p : ℝ → B s)
    (hp : ∀ t, |t| ≤ a → (p t).val = π₀ (P.e t)) :
    letI := costaPhysicalBoundaryChartedSpace H s hs hat
    letI := costaPhysicalBoundary_isManifold H s hs hat
    ∀ g : B s → ℝ, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 g →
      MemHolder α (costaBoundaryArclengthDerivative H s hs hn g) →
      ∃ d : ℝ, 0 < d ∧ CostaArticleC1On α d (fun t : ℝ => ‖deriv (⇑P.e) t‖ *
        costaArticlePhysicalHoleShiftedRobinExponential H s hs hat (p t)) ∧
        CostaArticleC1On α d (g ∘ p) := by
  letI := costaPhysicalBoundaryChartedSpace H s hs hat
  letI := costaPhysicalBoundary_isManifold H s hs hat
  intro g hg hD
  obtain ⟨z,hz,he,hfront,_⟩ := P.axis_extension H hs hat
  let y := costaPhysicalHoleFrontierCurve s z hfront
  have hpy : p =ᶠ[𝓝 0] y := by
    filter_upwards [he,closedBall_mem_nhds (0 : ℝ) ha'] with t ht hm
    exact Subtype.ext ((hp t (by simpa [mem_closedBall] using hm)).trans (congrArg π₀ ht.symm))
  obtain ⟨d,hd,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem hpy.eventually_nhds (closedBall_mem_nhds (0 : ℝ) P.pos))
  have hy : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ y :=
    contMDiffAt_costaPhysicalHoleFrontierCurve H s hs hat z hz hfront
  have hphi : ContDiff ℝ ∞ (fun t => costaConformalLogFactor
      (costaPhysicalBoundaryToRegular H s hat (y t))) :=
    contMDiff_iff_contDiff.mp (contMDiff_costaConformalLogFactor.comp
      ((contMDiff_costaPhysicalBoundaryToRegular H s hs hat).comp hy))
  refine ⟨d,hd,costaArticle_smooth_C1On hl ?_,?_⟩
  · intro t ht
    have ht' : |t| ≤ P.r := by simpa [mem_closedBall] using (hsub ht).2
    have hder : ContDiffAt ℝ 2 (fun x : ℝ => deriv (⇑P.e) x) t :=
      ((P.analytic t (by simpa [mem_closedBall] using ht')).deriv.contDiffAt.restrict_scalars ℝ).comp
        t Complex.ofRealCLM.contDiff.contDiffAt
    have hne : deriv (⇑P.e) t ≠ 0 := by
      obtain ⟨x,_,_,hx⟩ := P.axis t ht'
      intro h
      simp [h] at hx
    apply (hder.norm ℝ hne).mul
    apply ((hphi.exp.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt (x := t)).congr_of_eventuallyEq
    filter_upwards [(hsub ht).1] with x hx
    rw [hx]
    rfl
  · obtain ⟨f,hf,h⟩ := costaArticle_frontier_load hs hn z hz hfront ha hl d g hg hD
    refine ⟨f,?_,h⟩
    intro t ht
    exact (hf t ht).congr_of_eventuallyEq ((show p =ᶠ[𝓝 t] y from (hsub ht).1).fun_comp g)

local notation "D" => costaArticle_upperHalfDisk
local notation "σ" => costaArticle_fold

theorem costaArticle_robin_regular_intrinsic (HM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ > 0, ∀ s (hs : 0 < s), s < δ →
      ∀ (ha : s < costaBoundaryAtlasRadius HM) (hn : s < costaBoundaryNormalRadius HM)
        (q : B s), ∃ P : CostaArticleConformalPatch s q,
      ∃ a : ℝ, 0 < a ∧ a < P.r ∧ ∃ p : ℝ → B s, Continuous p ∧
        (∀ t, |t| ≤ a → (p t).val = π₀ (P.e t)) ∧
        letI := costaPhysicalBoundaryChartedSpace HM s hs ha
        letI := costaPhysicalBoundary_isManifold HM s hs ha
        ∀ (α : ℝ≥0), 0 < α → α < 1 → ∀ (m : ℝ) (hm : 0 < m)
        (hf : ∀ x : B s, m ≤ Real.exp (costaConformalLogFactor
          (costaPhysicalBoundaryToRegular HM s ha x)))
        (f : CostaPhysicalHoleHolderTarget HM s α) (g : C(B s,ℝ))
        (U : costaArticlePhysicalHoleEnergyCompletion HM s hs ha hn α),
      let W := costaArticlePhysicalHoleCompletedValueL2 HM s hs ha hn α
      let Y := costaArticleCompletedTrace HM s hs ha hn α m hm hf U
      let F := costaPhysicalHoleHolderTargetToContinuous HM s hs α f
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 g →
      MemHolder α (costaBoundaryArclengthDerivative HM s hs hn g) →
      (∀ v, inner ℝ U v - (costaCompactifiedPotentialSup + 1) * inner ℝ (W U) (W v) =
        (costaArticlePhysicalHoleMixedForcing HM s hs ha hn m hm hf α (-F) g).fromCompletion v) →
      let u := costaArticle_patch_reading s (W U) P.e
      ∃ r : ℝ, 0 < r ∧ r < a ∧ ∃ v : ℂ → ℝ,
        (∀ᵐ z : ℂ ∂volume, z ∈ ball 0 r → u (σ z) = v z) ∧
        (∀ᵐ t : ℝ ∂volume, t ∈ ball 0 r → Y (p t) = v t) ∧
        ContDiffOn ℝ 2 v (D r) ∧
        ∃ (P₁ : ℂ → ℂ →L[ℝ] ℝ) (P₂ : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ),
          (∀ z ∈ D r, HasFDerivWithinAt v (P₁ z) (D r) z) ∧
          (∀ z ∈ D r, HasFDerivWithinAt P₁ (P₂ z) (D r) z) ∧
          ∃ M, HolderOnWith M α P₂ (D r) := by
  obtain ⟨δ,hδ,h⟩ := costaArticle_robin_regular_of_chart_data HM
  refine ⟨δ,hδ,?_⟩
  intro s hs hd ha hn q
  obtain ⟨P,a,hpos,hlt,p,hp,hval,he⟩ := h s hs hd ha hn q
  refine ⟨P,a,hpos,hlt,p,hp,hval,?_⟩
  letI := costaPhysicalBoundaryChartedSpace HM s hs ha
  letI := costaPhysicalBoundary_isManifold HM s hs ha
  intro α hα hl m hm hf f g U W Y F hg hD hu
  have hF : MemHolder α F :=
    scaledLocalHolderSpace_memHolder α _ (costaPhysicalHoleWeight_pos HM s hs) f
  exact he α hα hl m hm hf F g U hu hF
    (P.intrinsic_data hs ha hn hα hl.le hpos p hval g hg hD)

end SteklovLean.Costa
