module

public import SteklovLean.Costa.FlowMeridianTrace
public import SteklovLean.Costa.FlowSaddleAnnulus
public import SteklovLean.Costa.FlowSaddleCarrier
public import SteklovLean.Costa.FlowSaddleExtension

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric Set
open scoped Topology ContDiff NNReal RealInnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2000000

theorem costaGram_base {z : ℂ} (hz : z ∈ costaRegularParameters) :
    let A := fderiv ℝ costaEuclideanCover z
    flowGramNormal (A 1) (A I) (costaGaussNormal z) ≠ 0 := by
  intro A
  have hn (v : ℂ) : ⟪A v,costaGaussNormal z⟫ = 0 := by
    rw [real_inner_comm]
    unfold A
    rw [fderiv_costaEuclideanCover hz]
    exact costaGaussNormal_orthogonal hz v
  have he : costaGaussNormal z ≠ 0 := norm_ne_zero_iff.mp (by rw [costaGaussNormal_norm]; norm_num)
  unfold flowGramNormal
  rw [hn,hn]
  unfold A
  simp [costaEuclideanCover_conformal_metric hz,he]
  rw [fderiv_costaEuclideanCover hz]
  simp [(costaEuclideanDifferential_injective hz).ne_iff' (map_zero _)]

def costaKernelGram (K : ℂ × ℝ → CostaAmbient) (n : CostaAmbient) (z : ℂ)
    (j : CostaTimeJet) : CostaAmbient :=
  let A := fderiv ℝ K (z,j.1)
  flowGramNormal (A (1,j.2.1 1)) (A (I,j.2.1 I)) n

theorem costaKernelGram_base (K : ℂ × ℝ → CostaAmbient) (z a : ℂ)
    (ha : a ∈ costaRegularParameters) (hk : DifferentiableAt ℝ K (z,0))
    (he : fderiv ℝ (fun w => K (w,0)) z = fderiv ℝ costaEuclideanCover a) :
    costaKernelGram K (costaGaussNormal a) z 0 ≠ 0 := by
  have hd := (hk.hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z))).fderiv
  change fderiv ℝ (fun w => K (w,0)) z = _ at hd
  have h := costaGram_base ha
  dsimp only at h
  rw [← he,hd] at h
  exact h

def costaSaddleGram (p : (ℝ × ℂ) × CostaTimeJet) : CostaAmbient :=
  costaKernelGram (fun q => costaSaddleExtendedSection (p.1.1,q))
    (costaGaussNormal (omega + p.1.1 • p.1.2)) p.1.2 p.2

theorem costaSaddleGram_base {y : ℂ} (hy : y ≠ 0) :
    costaSaddleGram ((0,y),0) ≠ 0 := by
  let K := fun q => costaSaddleExtendedSection (0,q)
  have hk : ContDiffAt ℝ ∞ K (y,0) :=
    (costaSaddleExtendedSection_smooth hy 0).comp (y,0) (contDiffAt_const.prodMk contDiffAt_id)
  have he : (fun w => K (w,0)) =ᶠ[𝓝 y] costaEuclideanDifferential omega := by
    filter_upwards [eventually_ne_nhds hy] with w hw
    have hx : costaEuclideanDifferential omega w ≠ 0 :=
      fun h => hw (costaEuclideanDifferential_injective omega_mem_costaRegularParameters
        (h.trans (map_zero _).symm))
    simp [K,costaSaddleExtendedSection,costaMeridianKernel,costaSaddleBlowup_zero,
      costaSphericalMeridianPath_zero _ hx]
  unfold costaSaddleGram
  dsimp only
  rw [zero_smul,add_zero]
  apply costaKernelGram_base K y omega omega_mem_costaRegularParameters
    (hk.differentiableAt (by simp))
  rw [he.fderiv_eq,fderiv_costaEuclideanCover omega_mem_costaRegularParameters]
  exact (costaEuclideanDifferential omega).hasFDerivAt.fderiv

private lemma gramCont {E : Type} [TopologicalSpace E] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {v w n : E → V} {x : E}
    (hv : ContinuousAt v x) (hw : ContinuousAt w x) (hn : ContinuousAt n x) :
    ContinuousAt (fun y => flowGramNormal (v y) (w y) (n y)) x := by
  unfold flowGramNormal
  fun_prop

theorem costaSaddleGram_continuous {y : ℂ} (hy : y ≠ 0) :
    ContinuousAt costaSaddleGram ((0,y),0) := by
  let p : (ℝ × ℂ) × CostaTimeJet := ((0,y),0)
  let A := fun x : (ℝ × ℂ) × CostaTimeJet =>
    fderiv ℝ (fun q => costaSaddleExtendedSection (x.1.1,q)) (x.1.2,x.2.1)
  have hA : ContDiffAt ℝ 1 A p := by
    apply ContDiffAt.fderiv (f := fun x : (ℝ × ℂ) × CostaTimeJet => fun q =>
      costaSaddleExtendedSection (x.1.1,q)) (g := fun x => (x.1.2,x.2.1))
      (n := ∞) _ (by fun_prop) (by simp)
    exact (costaSaddleExtendedSection_smooth hy 0).comp
      (f := fun q : ((ℝ × ℂ) × CostaTimeJet) × ℂ × ℝ => (q.1.1.1,q.2)) _ (by fun_prop)
  let z := fun x : (ℝ × ℂ) × CostaTimeJet => omega + x.1.1 • x.1.2
  have hz : z p ∈ costaRegularParameters := by simp [p,z,omega_mem_costaRegularParameters]
  have hn := (contDiffAt_costaGaussNormal hz).continuousAt.comp (f := z) (by unfold z; fun_prop)
  have hv (v : ℂ) : ContinuousAt (fun x => A x (v,x.2.2.1 v)) p :=
    hA.continuousAt.clm_apply (by fun_prop)
  change ContinuousAt (fun x => flowGramNormal (A x (1,x.2.2.1 1)) (A x (I,x.2.2.1 I))
    (costaGaussNormal (z x))) p
  have h₁ := hv 1
  have h₂ := hv I
  exact gramCont h₁ h₂ hn

theorem costaSaddleGram_uniform :
    ∃ s > 0, ∀ r : ℝ, 0 < r → r ≤ s → ∀ y ∈ costaSaddleAnnulus,
      ∀ j : CostaTimeJet, ‖j‖ ≤ s →
      costaKernelGram (costaSaddleSection r) (costaGaussNormal (omega + r • y)) y j ≠ 0 := by
  let S := (({0} : Set ℝ) ×ˢ costaSaddleAnnulus) ×ˢ ({0} : Set CostaTimeJet)
  have hs : IsCompact S :=
    (isCompact_singleton.prod costaSaddleAnnulus_compact).prod isCompact_singleton
  let U := {p : (ℝ × ℂ) × CostaTimeJet | p.1.1 ≠ 0 →
    costaKernelGram (costaSaddleSection p.1.1) (costaGaussNormal (omega + p.1.1 • p.1.2))
      p.1.2 p.2 ≠ 0}
  have hsu : S ⊆ interior U := by
    rintro ⟨⟨r,y⟩,j⟩ ⟨⟨hr,hy⟩,hj⟩
    change r = 0 at hr
    change j = 0 at hj
    subst r j
    have hn : y ≠ 0 := fun h => costaSaddleAnnulus_avoids (h ▸ hy)
    apply mem_interior_iff_mem_nhds.mpr
    have ht : ContinuousAt (Prod.fst : (ℝ × ℂ) × CostaTimeJet → ℝ × ℂ) ((0,y),0) :=
      continuousAt_fst
    filter_upwards [(costaSaddleGram_continuous hn).eventually_ne (costaSaddleGram_base hn),
      ht.eventually (costaSaddleExtendedSection_germ y)] with p hp he
    intro hr
    have hd := (he hr p.2.1).fderiv_eq (𝕜 := ℝ)
    unfold costaSaddleGram costaKernelGram at hp
    dsimp only at hp hd
    rw [hd] at hp
    exact hp
  obtain ⟨s,hpos,h⟩ := IsCompact.exists_cthickening_subset_open (s := S) hs (isOpen_interior (s := U)) hsu
  refine ⟨s,hpos,?_⟩
  intro r hr hrs y hy j hj
  have hd : dist ((r,y),j) ((0,y),(0 : CostaTimeJet)) ≤ s := by
    rw [Prod.dist_eq]
    exact max_le (by simp [Prod.dist_eq,abs_of_pos hr,hrs,hpos.le])
      (by change dist j 0 ≤ s; rwa [dist_zero_right j])
  exact (show ((r,y),j) ∈ U from interior_subset (h (mem_cthickening_of_dist_le _
    ((0,y),0) s S ⟨⟨rfl,hy⟩,rfl⟩ hd))) hr.ne'

variable (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
include ha in
theorem costaKernelGram_dilate {r : ℝ} (hr : 0 < r) (y : ℂ)
    (hz : omega + r • y ∈ costaRegularParameters)
    (hx : costaEuclideanCover (omega + r • y) ≠ 0)
    (hi : ‖costaEuclideanCover (omega + r • y)‖ < 2 * D.radius)
    (j : CostaTimeJet) :
    let z := omega + r • y
    costaKernelGram (costaSaddleSection r) (costaGaussNormal z) y (costaSaddleJet r j) =
      costaKernelGram (costaArticleSectionKernel D) (costaGaussNormal z) z j := by
  intro z
  have he := costaSaddleSection_germ D ha hr (y,j.1/r) hz hx hi
  have hk : ContDiffAt ℝ 2 (costaArticleSectionKernel D) ((omega,0) + r • (y,j.1/r)) := by
    change ContDiffAt ℝ 2 _ (z,0+r*(j.1/r))
    exact (costaArticleSectionKernel_smooth D ha hz hx _).of_le (by simp)
  obtain ⟨h₁,_⟩ := costaDilation_derivatives _ _ _ hr hk
  have hp : ((omega,0) + r • (y,j.1/r) : ℂ × ℝ) = (z,j.1) := by
    refine Prod.ext rfl ?_
    change 0 + r * (j.1/r) = j.1
    rw [zero_add,mul_div_cancel₀ _ hr.ne']
  unfold costaKernelGram costaSaddleJet
  dsimp only
  rw [he.fderiv_eq,h₁,hp]

def costaArticleGram (z : ℂ) := costaKernelGram (costaArticleSectionKernel D) (costaGaussNormal z) z

theorem costaArticleGram_period {z w : ℂ} (h : costaTorusProjection w = costaTorusProjection z) :
    costaArticleGram D w = costaArticleGram D z := by
  let l : squareLattice := ⟨w-z,QuotientAddGroup.eq_iff_sub_mem.mp h⟩
  have hw : w = z + (l : ℂ) := (add_sub_cancel z w).symm
  rw [hw]
  let K := costaArticleSectionKernel D
  let a : ℂ × ℝ := (l,0)
  have he : (fun p => K (p+a)) = K := by
    funext p
    simp only [K,a,costaArticleSectionKernel,Prod.snd_add,Prod.fst_add,add_zero,
      costaChallenge_projection,costaTorusProjection_add_period]
  have hd : (fun p => fderiv ℝ K (p+a)) = fderiv ℝ K := by
    funext p
    rw [← fderiv_comp_add_right,he]
  funext j
  have hp : (z+(l:ℂ),j.1) = (z,j.1)+a := by simp [a]
  unfold costaArticleGram costaKernelGram
  rw [costaGaussNormal_add_period,hp,congrFun hd (z,j.1)]

variable (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
include ha in
theorem costaArticleGram_near_saddle :
    ∃ δ > 0, ∀ (ε : ℝ) (hε : 0 < ε) (u : CostaPhysicalHoleWeightedSource H ε hε α),
      ‖u‖ ≤ δ → ∀ p : CostaPhysicalHoleCarrier ε, costaPhysicalHoleWeight H ε p < δ →
      ∀ z : ℂ, costaTorusProjection z = p.val →
      costaArticleGram D z (costaCarrierTimeJet H ε hε α u p) ≠ 0 := by
  obtain ⟨c,hc,h⟩ := costaSaddleAnnulus_lift H D
  obtain ⟨s,hs,hg⟩ := costaSaddleGram_uniform
  let L : ℝ := 2 + (nnHolderNorm 1 (costaArticleSaddleWeightCMap H) : ℝ)
  have hl : 0 < L := by unfold L; positivity
  refine ⟨min c (min s (s/L)),by positivity,?_⟩
  intro ε hε u hu p hp z hz
  let r := costaPhysicalHoleWeight H ε p
  have hr : 0 < r := costaPhysicalHoleWeight_pos H ε hε p
  have hm : p ∈ ball p (r / (8 * Real.pi)) := mem_ball_self (by positivity)
  obtain ⟨y,hy,he,_,hreg,hx,hi,_⟩ := h ε hε p (lt_min_iff.mp hp).1 p hm
  have hj := (costaCarrierTimeJet_scaled_bound H ε hε α u p p hm).trans
    (show L * ‖u‖ ≤ s by rw [mul_comm]; exact (le_div_iff₀ hl).mp (le_min_iff.mp (le_min_iff.mp hu).2).2)
  have hn := hg r hr (lt_min_iff.mp (lt_min_iff.mp hp).2).1.le y hy _ hj
  rw [costaKernelGram_dilate D ha hr y hreg hx hi] at hn
  rw [costaArticleGram_period D (hz.trans he.symm)]
  exact hn

include ha in
theorem costaArticleGram_lift (ε : ℝ) (hε : 0 < ε)
    (u : CostaPhysicalHoleWeightedSource H ε hε α)
    (z : costaPhysicalHoleInteriorLift ε) (hz : z.val ∈ costaRegularParameters) :
    let A := fderiv ℝ (costaMeridianLift D H ε hε α u) z.val
    flowGramNormal (A 1) (A I) (costaGaussNormal z.val) =
      costaArticleGram D z.val (costaCarrierTimeJet H ε hε α u (costaPhysicalHoleInteriorReading ε z)) := by
  intro A
  have hx := costaMeridian_lift_nonzero D ha H ε hε z hz
  let F := costaTimeReading H ε hε α u
  have hd : ContDiffAt ℝ 2 F z.val := (costaPhysicalHoleWeightedSource_contDiffOn H ε hε α u).contDiffAt
    ((costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds z.property)
  have hk := costaArticleSectionKernel_smooth D ha hz hx (F z.val)
  have hs := (hasFDerivAt_id (𝕜 := ℝ) z.val).prodMk (hd.differentiableAt (by norm_num)).hasFDerivAt
  have he : A = _ := ((hk.differentiableAt (by simp)).hasFDerivAt.comp z.val hs).fderiv
  rw [he,costaCarrierTimeJet_lift]
  rfl


end SteklovLean.Costa
