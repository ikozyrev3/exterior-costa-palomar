module

public import SteklovLean.Costa.FlowLocalPatch
public import SteklovLean.Costa.FlowSaddleGram

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric Set
open scoped Topology ContDiff NNReal RealInnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2000000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma reduced_normal (n v w p q : V) (r : ℝ)
    (hv : ⟪v,n⟫ = 0) (hw : ⟪w,n⟫ = 0) :
    r ^ 2 • flowGramNormal (v+p) (w+q) n =
      costaReducedNormal n (r • (v+p)) (r • (w+q)) p q
        (r * ⟪v+p,v+p⟫) (r * ⟪v+p,w+q⟫) (r * ⟪w+q,w+q⟫) := by
  simp only [flowGramNormal,costaReducedNormal,inner_add_left,hv,hw,zero_add,
    smul_sub,smul_smul]
  module
private lemma metric_increment (v w p q : V) (r : ℝ) :
    r * ⟪v+p,w+q⟫ = r * ⟪v,w⟫ + costaMetricIncrement r (r • v) (r • w) p q := by
  simp only [costaMetricIncrement,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right]
  ring

theorem costaEndGram_identity {z : ℂ} (hz : z ∈ costaRegularParameters)
    (p q : CostaAmbient) :
    let A := fderiv ℝ costaEuclideanCover z
    let r := costaInverseCoverMetric z
    r^2 • flowGramNormal (A 1+p) (A I+q) (costaGaussNormal z) =
      costaEndGramVector r (costaGaussNormal z) (r • A 1) (r • A I) p q := by
  intro A r
  have hn (v : ℂ) : ⟪A v,costaGaussNormal z⟫ = 0 := by
    rw [real_inner_comm]
    unfold A
    rw [fderiv_costaEuclideanCover hz]
    exact costaGaussNormal_orthogonal hz v
  have he : r * ⟪A 1,A 1⟫ = 1 ∧ r * ⟪A 1,A I⟫ = 0 ∧ r * ⟪A I,A I⟫ = 1 := by
    unfold r A costaInverseCoverMetric
    simp only [costaEuclideanCover_conformal_metric hz]
    simpa using inv_mul_cancel₀ (costaRealDifferential_length_pos hz).ne'
  rw [reduced_normal _ _ _ _ _ _ (hn 1) (hn I),metric_increment,metric_increment,metric_increment,
    he.1,he.2.1,he.2.2,zero_add,smul_add,smul_add]
  rfl

lemma gramSmooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {r : E → ℝ} {n v w p q : E → CostaAmbient}
    (hr : ContDiffAt ℝ 1 r x) (hn : ContDiffAt ℝ 1 n x) (hv : ContDiffAt ℝ 1 v x)
    (hw : ContDiffAt ℝ 1 w x) (hp : ContDiffAt ℝ 1 p x) (hq : ContDiffAt ℝ 1 q x) :
    ContDiffAt ℝ 1 (fun y => costaEndGramVector (r y) (n y) (v y) (w y) (p y) (q y)) x := by
  unfold costaEndGramVector costaReducedNormal costaMetricIncrement
  simp only [sq]
  repeat' first | assumption | exact contDiffAt_const | apply ContDiffAt.inner ℝ | apply ContDiffAt.sub | apply ContDiffAt.add | apply ContDiffAt.fun_smul | apply ContDiffAt.mul

variable (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
include ha in
theorem costaArticleGram_end {a : ℂ} (ho : a ∈ ({0,1/2,I/2} : Set ℂ)) :
    ∀ᶠ x : ℂ × CostaTimeJet in 𝓝 (a,0), x.1 ∈ costaRegularParameters →
      costaArticleGram D x.1 x.2 ≠ 0 := by
  obtain ⟨n,hn,_,_,en⟩ := costaEndNormal_germ ho
  obtain ⟨V,hv,v₀,ev⟩ := costaEndTangent_extension ho 1
  obtain ⟨W,hw,w₀,ew⟩ := costaEndTangent_extension ho I
  obtain ⟨m,_,_,hr,er⟩ := costaEndMetric_extension ho
  obtain ⟨hd,ed⟩ := costaEndDisplacement_smooth_extension D ha ho
  let r := fun w => normSq w ^ 2 * m w
  let p : ℂ × CostaTimeJet := (a,0)
  let w := fun x : ℂ × CostaTimeJet => x.1-a
  let b := fun x : ℂ × CostaTimeJet => (x.1,x.2.1)
  let P := fun v : ℂ => fun x : ℂ × CostaTimeJet =>
    fderiv ℝ (costaEndDisplacement a) (b x) (v,x.2.2.1 v)
  have hP (v : ℂ) : ContDiffAt ℝ 1 (P v) p :=
    (((hd 0).fderiv_right (m := 1) (by simp)).comp (f := b) p (by unfold b; fun_prop)).clm_apply
      (by fun_prop)
  have hw' : ContDiffAt ℝ 1 w p := by unfold w; fun_prop
  have comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E}
      (hf : ContDiffAt ℝ ∞ f 0) : ContDiffAt ℝ 1 (fun x => f (w x)) p := by
    have h : ContDiffAt ℝ 1 f (w p) := by simp only [w,p,sub_self]; exact hf.of_le (by simp)
    exact h.comp p hw'
  let G := fun x => costaEndGramVector (r (w x)) (n (w x)) (V (w x)) (W (w x)) (P 1 x) (P I x)
  have hg : ContinuousAt G p := (gramSmooth (comp hr) (comp hn) (comp hv) (comp hw)
    (hP 1) (hP I)).continuousAt
  have hn₀ : ‖n 0‖ = 1 := by
    exact tendsto_nhds_unique hn.continuousAt.norm.continuousWithinAt
      (tendsto_const_nhds.congr' (en.mono fun z hz => by dsimp only; rw [hz,costaGaussNormal_norm]))
  have hg₀ : G p ≠ 0 := by
    have he : G p = n 0 := by
      simp [G,p,w,r,v₀,w₀,costaEndGramVector,costaMetricIncrement,costaReducedNormal]
    rw [he]; exact norm_ne_zero_iff.mp (by rw [hn₀]; norm_num)
  have hu : ∀ᶠ t in 𝓝 (0:ℂ), t ≠ 0 → (n t = costaGaussNormal (a+t) ∧
      V t = costaInverseCoverMetric (a+t) • fderiv ℝ costaEuclideanCover (a+t) 1 ∧
      W t = costaInverseCoverMetric (a+t) • fderiv ℝ costaEuclideanCover (a+t) I ∧
      r t = costaInverseCoverMetric (a+t) ∧ ∀ s : ℝ, |s| < 1/6 →
        costaArticleSectionKernel D (a+t,s) - costaEuclideanCover (a+t) =
          costaEndDisplacement a (a+t,s)) := by
    apply (eventually_nhdsWithin_iff (s := {0}ᶜ)).mp
    filter_upwards [en,ev,ew,er,ed] with t ht ht' ht'' ht₃ ht₄
    exact ⟨ht,ht',ht'',by rw [ht₃]; simp only [r,normSq_eq_norm_sq,← pow_mul],ht₄⟩
  have ht : Tendsto w (𝓝 p) (𝓝 0) := by simpa [p,w] using hw'.continuousAt.tendsto
  have htime : ContinuousAt (fun x : ℂ × CostaTimeJet => |x.2.1|) p := by fun_prop
  have hdiff : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ (costaEndDisplacement a) (b x) := by
    have hc : ContinuousAt b p := by unfold b; fun_prop
    exact hc.eventually (((hd 0).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually
      (by norm_num) |>.mono fun _ h => h.differentiableAt one_ne_zero)
  filter_upwards [hg.eventually_ne hg₀,ht.eventually hu.eventually_nhds,
    htime.eventually_lt_const (show |p.2.1| < 1/6 by simp [p]),
    hdiff] with x hG hx hxt hdx
  intro hz
  have hwa : w x ≠ 0 := sub_ne_zero.mpr fun he => costaEnd_not_regular ho (he ▸ hz)
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := (mem_of_mem_nhds hx) hwa
  have he : costaArticleSectionKernel D =ᶠ[𝓝 (b x)]
      fun y => costaEuclideanCover y.1 + costaEndDisplacement a y := by
    have hc : ContinuousAt (fun y : ℂ × ℝ => y.1-a) (b x) := by fun_prop
    have hh : ContinuousAt (fun y : ℂ × ℝ => |y.2|) (b x) := by fun_prop
    filter_upwards [hc.eventually hx,hc.eventually_ne hwa,hh.eventually_lt_const hxt] with y hy hy' hy''
    have e := (hy hy').2.2.2.2 y.2 hy''
    rw [add_sub_cancel] at e
    exact (sub_eq_iff_eq_add.mp e).trans (add_comm _ _)
  have hc := ((contDiffAt_costaEuclideanCover hz).differentiableAt (by simp)).hasFDerivAt.comp
    (b x) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℝ))
  have hf := he.fderiv_eq (𝕜 := ℝ)
  have hf := hf.trans (hc.add hdx.hasFDerivAt).fderiv
  have ee (v : ℂ) : fderiv ℝ (costaArticleSectionKernel D) (x.1,x.2.1) (v,x.2.2.1 v) =
      fderiv ℝ costaEuclideanCover x.1 v + P v x := by rw [show (x.1,x.2.1) = b x from rfl,hf]; rfl
  have eq : a + w x = x.1 := add_sub_cancel _ _
  unfold G at hG
  rw [h₁,h₂,h₃,h₄,eq,← costaEndGram_identity hz] at hG
  unfold costaArticleGram costaKernelGram
  dsimp only
  rw [ee,ee]
  exact fun h => hG (by rw [h,smul_zero])
private lemma gramCont {E : Type} [TopologicalSpace E] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {v w n : E → V} {x : E}
    (hv : ContinuousAt v x) (hw : ContinuousAt w x) (hn : ContinuousAt n x) :
    ContinuousAt (fun y => flowGramNormal (v y) (w y) (n y)) x := by
  unfold flowGramNormal
  fun_prop

lemma kernel_ne (K : ℂ × ℝ → CostaAmbient) (n : ℂ → CostaAmbient) (a : ℂ)
    (hk : ContDiffAt ℝ ∞ K (a,0)) (hn : ContinuousAt n a)
    (h : costaKernelGram K (n a) a 0 ≠ 0) :
    ∀ᶠ x : ℂ × CostaTimeJet in 𝓝 (a,0), costaKernelGram K (n x.1) x.1 x.2 ≠ 0 := by
  let p : ℂ × CostaTimeJet := (a,0)
  let A := fun x : ℂ × CostaTimeJet => fderiv ℝ K (x.1,x.2.1)
  have hA : ContinuousAt A p := (hk.fderiv_right (m := 1) (by simp)).continuousAt.comp
    (f := fun x : ℂ × CostaTimeJet => (x.1,x.2.1)) (by fun_prop)
  have hv (v : ℂ) : ContinuousAt (fun x => A x (v,x.2.2.1 v)) p :=
    hA.clm_apply (by fun_prop)
  have hn' : ContinuousAt (fun x : ℂ × CostaTimeJet => n x.1) p := hn.comp continuousAt_fst
  exact (gramCont (hv 1) (hv I) hn').eventually_ne h

include ha in
theorem costaArticleGram_regular {a : ℂ} (hz : a ∈ costaRegularParameters)
    (hx : costaEuclideanCover a ≠ 0) :
    ∀ᶠ x : ℂ × CostaTimeJet in 𝓝 (a,0), costaArticleGram D x.1 x.2 ≠ 0 := by
  let K := costaArticleSectionKernel D
  have hk : ContDiffAt ℝ ∞ K (a,0) := (costaArticleSectionKernel_data D ha hz hx).1
  have he : (fun x => K (x,0)) =ᶠ[𝓝 a] costaEuclideanCover := by
    filter_upwards [isOpen_costaRegularParameters.mem_nhds hz,
      (contDiffAt_costaEuclideanCover hz).continuousAt.eventually_ne hx] with x hr hn
    exact (costaArticleSectionKernel_data D ha hr hn).2.1
  have h : costaKernelGram K (costaGaussNormal a) a 0 ≠ 0 := costaKernelGram_base K a a hz (hk.differentiableAt (by simp)) he.fderiv_eq
  exact kernel_ne K costaGaussNormal a hk (contDiffAt_costaGaussNormal hz).continuousAt h

variable (H : HoffmanMeeks1985CostaEmbeddedness)
include ha H in
theorem costaArticleGram_off_saddle (q : CostaParameterTorus) (hq : q ≠ costaTorusProjection omega) :
    ∃ a : ℂ, costaTorusProjection a = q ∧
      ∀ᶠ x : ℂ × CostaTimeJet in 𝓝 (a,0), x.1 ∈ costaRegularParameters →
        costaArticleGram D x.1 x.2 ≠ 0 := by
  by_cases hr : q ∈ costaRegularTorusDomain
  · let a := Quotient.out q
    have hz : a ∈ costaRegularParameters := costa_chart_center_regular ⟨q,hr⟩
    have he : costaTorusProjection a = q := Quotient.out_eq _
    have hx : costaEuclideanCover a ≠ 0 := by
      intro h
      have h₁ := (costaEuclideanTorusMap_lift hz).trans
        (h.trans costaSaddleParameter_position.symm)
      exact hq (he.symm.trans (congrArg Subtype.val (H h₁)))
    exact ⟨a,he,(costaArticleGram_regular D ha hz hx).mono fun _ h _ => h⟩
  have h : q = 0 ∨ q = costaTorusProjection (1/2) ∨ q = costaTorusProjection (I/2) := by
    by_contra hn
    push Not at hn
    exact hr hn
  rcases h with rfl|rfl|rfl
  · exact ⟨0,rfl,costaArticleGram_end D ha (by simp)⟩
  · exact ⟨1/2,rfl,costaArticleGram_end D ha (by simp)⟩
  · exact ⟨I/2,rfl,costaArticleGram_end D ha (by simp)⟩

include ha H in
theorem costaArticleGram_outer {c : ℝ} (hc : 0 < c) :
    ∃ r > 0, ∀ z ∈ costaRegularParameters, c ≤ costaArticleSaddleWeight H (costaTorusProjection z) →
      ∀ j : CostaTimeJet, ‖j‖ < r → costaArticleGram D z j ≠ 0 := by
  let S := {q | c ≤ costaArticleSaddleWeight H q}
  have hs : IsCompact S :=
    (isClosed_le continuous_const (costaArticleSaddleWeight_continuous H)).isCompact
  let U := {x : CostaParameterTorus × CostaTimeJet | ∀ z ∈ costaRegularParameters,
    costaTorusProjection z = x.1 → costaArticleGram D z x.2 ≠ 0}
  have sub : S ×ˢ ({0} : Set CostaTimeJet) ⊆ interior U := by
    rintro ⟨q,j⟩ ⟨hq,hj⟩
    change j = 0 at hj
    subst j
    have hn : q ≠ costaTorusProjection omega := by
      rintro rfl
      exact hc.not_ge (hq.trans_eq ((costaArticleSaddleWeight_zero_iff H _).mpr rfl))
    obtain ⟨a,he,h⟩ := costaArticleGram_off_saddle D ha H q hn
    obtain ⟨r,hr,hu⟩ := (Metric.eventually_nhds_iff (x := ((a,0) : ℂ × CostaTimeJet))).mp h
    apply mem_interior_iff_mem_nhds.mpr
    refine (Metric.mem_nhds_iff (x := ((q,0) : CostaParameterTorus × CostaTimeJet))).mpr ⟨r,hr,?_⟩
    rintro ⟨p,k⟩ hp z hz hzp
    rw [mem_ball,Prod.dist_eq,max_lt_iff] at hp
    obtain ⟨w,hw,hd⟩ := costaTorusProjection_exists_lift_in_ball p a
      (show dist p (costaTorusProjection a) < r by rw [he]; exact hp.1)
    have hw' : w ∈ costaRegularParameters := (mem_costaRegularTorusDomain w).mp
      (by change costaTorusProjection z = p at hzp; change costaTorusProjection w ∈ costaRegularTorusDomain; rw [hw,← hzp]; exact (mem_costaRegularTorusDomain z).mpr hz)
    rw [costaArticleGram_period D (hzp.trans hw.symm)]
    exact @hu (w,k) (show dist (w,k) (a,0) < r by rw [Prod.dist_eq]; exact max_lt hd hp.2) hw'
  obtain ⟨r,hr,h⟩ := IsCompact.exists_cthickening_subset_open
    (hs.prod isCompact_singleton) (isOpen_interior (s := U)) sub
  refine ⟨r,hr,?_⟩
  intro z hz hw j hj
  have hd : dist (costaTorusProjection z,j) (costaTorusProjection z,(0 : CostaTimeJet)) ≤ r := by
    rw [Prod.dist_eq]
    exact max_le (by simp [hr.le]) ((dist_zero_right j).le.trans hj.le)
  have hm : (costaTorusProjection z,j) ∈ U := interior_subset (h
    (mem_cthickening_of_dist_le _ (costaTorusProjection z,0) r (S ×ˢ ({0} : Set CostaTimeJet)) ⟨hw,rfl⟩ hd))
  exact hm z hz rfl

variable (α : ℝ≥0)
include ha in
theorem costaMeridian_gram_uniform :
    ∃ s > 0, ∀ (ε : ℝ) (hε : 0 < ε) (u : CostaPhysicalHoleWeightedSource H ε hε α),
      ‖u‖ < s → ∀ z : costaPhysicalHoleInteriorLift ε, z.val ∈ costaRegularParameters →
      let A := fderiv ℝ (costaMeridianLift D H ε hε α u) z.val
      flowGramNormal (A 1) (A I) (costaGaussNormal z.val) ≠ 0 := by
  obtain ⟨c,hc,h⟩ := costaArticleGram_near_saddle D ha H α
  obtain ⟨r,hr,g⟩ := costaArticleGram_outer D ha H hc
  refine ⟨min c (r*c),by positivity,?_⟩
  intro ε hε u hu z hz
  dsimp only
  rw [costaArticleGram_lift D ha H α ε hε u z hz]
  let p := costaPhysicalHoleInteriorReading ε z
  rcases lt_or_ge (costaPhysicalHoleWeight H ε p) c with hw|hw
  · exact h ε hε u (lt_min_iff.mp hu).1.le p hw z.val rfl
  apply g z.val hz hw
  rw [costaCarrierTimeJet_lift]
  exact (costaTimeReading_bound H ε hε α u z c hc hw).trans_lt
    ((div_lt_iff₀ hc).mpr (lt_min_iff.mp hu).2)

include ha in
theorem costaMeridian_projected_zero :
    ∃ s > 0, ∀ (ε : ℝ) (hε : 0 < ε) (u : CostaPhysicalHoleWeightedSource H ε hε α),
      ‖u‖ < s →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε α u x.val +
          costaRegularCarrierResidual D H ε hε α u x = 0) →
      ∀ z : costaPhysicalHoleInteriorLift ε, z.val ∈ costaRegularParameters →
      let f := costaMeridianLift D H ε hε α u
      let A := fderiv ℝ f z.val
      ContDiffAt ℝ 2 f z.val ∧ Function.Injective A ∧
        ((LinearMap.range A.toLinearMap)ᗮ).orthogonalProjectionOnto
          (parametricCurvatureJet 1 I (A,fderiv ℝ (fderiv ℝ f) z.val)) = 0 := by
  obtain ⟨s,hs,h⟩ := costaMeridian_gram_uniform D ha H α
  exact ⟨s,hs,fun ε hε u hu eq z hz =>
    costaMeridian_projected_trace_zero D ha H ε hε α u eq z hz (h ε hε u hu z hz)⟩

open Manifold
open scoped Manifold
set_option linter.style.haveILetI false


end SteklovLean.Costa
