module

public import SteklovLean.Costa.IndexAreaIntegral
public import SteklovLean.Costa.IndexArticleHessian

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter Set MeasureTheory
open scoped Topology

/-- Regularity needed to add second variations without relying on the
default value of deriv at a nondifferentiable point. -/
def costaIndexTwiceAtZero (f : ℝ → ℝ) : Prop :=
  (∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f t) ∧ DifferentiableAt ℝ (deriv f) 0

theorem costaIndexTwiceAtZero.congr {f g : ℝ → ℝ} (h : costaIndexTwiceAtZero f)
    (he : f =ᶠ[𝓝 (0 : ℝ)] g) : costaIndexTwiceAtZero g := by
  refine ⟨?_,he.deriv.differentiableAt_iff.mp h.2⟩
  filter_upwards [h.1,eventually_eventually_nhds.mpr he] with t ht he'
  exact Filter.EventuallyEq.differentiableAt_iff he' |>.mp ht

/-- Compactness provides one time interval for both differentiations.
The time clamp extends the three integrands continuously outside that interval. -/
theorem costaIndex_compact_second_integral
    {A B : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    [CompactSpace A] [SecondCountableTopology A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (μ : Measure A) [IsFiniteMeasure μ] (b : A → B) (hb : Continuous b)
    (f : ℝ × B → ℝ) (hf : ∀ x, ContDiffAt ℝ 2 f (0,b x)) :
    costaIndexTwiceAtZero (fun t => ∫ x, f (t,b x) ∂μ) ∧
    deriv (deriv (fun t => ∫ x, f (t,b x) ∂μ)) 0 =
      ∫ x, deriv (deriv (fun t => f (t,b x))) 0 ∂μ := by
  let g := fun y => fderiv ℝ f y (1,0)
  let h := fun y => fderiv ℝ g y (1,0)
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, ContDiffAt ℝ 2 f (t,b x) := by
    have hh := (isCompact_univ : IsCompact (univ : Set A)).eventually_forall_of_forall_eventually
      (x₀ := (0 : ℝ)) (P := fun t x => ContDiffAt ℝ 2 f (t,b x)) (by
        intro x _
        exact (continuous_fst.prodMk (hb.comp continuous_snd)).continuousAt.eventually
          ((hf x).eventually (by norm_num)))
    simpa using hh
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp he
  let s := r/2
  have hs : 0 < s := half_pos hr
  let c (t : ℝ) := max (-s) (min s t)
  have hc (t) : c t ∈ Metric.ball (0 : ℝ) r := by
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt, c, max_lt_iff]
    exact ⟨lt_of_lt_of_le (by unfold s; linarith) (le_max_left _ _),
      by linarith, lt_of_le_of_lt (min_le_left _ _) (by unfold s; linarith)⟩
  let P (y : ℝ × A) := (c y.1,b y.2)
  have hp : Continuous P := by unfold P c; fun_prop
  have H (y : ℝ × A) : ContDiffAt ℝ 2 f (P y) := hball (hc _) _
  have G (y : ℝ × A) : ContDiffAt ℝ 1 g (P y) :=
    ((H y).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  let L (k : ℝ × B → ℝ) (t : ℝ) (x : A) := k (P (t,x))
  have Hf : Continuous (fun y : ℝ × A => L f y.1 y.2) :=
    continuous_iff_continuousAt.mpr fun y => (H y).continuousAt.comp hp.continuousAt
  have Hg : Continuous (fun y : ℝ × A => L g y.1 y.2) :=
    continuous_iff_continuousAt.mpr fun y => (G y).continuousAt.comp hp.continuousAt
  have Hh : Continuous (fun y : ℝ × A => L h y.1 y.2) :=
    continuous_iff_continuousAt.mpr fun y =>
      (((G y).fderiv_right (m := 0) (by norm_num)).clm_apply
        (contDiffAt_const (c := ((1,0) : ℝ × B)))).continuousAt.comp hp.continuousAt
  have ce (t) (ht : t ∈ Ioo (-s) s) : c t = t :=
    (show max (-s) (min s t) = t by rw [min_eq_right ht.2.le,max_eq_right ht.1.le])
  have hd (k : ℝ × B → ℝ) (t) (ht : t ∈ Ioo (-s) s) (x : A)
      (hk : DifferentiableAt ℝ k (P (t,x))) :
      HasDerivAt (fun a => L k a x) (fderiv ℝ k (P (t,x)) (1,0)) t := by
    have hc' : HasDerivAt c 1 t := (hasDerivAt_id t).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioo_mem_nhds ht.1 ht.2 : ∀ᶠ a in 𝓝 t, a ∈ Ioo (-s) s) ce)
    exact hk.hasFDerivAt.comp_hasDerivAt t (hc'.prodMk (hasDerivAt_const t (b x)))
  have df t ht x := hd f t ht x ((H (t,x)).differentiableAt (by norm_num))
  have dg t ht x := hd g t ht x ((G (t,x)).differentiableAt one_ne_zero)
  have nh : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioo (-s) s := Ioo_mem_nhds (neg_lt_zero.mpr hs) hs
  have eq : (fun t => ∫ x, f (t,b x) ∂μ) =ᶠ[𝓝 (0 : ℝ)] fun t => ∫ x, L f t x ∂μ := by
    filter_upwards [nh] with t ht
    simp only [L,P,ce t ht]
  constructor
  · apply costaIndexTwiceAtZero.congr _ eq.symm
    have heq : deriv (fun t => ∫ x, L f t x ∂μ) =ᶠ[𝓝 (0 : ℝ)]
        fun t => ∫ x, L g t x ∂μ :=
      nh.mono fun t ht => (indexArea_hasDerivAt_integral_local μ (L f) (L g) Hf Hg hs df ht).deriv
    exact ⟨nh.mono fun t ht =>
      (indexArea_hasDerivAt_integral_local μ (L f) (L g) Hf Hg hs df ht).differentiableAt,
      heq.differentiableAt_iff.mpr (indexArea_hasDerivAt_integral_local μ (L g) (L h)
        Hg Hh hs dg nh.self_of_nhds).differentiableAt⟩
  rw [eq.deriv.deriv_eq,indexArea_second_integral_local μ (L f) (L g) (L h) Hf Hg Hh hs df dg]
  apply integral_congr_ae
  filter_upwards [] with x
  have e1 : (fun t => f (t,b x)) =ᶠ[𝓝 (0 : ℝ)] fun t => L f t x := by
    filter_upwards [nh] with t ht
    simp only [L,P,ce t ht]
  have e2 : deriv (fun t => L f t x) =ᶠ[𝓝 (0 : ℝ)] fun t => L g t x :=
    nh.mono fun t ht => (df t ht x).deriv
  rw [e1.deriv.deriv_eq,e2.deriv_eq]
  exact (dg 0 nh.self_of_nhds x).deriv.symm

local notation "E" => CostaChallenge.Space
theorem costaIndex_cross_contDiffAt (x : E × E) :
    ContDiffAt ℝ 2 (fun p : E × E => costaIndexCross p.1 p.2) x := by
  apply (contDiffAt_piLp 2).mpr
  intro i
  fin_cases i
  · change ContDiffAt ℝ 2 (fun p : E × E =>
      p.1 1 * p.2 2 - p.1 2 * p.2 1) x
    fun_prop
  · change ContDiffAt ℝ 2 (fun p : E × E =>
      p.1 2 * p.2 0 - p.1 0 * p.2 2) x
    fun_prop
  · change ContDiffAt ℝ 2 (fun p : E × E =>
      p.1 0 * p.2 1 - p.1 1 * p.2 0) x
    fun_prop

variable (D : CostaChallenge.CostaBackground)
  (u : ℝ → CostaChallenge.CostaSquareTorus → ℝ) (ε : ℝ)
local notation "F" => costaArticleBackgroundCoverMap D u ε
local notation "N" => costaArticleBackgroundUnitNormal D u ε
local notation "T" => costaArticleBackgroundTangentCross D u ε

theorem costaIndex_article_integrated_hessian
    (K : Set ℂ) (hk : IsCompact K)
    (hf : ∀ z ∈ K, ContDiffAt ℝ 2 F z) (ht : ∀ z ∈ K, T z ≠ 0)
    (hm : ∀ z ∈ K, costaIndexArticleMinimalAt D u ε z)
    (v : ℂ → ℝ) (hv : ∀ z ∈ K, ContDiffAt ℝ 1 v z) :
    costaIndexTwiceAtZero (fun t : ℝ => ∫ z in K,
      let G := fderiv ℝ (indexNormalPatch F N v t) z
      ‖costaIndexCross (G 1) (G Complex.I)‖) ∧
    deriv (deriv (fun t : ℝ => ∫ z in K,
      let G := fderiv ℝ (indexNormalPatch F N v t) z
      ‖costaIndexCross (G 1) (G Complex.I)‖)) 0 =
      ∫ z in K, costaDirichletDensity (costaArticleBackgroundCurvatureCoefficients D u ε z)
        (fderiv ℝ v z 1) (fderiv ℝ v z Complex.I) -
      costaArticleBackgroundAreaWeightedCurvatureDensity D u ε z * v z ^ 2 := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let μ : Measure K := Measure.comap Subtype.val volume
  let : IsFiniteMeasure μ := by
    apply IsFiniteMeasure.mk
    unfold μ
    rw [(MeasurableEmbedding.subtype_coe hk.measurableSet).comap_apply, image_univ,
      Subtype.range_coe_subtype]
    exact hk.measure_lt_top
  let V := fun z => v z • N z
  have hd (z) (hz : z ∈ K) := (hf z hz).fderiv_right (m := 1) (by norm_num)
  have hn (z) (hz : z ∈ K) : ContDiffAt ℝ 1 N z := by
    have hc : ContDiffAt ℝ 1 T z := ((costaIndex_cross_contDiffAt _).of_le
      (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp z
        (((hd z hz).clm_apply (contDiffAt_const (c := (1:ℂ)))).prodMk
         ((hd z hz).clm_apply (contDiffAt_const (c := Complex.I))))
    exact ((hc.norm ℝ (ht z hz)).inv (norm_ne_zero_iff.mpr (ht z hz))).smul hc
  have hV (z) (hz : z ∈ K) : ContDiffAt ℝ 1 V z := (hv z hz).smul (hn z hz)
  let B := (ℂ →L[ℝ] E) × (ℂ →L[ℝ] E)
  let b (z : K) : B := (fderiv ℝ F z, fderiv ℝ V z)
  have hb : Continuous b := by
    apply Continuous.prodMk
    · exact continuous_iff_continuousAt.mpr fun z =>
        (hd z z.property).continuousAt.comp continuous_subtype_val.continuousAt
    · exact continuous_iff_continuousAt.mpr fun z =>
        ((hV z z.property).fderiv_right (m := 0) (by norm_num)).continuousAt.comp
          continuous_subtype_val.continuousAt
  let G (p : ℝ × B) (w : ℂ) := p.2.1 w + p.1 • p.2.2 w
  let J (p : ℝ × B) := ‖costaIndexCross (G p 1) (G p Complex.I)‖
  have hj (z : K) : ContDiffAt ℝ 2 J (0,b z) := by
    have hg (w : ℂ) : ContDiffAt ℝ 2 (fun p => G p w) (0,b z) := by
      unfold G B
      fun_prop
    apply ContDiffAt.norm ℝ ((costaIndex_cross_contDiffAt _).comp (0,b z)
      ((hg 1).prodMk (hg Complex.I)))
    simpa [Function.comp,G,b,costaArticleBackgroundTangentCross] using ht z z.property
  have he (t : ℝ) (z : K) : fderiv ℝ (indexNormalPatch F N v t) z =
      fderiv ℝ F z + t • fderiv ℝ V z := by
    have eq : indexNormalPatch F N v t = F + t • V := by
      funext y
      simp [indexNormalPatch,V,smul_smul]
    rw [eq]
    exact (((hf z z.property).differentiableAt (by norm_num)).hasFDerivAt.add
      (((hV z z.property).differentiableAt one_ne_zero).hasFDerivAt.const_smul t)).fderiv
  simp_rw [← integral_subtype_comap hk.measurableSet, he]
  have hJ := costaIndex_compact_second_integral μ b hb J hj
  refine ⟨hJ.1, hJ.2.trans ?_⟩
  apply integral_congr_ae
  filter_upwards [] with z
  have hh := costaIndex_article_normal_patch_hessian D u ε z (hf z z.property)
    (ht z z.property) (hm z z.property) v ((hv z z.property).differentiableAt one_ne_zero)
  simp_rw [he] at hh
  exact hh


end SteklovLean.Costa
