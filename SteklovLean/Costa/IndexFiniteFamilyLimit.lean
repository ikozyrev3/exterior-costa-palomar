module

public import SteklovLean.Costa.IndexCompactAssembly
public import SteklovLean.Costa.IndexCompactHessian
public import SteklovLean.Costa.IndexSmoothCutoffSpace
public import SteklovLean.Costa.IndexSupportSeparation

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter MeasureTheory Manifold Set
open scoped Topology ContDiff
local notation "Q" => costaRegularTorusOpen
local notation "J" => 𝓘(ℝ, ℂ)

theorem costaIndex_family_chart_bounds {n : ℕ} {S : Set Q}
    (v : Fin n → Q → ℝ) (hv : ∀ i, ContMDiff J 𝓘(ℝ, ℝ) 1 (v i))
    (L : List (CostaIndexSignedPatch S)) :
    ∃ M : ℝ, ∀ x ∈ Metric.sphere (0 : Fin n → ℝ) 1, ∀ a ∈ L, ∀ z ∈ a.K,
      |∑ i, x i * v i ((chartAt ℂ a.p).symm z)| ≤ M ∧
      ‖fderiv ℝ ((fun q => ∑ i, x i * v i q) ∘ (chartAt ℂ a.p).symm) z‖ ≤ M := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨B,hB⟩ := ih
    let e := chartAt ℂ a.p
    let f (i) := v i ∘ e.symm
    have hf (i) : ContDiffOn ℝ 1 (f i) e.target :=
      contMDiffOn_iff_contDiffOn.mp ((hv i).comp_contMDiffOn
        ((contMDiffOn_costa_source_chart_symm a.p).of_le (by norm_num)))
    let T := Metric.sphere (0 : Fin n → ℝ) 1 ×ˢ a.K
    have ht : IsCompact T := (isCompact_sphere _ _).prod a.compact
    have hz : MapsTo Prod.snd T e.target := fun _ h => a.target h.2
    have hx (i : Fin n) : ContinuousOn (fun y : (Fin n → ℝ) × ℂ => y.1 i) T :=
      ((continuous_apply i).comp continuous_fst).continuousOn
    have h1 : ContinuousOn (fun y => ∑ i, y.1 i * f i y.2) T :=
      continuousOn_finsetSum _ fun i _ =>
        (hx i).mul ((hf i).continuousOn.comp continuous_snd.continuousOn hz)
    have h2 : ContinuousOn (fun y => ∑ i, y.1 i • fderiv ℝ (f i) y.2) T :=
      continuousOn_finsetSum _ fun i _ =>
        (hx i).smul (((hf i).continuousOn_fderiv_of_isOpen e.open_target
          (by norm_num)).comp continuous_snd.continuousOn hz)
    obtain ⟨C,hC⟩ := ht.exists_bound_of_continuousOn (h1.prodMk h2)
    refine ⟨max B C, ?_⟩
    intro x hxs b hb z hzs
    rcases List.mem_cons.mp hb with rfl | hb
    · have he (i) : DifferentiableAt ℝ (f i) z :=
        ((hf i).differentiableOn (by norm_num)).differentiableAt
          (e.open_target.mem_nhds (b.target hzs))
      have hd := (HasFDerivAt.fun_sum (u := Finset.univ)
        fun i _ => (he i).hasFDerivAt.const_mul (x i)).fderiv
      have h := hC (x,z) ⟨hxs,hzs⟩
      rw [Prod.norm_def, Real.norm_eq_abs] at h
      exact ⟨(max_le_iff.mp h).1.trans (le_max_right _ _),
        (congrArg norm hd).le.trans ((max_le_iff.mp h).2.trans (le_max_right _ _))⟩
    · exact ⟨(hB x hxs b hb z hzs).1.trans (le_max_left _ _),
        (hB x hxs b hb z hzs).2.trans (le_max_left _ _)⟩

theorem costaIndex_family_uniform_limit
    (S : Set Q) (hS : IsCompact S)
    (hs : ∀ q ∈ S, (q : CostaParameterTorus) ≠ CostaChallenge.costaSaddle) :
    ∃ L : List (CostaIndexSignedPatch S), costaIndexIntegratesCompact S L ∧
    ∀ (D : CostaChallenge.CostaBackground), costaChallengeIsArticleBackground D →
    ∀ u : ℝ → CostaChallenge.CostaSquareTorus → ℝ, D.SmoothLimit u →
    ∀ (n : ℕ) (v : Fin n → Q → ℝ), (∀ i, ContMDiff J 𝓘(ℝ, ℝ) 1 (v i)) →
    (∀ i, tsupport (v i) ⊆ S) → ∀ η : ℝ, 0 < η →
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ x ∈ Metric.sphere (0 : Fin n → ℝ) 1,
      |(L.map (costaIndexSignedEnergy D u ε (fun q => ∑ i, x i * v i q))).sum -
        costaSecondVariationForm (fun q => ∑ i, x i * v i q)| < η := by
  obtain ⟨L,hint,hL⟩ := costaIndex_jacobi_uniform_compact S hS hs
  refine ⟨L, hint, ?_⟩
  intro D ha u hl n v hv ht η hη
  obtain ⟨M,hM⟩ := costaIndex_family_chart_bounds v hv L
  filter_upwards [hL D ha u hl M η hη] with ε he
  intro x hx
  let w : Q → ℝ := fun q => ∑ i, x i * v i q
  have hw : ContMDiff J 𝓘(ℝ, ℝ) 1 w :=
    ContMDiff.sum (fun i _ => contMDiff_const.mul (hv i))
  have hws : tsupport w ⊆ S := by
    apply closure_minimal _ hS.isClosed
    intro q hq
    by_contra hn
    have hz (i) : v i q = 0 := image_eq_zero_of_notMem_tsupport (fun h => hn (ht i h))
    apply hq
    simp [w,hz]
  have hi : (∫ q in S, costaSecondVariationDensity w q ∂costaInducedAreaMeasure) =
      costaSecondVariationForm w :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun q hq => costaSecondVariationDensity_zero_off_support w (fun h => hq (hws h)))
  rw [← hi]
  exact he w hw (hM x hx)

variable {n : ℕ} [NeZero n]

theorem costaIndex_deformed_coordinate_gap
    (hindex : costaCompactNegativeSpace n) :
    ∃ (v : Fin n → Q → ℝ) (S : Set Q) (L : List (CostaIndexSignedPatch S)) (γ : ℝ),
      (∀ i, ContMDiff J 𝓘(ℝ, ℝ) ∞ (v i)) ∧ IsCompact S ∧
      (∀ i, tsupport (v i) ⊆ S) ∧
      (∀ q ∈ S, (q : CostaParameterTorus) ≠ CostaChallenge.costaSaddle) ∧
      costaIndexIntegratesCompact S L ∧ 0 < γ ∧ ∀ (D : CostaChallenge.CostaBackground), costaChallengeIsArticleBackground D →
      ∀ u : ℝ → CostaChallenge.CostaSquareTorus → ℝ, D.SmoothLimit u →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ x ∈ Metric.sphere (0 : Fin n → ℝ) 1,
        (L.map (costaIndexSignedEnergy D u ε (fun q => ∑ i, x i * v i q))).sum < -γ := by
  obtain ⟨w,hw,hc,hn⟩ := costa_index_smooth_cutoff_coordinates hindex
  obtain ⟨δ,hδ,h1,hneg⟩ :=
    ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
      (((show ∀ᶠ δ : ℝ in 𝓝 0, δ < 1 from Iio_mem_nhds (by norm_num)).filter_mono
        nhdsWithin_le_nhds).and hn)).exists
  let v (i : Fin n) (q : Q) := costaIndexGlobalSmoothLogCutoff δ q * w i q
  have hv (i) : ContMDiff J 𝓘(ℝ, ℝ) ∞ (v i) :=
    (costaIndexGlobalSmoothLogCutoff_contMDiff δ hδ h1).mul (hw i)
  have hv1 (i) := (hv i).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by norm_num)
  have hvc (i) : HasCompactSupport (v i) := (hc i).mul_left
  let S := ⋃ i, tsupport (v i)
  have hS : IsCompact S := isCompact_iUnion (fun i => (hvc i).isCompact)
  have ht (i) : tsupport (v i) ⊆ S := subset_iUnion (fun j => tsupport (v j)) i
  have hs : ∀ q ∈ S, (q : CostaParameterTorus) ≠ CostaChallenge.costaSaddle := by
    intro q hq he
    have eq : q = costaIndexSaddleRegularPoint := Subtype.ext he
    subst q
    obtain ⟨i,hi⟩ := mem_iUnion.mp hq
    exact notMem_tsupport_iff_eventuallyEq.mpr
      (costa_index_cutoff_eventually_zero δ hδ h1 (w i)) hi
  let b (i) : costaC1CompactTestSpace := ⟨v i,hv1 i,hvc i⟩
  let A : (Fin n → ℝ) →ₗ[ℝ] costaC1CompactTestSpace := ∑ i, (LinearMap.proj i).smulRight (b i)
  let R := costaSecondVariationQuadraticForm.comp A
  have hr (x) : R x = costaSecondVariationForm (fun q => ∑ i, x i * v i q) := by
    change costaSecondVariationForm (A x : Q → ℝ) = _
    congr 1
    funext q
    simp [A, b, LinearMap.sum_apply, Finset.sum_apply]
  have hunit : (Metric.sphere (0 : Fin n → ℝ) 1).Nonempty := by
    refine ⟨Pi.single (0 : Fin n) (1:ℝ), ?_⟩
    rw [mem_sphere_zero_iff_norm, Pi.norm_single, norm_one]
  have hnegative : ∀ x ∈ Metric.sphere (0 : Fin n → ℝ) 1, R x < 0 := by
    intro x hx
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    rw [hr]
    convert hneg x hx0 using 2
    funext q
    simp only [v, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨r,hp,hgap⟩ := costa_exists_uniform_negative_gap_of_unit_sphere_negativity
    R (costa_continuous_quadraticForm_pi R) hunit hnegative
  obtain ⟨L,hint,hL⟩ := costaIndex_family_uniform_limit S hS hs
  refine ⟨v,S,L,r/2,hv,hS,ht,hs,hint,half_pos hp,?_⟩
  intro D ha u hl
  filter_upwards [hL D ha u hl n v hv1 ht _ (half_pos hp)] with ε he
  intro x hx
  have h := (abs_lt.mp (he x hx)).2
  rw [← hr] at h
  linarith [hgap x hx]

end SteklovLean.Costa
