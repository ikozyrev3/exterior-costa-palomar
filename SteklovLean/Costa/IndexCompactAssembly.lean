module

public import SteklovLean.Costa.IndexIntrinsicPatch

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Bundle Filter MeasureTheory Manifold Set
open scoped Topology

local notation "Q" => costaRegularTorusOpen

/-- Signed patches from inclusion-exclusion. Each planar set lies in one chart. -/
structure CostaIndexSignedPatch (S : Set Q) where
  p : Q
  K : Set ℂ
  compact : IsCompact K
  target : K ⊆ (chartAt ℂ p).target
  inside : (chartAt ℂ p).symm '' K ⊆ S
  sign : ℝ
  unit : |sign| = 1

/-- Inclusion-exclusion for compact subsets, including image area under
an injective continuous parametrization of finite area. -/
def costaIndexIntegratesCompact (S : Set Q) (L : List (CostaIndexSignedPatch S)) : Prop :=
  ∀ m : Set Q → ℝ, m ∅ = 0 →
    (∀ A B, A ⊆ S → B ⊆ S → IsCompact A → IsCompact B →
      m (A ∪ B) + m (A ∩ B) = m A + m B) →
    m S = (L.map fun a => a.sign * m ((chartAt ℂ a.p).symm '' a.K)).sum

theorem costaIndex_compact_assembly (S : Set Q) (hS : IsCompact S) :
    ∃ L : List (CostaIndexSignedPatch S), costaIndexIntegratesCompact S L := by
  classical
  let : LocallyCompactSpace Q := ChartedSpace.locallyCompactSpace ℂ Q
  let P (U : Set Q) := ∀ T ⊆ closure U, T ⊆ S → IsCompact T →
    ∀ b : ℝ, |b| = 1 → ∃ L : List (CostaIndexSignedPatch S),
      ∀ m : Set Q → ℝ, m ∅ = 0 →
        (∀ A B, A ⊆ S → B ⊆ S → IsCompact A → IsCompact B →
          m (A ∪ B) + m (A ∩ B) = m A + m B) →
        b * m T = (L.map fun a => a.sign * m ((chartAt ℂ a.p).symm '' a.K)).sum
  have H : P S := by
    apply hS.induction_on (p := P)
    · intro T h _ _ b _
      refine ⟨[], fun F hf _ => ?_⟩
      rw [closure_empty] at h
      simp [subset_empty_iff.mp h,hf]
    · intro U V huv h T ht
      exact h T (ht.trans (closure_mono huv))
    · intro U V hu hv T ht hs hc b hb
      let A := T ∩ closure U
      let B := T ∩ closure V
      have hA : IsCompact A := hc.inter_right isClosed_closure
      have hB : IsCompact B := hc.inter_right isClosed_closure
      have hab : A ∪ B = T := by
        rw [closure_union] at ht
        exact (inter_union_distrib_left T _ _).symm.trans (inter_eq_self_of_subset_left ht)
      obtain ⟨l,hl⟩ := hu A inter_subset_right (inter_subset_left.trans hs) hA b hb
      obtain ⟨m,hm⟩ := hv B inter_subset_right (inter_subset_left.trans hs) hB b hb
      obtain ⟨n,hn⟩ := hu (A ∩ B) (inter_subset_left.trans inter_subset_right)
        (inter_subset_left.trans (inter_subset_left.trans hs)) (hA.inter hB)
        (-b) (by rwa [abs_neg])
      refine ⟨l ++ m ++ n, fun F h0 hf => ?_⟩
      simp only [List.map_append,List.sum_append, ← hl F h0 hf, ← hm F h0 hf, ← hn F h0 hf]
      rw [← hab]
      linear_combination b * hf A B (inter_subset_left.trans hs) (inter_subset_left.trans hs) hA hB
    · intro p _
      obtain ⟨A,ha,hxa,hau⟩ := exists_compact_subset (chartAt ℂ p).open_source
        (mem_chart_source ℂ p)
      refine ⟨A, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hxa), ?_⟩
      intro T ht hs hc b hb
      let e := chartAt ℂ p
      have he : T ⊆ e.source := ht.trans (by rw [ha.isClosed.closure_eq]; exact hau)
      have hi : e.symm '' (e '' T) = T := (e.leftInvOn.mono he).image_image
      refine ⟨[⟨p,e '' T,hc.image_of_continuousOn (e.continuousOn.mono he),
        image_subset_iff.mpr (fun _ hz => e.map_source (he hz)), hi.le.trans hs,b,hb⟩], ?_⟩
      intro F _ _
      simp [← show e = chartAt ℂ p from rfl, hi]
  simpa [costaIndexIntegratesCompact] using H S subset_closure Subset.rfl hS 1 abs_one

local notation "J" => 𝓘(ℝ, ℂ)
local instance localInstance_64338857_1 : RiemannianBundle (fun q : costaRegularTorusOpen => TangentSpace J q) :=
  costaIntrinsicRiemannianBundle
local instance localInstance_64338857_2 : IsContinuousRiemannianBundle ℂ
    (fun q : costaRegularTorusOpen => TangentSpace J q) :=
  costaIntrinsicContinuousRiemannianBundle

def costaIndexSignedEnergy {S : Set Q} (D : CostaChallenge.CostaBackground)
    (u : ℝ → CostaChallenge.CostaSquareTorus → ℝ) (ε : ℝ) (v : Q → ℝ)
    (a : CostaIndexSignedPatch S) : ℝ :=
  a.sign * ∫ z in a.K, costaDirichletDensity (costaArticleBackgroundCurvatureCoefficients D u ε z)
    (fderiv ℝ (v ∘ (chartAt ℂ a.p).symm) z 1)
    (fderiv ℝ (v ∘ (chartAt ℂ a.p).symm) z Complex.I) -
    costaArticleBackgroundAreaWeightedCurvatureDensity D u ε z * v ((chartAt ℂ a.p).symm z)^2

theorem costaIndexIntegratesCompact.integral {S : Set Q} {L : List (CostaIndexSignedPatch S)}
    (h : costaIndexIntegratesCompact S L) (F : Q → ℝ) (hf : Continuous F) :
    (∫ q in S, F q ∂costaInducedAreaMeasure) =
      (L.map fun a => a.sign * ∫ q in (chartAt ℂ a.p).symm '' a.K,
        F q ∂costaInducedAreaMeasure).sum := by
  let := isFiniteMeasureOnCompacts_costaInducedAreaMeasure
  apply h (fun T => ∫ q in T, F q ∂costaInducedAreaMeasure) (by simp)
  intro A B _ _ hA hB
  have he : A ∪ B = (A \ (A ∩ B)) ∪ B := by
    ext x
    simp only [mem_union, Set.mem_sdiff, mem_inter_iff]
    tauto
  have hi := hf.continuousOn.integrableOn_compact (μ := costaInducedAreaMeasure) hA
  rw [he, setIntegral_union (show Disjoint (A \ (A ∩ B)) B from Set.disjoint_left.mpr fun x hx hy => hx.2 ⟨hx.1,hy⟩) hB.measurableSet (hi.mono_set sdiff_subset)
        (hf.continuousOn.integrableOn_compact hB),
        setIntegral_sdiff (hA.inter hB).measurableSet hi inter_subset_left]
  ring

theorem costaIndexIntegratesCompact.cover {S : Set Q} {L : List (CostaIndexSignedPatch S)}
    (h : costaIndexIntegratesCompact S L) {q : Q} (hq : q ∈ S) :
    ∃ a ∈ L, q ∈ (chartAt ℂ a.p).symm '' a.K := by
  classical
  have he := h (fun A => if q ∈ A then 1 else 0) (by simp) (by
    intro A B _ _ _ _
    by_cases ha : q ∈ A <;> by_cases hb : q ∈ B <;> simp [ha,hb])
  by_contra! hn
  have hz : (L.map fun a => a.sign *
      (if q ∈ (chartAt ℂ a.p).symm '' a.K then (1:ℝ) else 0)).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    simp [hn a ha]
  simp only [hz, hq, ↓reduceIte] at he
  exact one_ne_zero he

theorem costaIndexIntegratesCompact.image {S : Set Q} {L : List (CostaIndexSignedPatch S)}
    (h : costaIndexIntegratesCompact S L)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure Y) (f : Q → Y) (hc : ContinuousOn f S) (hi : InjOn f S)
    (hfin : μ (f '' S) ≠ ⊤) :
    μ.real (f '' S) =
      (L.map fun a => a.sign * μ.real (f '' ((chartAt ℂ a.p).symm '' a.K))).sum := by
  apply h (fun A => μ.real (f '' A)) (by simp)
  intro A B ha hb _ hB
  rw [image_union, hi.image_inter ha hb]
  exact measureReal_union_add_inter (hB.image_of_continuousOn (hc.mono hb)).measurableSet
    (measure_ne_top_of_subset (image_mono ha) hfin)
    (measure_ne_top_of_subset (image_mono hb) hfin)

theorem costaIndex_jacobi_uniform_compact
    (S : Set Q) (hS : IsCompact S)
    (hs : ∀ q ∈ S, (q : CostaParameterTorus) ≠ CostaChallenge.costaSaddle) :
    ∃ L : List (CostaIndexSignedPatch S), costaIndexIntegratesCompact S L ∧
    ∀ (D : CostaChallenge.CostaBackground), costaChallengeIsArticleBackground D →
    ∀ u : ℝ → CostaChallenge.CostaSquareTorus → ℝ, D.SmoothLimit u →
    ∀ M η : ℝ, 0 < η →
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ v : Q → ℝ, ContMDiff J 𝓘(ℝ, ℝ) 1 v →
      (∀ a ∈ L, ∀ z ∈ a.K, |v ((chartAt ℂ a.p).symm z)| ≤ M ∧
        ‖fderiv ℝ (v ∘ (chartAt ℂ a.p).symm) z‖ ≤ M) →
      |(L.map (costaIndexSignedEnergy D u ε v)).sum -
        (∫ q in S, costaSecondVariationDensity v q ∂costaInducedAreaMeasure)| < η := by
  obtain ⟨L,hL⟩ := costaIndex_compact_assembly S hS
  refine ⟨L, hL, ?_⟩
  intro D ha u hl M
  let E (v : Q → ℝ) (a : CostaIndexSignedPatch S) :=
    a.sign * ∫ q in (chartAt ℂ a.p).symm '' a.K, costaSecondVariationDensity v q
      ∂costaInducedAreaMeasure
  suffices H : ∀ η : ℝ, 0 < η → ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ v : Q → ℝ, ContMDiff J 𝓘(ℝ, ℝ) 1 v →
      (∀ a ∈ L, ∀ z ∈ a.K, |v ((chartAt ℂ a.p).symm z)| ≤ M ∧
        ‖fderiv ℝ (v ∘ (chartAt ℂ a.p).symm) z‖ ≤ M) →
      |(L.map (costaIndexSignedEnergy D u ε v)).sum - (L.map (E v)).sum| < η by
    intro η hη
    filter_upwards [H η hη] with ε he
    intro v hv hm
    have hc : Continuous (costaSecondVariationDensity v) :=
      ((SteklovLean.ContGrad.continuous_dfNorm_of_contMDiff J hv).pow 2).sub
        (continuous_costaSquaredSecondFundamentalForm.mul (hv.continuous.pow 2))
    rw [hL.integral _ hc]
    exact he v hv hm
  clear hL
  induction L with
  | nil => intro η hη; simp [hη]
  | cons a l ih =>
    intro η hη
    have hw (z) (hz : z ∈ a.K) :
        CostaChallenge.costaSquareProjection z ≠ CostaChallenge.costaSaddle := by
      rw [costaChallenge_projection, ← costa_source_chart_inverse_projection a.p (a.target hz)]
      exact hs _ (a.inside ⟨z,hz,rfl⟩)
    filter_upwards [ih _ (half_pos hη), costaIndex_jacobi_uniform_integrals D ha u hl
      a.p a.K a.compact a.target hw M _ (half_pos hη)] with ε he hf
    intro v hv hm
    simp only [List.map_cons, List.sum_cons, add_sub_add_comm]
    refine (abs_add_le _ _).trans_lt ?_
    rw [← add_halves η]
    refine add_lt_add ?_ (he v hv fun b hb => hm b (List.mem_cons_of_mem _ hb))
    unfold costaIndexSignedEnergy E
    rw [← mul_sub, abs_mul, a.unit, one_mul]
    exact hf v hv (hm a (by simp))

end SteklovLean.Costa
