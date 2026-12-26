module

public import SteklovLean.Costa.RescaledMovingHoleGlobalLimit
public import SteklovLean.Costa.RescaledWeightScaleJetCompactness

@[expose] public section

/-! A synchronized diagonal for independent observation scales. -/
noncomputable section
set_option maxHeartbeats 5000000

namespace SteklovLean.Costa

open Filter Topology
open scoped BoundedContinuousFunction NNReal

/-- The complete value-gradient-Hessian field of one actual source at an
independent observation scale. -/
def costaWeightScaleActualJetField
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℝ) (hε : 0 < ε)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (scale : ℝ) (z : ℂ) : CostaWeightScaleJet :=
  let f := costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale
  (f z, (fderiv ℝ f z, fderiv ℝ (fun t => fderiv ℝ f t) z))

def costaWeightScaleDiagonalDatum
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ) (α : ℝ≥0)
    (ε scale : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hscalePos : ∀ n, 0 < scale n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1) (N : ℕ)
    (hvalid : ∀ n, N ≤ n →
      scale n < costaArticleScaleRadius hHM ∧
      scale n * b ≤ costaArticleScaleRadius hHM ∧
      ∀ y : CostaRescaledAnnulus a b,
        omega + (scale n / Real.pi) • y.val ∈ costaPhysicalHoleInteriorLift (ε n))
    (n : ℕ) : CostaWeightScaleHessianDatum hHM a b α := by
  by_cases hn : N ≤ n
  · exact {
      ε := ε n
      hε := hε n
      scale := scale n
      hscale := hscalePos n
      hscaleRadius := (hvalid n hn).1
      hchart := (hvalid n hn).2.1
      u := u n
      hu := hu n
      hinside := (hvalid n hn).2.2
    }
  · exact {
      ε := ε N
      hε := hε N
      scale := scale N
      hscale := hscalePos N
      hscaleRadius := (hvalid N le_rfl).1
      hchart := (hvalid N le_rfl).2.1
      u := u N
      hu := hu N
      hinside := (hvalid N le_rfl).2.2
    }


/-- One subsequence of a normalized source sequence has uniformly convergent
value-gradient-Hessian fields on every annulus of any nested countable
exhaustion with positive inner radii. Each annulus keeps its own enlarged
chart and actual moving-domain threshold. The three limits are
derivative-compatible on each open annulus, and their restrictions agree. -/
theorem costaWeightScaleJet_exists_diagonal_subsequence_on_nested_annuli
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (a b : ℕ → ℝ) (ha : ∀ i, 0 < a i) (hab : ∀ i, a i ≤ b i)
    (hinner : ∀ i j, i ≤ j → a j ≤ a i)
    (houter : ∀ i j, i ≤ j → b i ≤ b j)
    (α : ℝ≥0)
    (hα : 0 < (α : ℝ))
    (ε scale : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hscalePos : ∀ n, 0 < scale n)
    (hscale : Tendsto scale atTop (𝓝 0))
    (hratio : Tendsto (fun n => ε n / scale n) atTop (𝓝 0))
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ F : ∀ i, ℕ → CostaRescaledAnnulus
        (a i) (b i) →ᵇ CostaWeightScaleJet,
      ∃ L : ∀ i, CostaRescaledAnnulus
        (a i) (b i) →ᵇ CostaWeightScaleJet,
        (∀ i, Tendsto (fun n => F i (φ n)) atTop (𝓝 (L i))) ∧
        (∀ i, ∀ᶠ n in atTop, ∀ y : CostaRescaledAnnulus (a i) (b i),
          F i (φ n) y = costaWeightScaleActualJetField hHM α
            (ε (φ n)) (hε (φ n)) (u (φ n)) (scale (φ n)) y.val) ∧
        (∀ i x, a i < ‖x‖ → ‖x‖ < b i →
          HasFDerivAt
            (costaWeightScaleJetLimitValue
              (a i) (b i) (L i))
            (costaWeightScaleJetLimitGradient
              (a i) (b i) (L i) x) x) ∧
        (∀ i x, a i < ‖x‖ → ‖x‖ < b i →
          HasFDerivAt
            (costaWeightScaleJetLimitGradient
              (a i) (b i) (L i))
            (costaWeightScaleJetLimitHessian
              (a i) (b i) (L i) x) x) ∧
        (∀ i j (hij : i ≤ j) y,
          L i y = L j (costaRescaledAnnulusInclusion
            (hinner i j hij) (houter i j hij) y)) := by
  let ai : ℕ → ℝ := fun i => costaWeightScaleJetInnerRadius (a i)
  let bi : ℕ → ℝ := fun i => costaWeightScaleJetOuterRadius (a i) (b i)
  let Dat : ℕ → Type := fun i =>
    CostaWeightScaleHessianDatum hHM (ai i) (bi i) α
  have hai (i : ℕ) : 0 < ai i := by
    dsimp [ai, costaWeightScaleJetInnerRadius, costaWeightScaleJetMargin]
    nlinarith [ha i]
  have habi (i : ℕ) : ai i ≤ bi i := by
    have hm : 0 < costaWeightScaleJetMargin (a i) := by
      dsimp [costaWeightScaleJetMargin]
      linarith [ha i]
    dsimp [ai, bi, costaWeightScaleJetInnerRadius,
      costaWeightScaleJetOuterRadius]
    linarith [hab i, hm]
  have hvalidExists (i : ℕ) : ∃ N : ℕ, ∀ n, N ≤ n →
      scale n < costaArticleScaleRadius hHM ∧
      scale n * bi i ≤ costaArticleScaleRadius hHM ∧
      ∀ y : CostaRescaledAnnulus (ai i) (bi i),
        omega + (scale n / Real.pi) • y.val ∈ costaPhysicalHoleInteriorLift (ε n) := by
    simpa [ai, bi] using costaWeightScaleHessian_actual_sequence_eventually_datum
      hHM (ai i) (bi i) (hai i) (habi i) ε scale hscalePos hscale hratio
  let N : ℕ → ℕ := fun i => Classical.choose (hvalidExists i)
  have hvalid (i : ℕ) : ∀ n, N i ≤ n →
      scale n < costaArticleScaleRadius hHM ∧
      scale n * bi i ≤ costaArticleScaleRadius hHM ∧
      ∀ y : CostaRescaledAnnulus (ai i) (bi i),
        omega + (scale n / Real.pi) • y.val ∈ costaPhysicalHoleInteriorLift (ε n) :=
    Classical.choose_spec (hvalidExists i)
  let datum : ∀ i, ℕ → Dat i := fun i n =>
    costaWeightScaleDiagonalDatum hHM (ai i) (bi i) α ε scale hε hscalePos u hu
      (N i) (hvalid i) n
  let compactData : ∀ i, ∃ B : Dat i → CostaRescaledAnnulus (a i) (b i) →ᵇ
      CostaWeightScaleJet,
      (∀ d y, B d y = costaWeightScaleJetField hHM (a i) (b i) α d y) ∧
      IsCompact (closure (Set.range B)) := fun i => by
    exact costaWeightScaleJet_field_closure_compact_on_annulus
      hHM (a i) (b i) (ha i) (hab i) α hα
  let B : ∀ i, Dat i → CostaRescaledAnnulus (a i) (b i) →ᵇ
      CostaWeightScaleJet := fun i => Classical.choose (compactData i)
  have hB (i : ℕ) (d : Dat i) (y : CostaRescaledAnnulus (a i) (b i)) :
      B i d y = costaWeightScaleJetField hHM (a i) (b i) α d y :=
    (Classical.choose_spec (compactData i)).1 d y
  have hK (i : ℕ) : IsCompact (closure (Set.range (B i))) :=
    (Classical.choose_spec (compactData i)).2
  let β : ℕ → Type := fun i =>
    CostaRescaledAnnulus (a i) (b i) →ᵇ CostaWeightScaleJet
  let K : ∀ i, Set (β i) := fun i => closure (Set.range (B i))
  have hK' (i : ℕ) : IsCompact (K i) := by
    simpa [K] using hK i
  let X : ℕ → ∀ i, β i := fun n i => B i (datum i n)
  have hX (i : ℕ) : ∀ᶠ n in atTop, X n i ∈ K i := by
    exact Filter.Eventually.of_forall fun n =>
      subset_closure ⟨datum i n, rfl⟩
  have hfirst (i : ℕ) : FirstCountableTopology (β i) := by
    dsimp [β]
    infer_instance
  letI : ∀ i, FirstCountableTopology (β i) := hfirst
  obtain ⟨limitVector, φ, hφ, hcoordinate⟩ :=
    exists_subseq_tendsto_pi_of_eventually_mem K hK' X hX
  let F : ∀ i, ℕ → CostaRescaledAnnulus (a i) (b i) →ᵇ CostaWeightScaleJet :=
    fun i n => X n i
  let L : ∀ i, CostaRescaledAnnulus (a i) (b i) →ᵇ CostaWeightScaleJet :=
    fun i => limitVector i
  have hφtop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have htail (i : ℕ) : ∀ᶠ n in atTop, N i ≤ φ n :=
    hφtop.eventually (eventually_ge_atTop (N i))
  have hdatumTail (i n : ℕ) (hn : N i ≤ n) :
      datum i n = ⟨ε n, hε n, scale n, hscalePos n,
        (hvalid i n hn).1, (hvalid i n hn).2.1, u n, hu n, (hvalid i n hn).2.2⟩ := by
    simp [datum, costaWeightScaleDiagonalDatum, hn]
  have hfield (i n : ℕ) (hn : N i ≤ n)
      (y : CostaRescaledAnnulus (a i) (b i)) :
      F i n y = costaWeightScaleActualJetField hHM α (ε n) (hε n)
        (u n) (scale n) y.val := by
    change B i (datum i n) y = _
    rw [hB i (datum i n) y, hdatumTail i n hn]
    rfl
  have hfieldEventually (i : ℕ) : ∀ᶠ n in atTop, ∀ y : CostaRescaledAnnulus
      (a i) (b i),
      F i (φ n) y = costaWeightScaleActualJetField hHM α
        (ε (φ n)) (hε (φ n)) (u (φ n)) (scale (φ n)) y.val := by
    filter_upwards [htail i] with n hn
    exact hfield i (φ n) hn
  have hconverges (i : ℕ) : Tendsto (fun n => F i (φ n)) atTop (𝓝 (L i)) := by
    simpa [F, X, L] using hcoordinate i
  have hderivatives (i : ℕ) :
      (∀ x : ℂ, a i < ‖x‖ → ‖x‖ < b i →
        HasFDerivAt (costaWeightScaleJetLimitValue (a i) (b i) (L i))
          (costaWeightScaleJetLimitGradient (a i) (b i) (L i) x) x) ∧
      (∀ x : ℂ, a i < ‖x‖ → ‖x‖ < b i →
        HasFDerivAt (costaWeightScaleJetLimitGradient (a i) (b i) (L i))
          (costaWeightScaleJetLimitHessian (a i) (b i) (L i) x) x) := by
    apply costaWeightScaleJet_uniform_limit_derivatives_on_open_annulus
      hHM (a i) (b i) (ha i) α (datum i ∘ φ) (B i) (hB i) (L i) ?_
    simpa [F, X, datum] using hcoordinate i
  have hcompatible (i j : ℕ) (hij : i ≤ j)
      (y : CostaRescaledAnnulus (a i) (b i)) :
      L i y = L j (costaRescaledAnnulusInclusion
        (hinner i j hij) (houter i j hij) y) := by
    let yj := costaRescaledAnnulusInclusion
      (hinner i j hij) (houter i j hij) y
    have hleft : Tendsto (fun n => F i (φ n) y) atTop (𝓝 (L i y)) := by
      exact (continuous_eval_const y).continuousAt.tendsto.comp (hconverges i)
    have hright : Tendsto (fun n => F j (φ n) yj) atTop (𝓝 (L j yj)) := by
      exact (continuous_eval_const yj).continuousAt.tendsto.comp (hconverges j)
    have heq : (fun n => F i (φ n) y) =ᶠ[atTop]
        fun n => F j (φ n) yj := by
      filter_upwards [htail i, htail j] with n hni hnj
      calc
        F i (φ n) y = costaWeightScaleActualJetField hHM α
            (ε (φ n)) (hε (φ n)) (u (φ n)) (scale (φ n)) y.val :=
          hfield i (φ n) hni y
        _ = costaWeightScaleActualJetField hHM α
            (ε (φ n)) (hε (φ n)) (u (φ n)) (scale (φ n)) yj.val := by rfl
        _ = F j (φ n) yj := (hfield j (φ n) hnj yj).symm
    exact tendsto_nhds_unique (hleft.congr' heq) hright
  refine ⟨φ, hφ, F, L, ?_, ?_, ?_, ?_, ?_⟩
  · exact hconverges
  · exact hfieldEventually
  · intro i x hxa hxb
    exact (hderivatives i).1 x hxa hxb
  · intro i x hxa hxb
    exact (hderivatives i).2 x hxa hxb
  · exact hcompatible


end SteklovLean.Costa
