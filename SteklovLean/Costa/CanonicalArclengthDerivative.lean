module

public import SteklovLean.Costa.ArclengthCovectorNorm
public import SteklovLean.Costa.SmoothCanonicalBoundaryTangent

@[expose] public section

/-! The global signed derivative along the actual smooth canonical unit tangent. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
namespace SteklovLean.Costa
open Filter Set Manifold Bundle
open scoped Topology ContDiff Manifold Bundle

lemma covector_norm_eq_abs_on_unit_line {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hdim : Module.finrank ℝ E = 1) (v : E) (hv : ‖v‖ = 1) (F : E →L[ℝ] ℝ) :
    ‖F‖ = |F v| := by
  have hne : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; norm_num at hv
  let A := ContinuousLinearMap.toSpanSingleton ℝ v
  have hA : ‖A 1‖ = 1 := by simpa only [A, ContinuousLinearMap.toSpanSingleton_apply_one] using hv
  have hsurj : Function.Surjective A := by
    intro w
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' v hne).mp hdim w
    exact ⟨c, hc⟩
  simpa only [A, ContinuousLinearMap.toSpanSingleton_apply_one] using
    covector_norm_eq_abs_unit_parameter F A hA hsurj

section Fields
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℝ M] [IsManifold 𝓘(ℝ, ℝ) ∞ M]

def scalarFieldDerivative (V : (p : M) → TangentSpace 𝓘(ℝ, ℝ) p) (f : M → ℝ) (p : M) : ℝ :=
  mvfderiv 𝓘(ℝ, ℝ) f p (V p)

lemma scalarDifferential_apply_trivialization
    (f : M → ℝ) (p₀ p : M) (v : TangentSpace 𝓘(ℝ, ℝ) p)
    (hp : p ∈ (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) p₀).baseSet) :
    inTangentCoordinates 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id f
      (fun p => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f p) p₀ p
        ((trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) p₀) ⟨p, v⟩).2 = mvfderiv 𝓘(ℝ, ℝ) f p v := by
  change (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) (f p₀)).continuousLinearMapAt ℝ (f p)
    ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f p)
      ((trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) p₀).symmL ℝ p
        ((trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) p₀) ⟨p, v⟩).2)) = _
  rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hp v,
    Bundle.Trivialization.symmL_continuousLinearMapAt _ hp v]
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ (by exact mem_univ _) _]
  rw [trivializationAt_model_space_apply]
  rfl

lemma continuousAt_scalarFieldDerivative
    (V : (p : M) → TangentSpace 𝓘(ℝ, ℝ) p) (f : M → ℝ) (q : M)
    (hV : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun p => TotalSpace.mk' ℝ p (V p)) q)
    (hf : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f q) :
    ContinuousAt (scalarFieldDerivative V f) q := by
  have hD : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ →L[ℝ] ℝ) 0
      (inTangentCoordinates 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id f
        (fun p => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f p) q) q :=
    hf.mfderiv_const (by norm_num)
  have hcoord := (Bundle.contMDiffAt_section q).mp hV
  have heval := hD.clm_apply (hcoord.of_le (show (0 : WithTop ℕ∞) ≤ ∞ by simp))
  have hread : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 0 (scalarFieldDerivative V f) q := by
    apply heval.congr_of_eventuallyEq
    filter_upwards [(trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) q).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' q)] with p hp
    exact (scalarDifferential_apply_trivialization f q p (V p) hp).symm
  exact hread.continuousAt

lemma continuous_scalarFieldDerivative
    (V : (p : M) → TangentSpace 𝓘(ℝ, ℝ) p) (f : M → ℝ)
    (hV : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun p => TotalSpace.mk' ℝ p (V p)))
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f) :
    Continuous (scalarFieldDerivative V f) :=
  continuous_iff_continuousAt.mpr (fun q => continuousAt_scalarFieldDerivative V f q (hV q) (hf q))

omit [IsManifold 𝓘(ℝ, ℝ) ∞ M] in
lemma scalarFieldDerivative_chart_formula
    (V : (p : M) → TangentSpace 𝓘(ℝ, ℝ) p) (f : M → ℝ)
    (c : OpenPartialHomeomorph M ℝ) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ M)
    (q : M) (hq : q ∈ c.source) (hf : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f q) :
    scalarFieldDerivative V f q = deriv (f ∘ c.symm) (c q) * scalarFieldDerivative V c q := by
  have hi := (contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hq)).mdifferentiableAt (by simp)
  have hf' : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f (c.symm (c q)) := by
    rwa [c.left_inv hq]
  have hφ := hf'.comp (c q) hi
  have hc' := (contMDiffAt_of_mem_maximalAtlas hc hq).mdifferentiableAt (by simp)
  have hchain := mvfderiv_comp_apply (g := f ∘ c.symm) q hφ hc' (V q)
  have hnear : ((f ∘ c.symm) ∘ c) =ᶠ[𝓝 q] f := by
    filter_upwards [c.open_source.mem_nhds hq] with p hp
    change f (c.symm (c p)) = f p
    rw [c.left_inv hp]
  have hread : scalarFieldDerivative V ((f ∘ c.symm) ∘ c) q = scalarFieldDerivative V f q :=
    congrArg (fun D => D (V q)) (hnear.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)))
  rw [← hread]
  change mvfderiv 𝓘(ℝ, ℝ) ((f ∘ c.symm) ∘ c) q (V q) = _
  rw [hchain]
  unfold scalarFieldDerivative mvfderiv
  rw [mfderiv_eq_fderiv]
  exact fderiv_eq_deriv_mul (f := f ∘ c.symm) (x := c q)

end Fields

def costaBoundaryArclengthDerivative
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryNormalRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    (CostaPhysicalHoleBoundary ε → ℝ) → CostaPhysicalHoleBoundary ε → ℝ := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε
    (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
  exact scalarFieldDerivative (costaBoundaryCanonicalTangent hHM ε hε hερ)

lemma continuous_costaBoundaryArclengthDerivative
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryNormalRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    ∀ f : CostaPhysicalHoleBoundary ε → ℝ, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f →
      Continuous (costaBoundaryArclengthDerivative hHM ε hε hερ f) := by
  let hεatlas := hερ.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  change ∀ f, _ → _
  intro f hf
  exact continuous_scalarFieldDerivative _ f (contMDiff_costaBoundaryCanonicalTangent hHM ε hε hερ) hf

def costaBoundaryArclengthDerivativeCMap
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryNormalRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    (f : CostaPhysicalHoleBoundary ε → ℝ) → ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f →
      C(CostaPhysicalHoleBoundary ε, ℝ) := by
  let hεatlas := hερ.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  change (f : CostaPhysicalHoleBoundary ε → ℝ) → ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f → _
  intro f hf
  exact ⟨costaBoundaryArclengthDerivative hHM ε hε hερ f,
    continuous_costaBoundaryArclengthDerivative hHM ε hε hερ f hf⟩

lemma abs_costaBoundaryArclengthDerivative
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryNormalRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    let := costaBoundaryFlatRiemannianBundle hHM ε hε (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    ∀ (f : CostaPhysicalHoleBoundary ε → ℝ) (q : CostaPhysicalHoleBoundary ε),
      |costaBoundaryArclengthDerivative hHM ε hε hερ f q| = ‖mvfderiv 𝓘(ℝ, ℝ) f q‖ := by
  let hεatlas := hερ.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  let := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  change ∀ f q, _
  intro f q
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℝ) q) = 1 := by
    change Module.finrank ℝ ℝ = 1
    exact Module.finrank_self ℝ
  exact (covector_norm_eq_abs_on_unit_line hdim _
    (costaBoundaryCanonicalTangent_norm hHM ε hε hερ q) (mvfderiv 𝓘(ℝ, ℝ) f q)).symm

lemma costaBoundaryArclengthDerivative_chart_formula
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryNormalRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    ∀ (c : OpenPartialHomeomorph (CostaPhysicalHoleBoundary ε) ℝ),
      c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) →
      ∀ (f : CostaPhysicalHoleBoundary ε → ℝ) (q : CostaPhysicalHoleBoundary ε), q ∈ c.source →
        MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f q →
        costaBoundaryArclengthDerivative hHM ε hε hερ f q = deriv (f ∘ c.symm) (c q) *
          costaBoundaryArclengthDerivative hHM ε hε hερ c q := by
  let hεatlas := hερ.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  change ∀ c, _ → ∀ f q, _ → _ → _
  intro c hc f q hq hf
  exact scalarFieldDerivative_chart_formula _ f c hc q hq hf

lemma abs_costaBoundaryArclengthDerivative_in_unit_chart
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryNormalRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    let := costaBoundaryFlatRiemannianBundle hHM ε hε (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    ∀ (c : OpenPartialHomeomorph (CostaPhysicalHoleBoundary ε) ℝ),
      c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) →
      (∀ t ∈ c.target, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) c.symm t 1‖ = 1) →
      ∀ (f : CostaPhysicalHoleBoundary ε → ℝ) (q : CostaPhysicalHoleBoundary ε), q ∈ c.source →
        MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f q →
        |costaBoundaryArclengthDerivative hHM ε hε hερ f q| = |deriv (f ∘ c.symm) (c q)| := by
  let hεatlas := hερ.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  let := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  change ∀ c, _ → _ → ∀ f q, _ → _ → _
  intro c hc hu f q hq hf
  have hf' : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f (c.symm (c q)) := by rwa [c.left_inv hq]
  have he := unit_arclength_scalar_differential_norm c hc hu (c q) (c.map_source hq) f hf'
  rw [c.left_inv hq] at he
  exact (abs_costaBoundaryArclengthDerivative hHM ε hε hερ f q).trans he

lemma costaBoundaryArclength_chart_coefficient_abs_one
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryNormalRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    let := costaBoundaryFlatRiemannianBundle hHM ε hε (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    ∀ (c : OpenPartialHomeomorph (CostaPhysicalHoleBoundary ε) ℝ),
      c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) →
      (∀ t ∈ c.target, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) c.symm t 1‖ = 1) →
      ∀ q ∈ c.source, |costaBoundaryArclengthDerivative hHM ε hε hερ c q| = 1 := by
  let hεatlas := hερ.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  let := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  change ∀ c, _ → _ → ∀ q, _ → _
  intro c hc hu q hq
  have hc' := (contMDiffAt_of_mem_maximalAtlas hc hq).mdifferentiableAt (by simp)
  have he := abs_costaBoundaryArclengthDerivative_in_unit_chart hHM ε hε hερ c hc hu c q hq hc'
  have hnear : (c ∘ c.symm) =ᶠ[𝓝 (c q)] (id : ℝ → ℝ) := by
    filter_upwards [c.open_target.mem_nhds (c.map_source hq)] with t ht
    exact c.right_inv ht
  have hd : deriv (c ∘ c.symm) (c q) = 1 := by simpa using hnear.deriv_eq
  simpa only [hd, abs_one] using he

lemma continuousAt_locally_constant_of_abs_one
    {X : Type*} [TopologicalSpace X] (f : X → ℝ) (S : Set X) (q : X)
    (hq : q ∈ S) (hS : S ∈ 𝓝 q) (hf : ContinuousAt f q)
    (habs : ∀ p ∈ S, |f p| = 1) : ∀ᶠ p in 𝓝 q, f p = f q := by
  have hsign : ∀ p ∈ S, f p = 1 ∨ f p = -1 := by
    intro p hp
    by_cases h : 0 ≤ f p
    · exact Or.inl (by simpa only [abs_of_nonneg h] using habs p hp)
    · right
      have he := habs p hp
      rw [abs_of_neg (lt_of_not_ge h)] at he
      linarith
  have hclose : ∀ᶠ p in 𝓝 q, dist (f p) (f q) < 1 :=
    hf.eventually (Metric.ball_mem_nhds _ (by norm_num))
  have hqsign := hsign q hq
  filter_upwards [hS, hclose] with p hp hnear
  rcases hsign p hp with hp₁ | hp₁
  · rcases hqsign with hq₁ | hq₁
    · exact hp₁.trans hq₁.symm
    · rw [hp₁, hq₁, Real.dist_eq] at hnear
      norm_num at hnear
  · rcases hqsign with hq₁ | hq₁
    · rw [hp₁, hq₁, Real.dist_eq] at hnear
      norm_num at hnear
    · exact hp₁.trans hq₁.symm

lemma costaBoundaryArclength_chart_coefficient_locally_constant
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryNormalRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    let := costaBoundaryFlatRiemannianBundle hHM ε hε (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    ∀ (c : OpenPartialHomeomorph (CostaPhysicalHoleBoundary ε) ℝ),
      c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) →
      (∀ t ∈ c.target, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) c.symm t 1‖ = 1) →
      ∀ q ∈ c.source, ∀ᶠ p in 𝓝 q,
        costaBoundaryArclengthDerivative hHM ε hε hερ c p =
          costaBoundaryArclengthDerivative hHM ε hε hερ c q := by
  let hεatlas := hερ.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  let := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  change ∀ c, _ → _ → ∀ q, _ → _
  intro c hc hu q hq
  have hchart : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 c q :=
    (contMDiffAt_of_mem_maximalAtlas hc hq).of_le (by simp)
  have hcont := continuousAt_scalarFieldDerivative
    (costaBoundaryCanonicalTangent hHM ε hε hερ) c q
      (contMDiff_costaBoundaryCanonicalTangent hHM ε hε hερ q) hchart
  exact continuousAt_locally_constant_of_abs_one _ c.source q hq (c.open_source.mem_nhds hq) hcont
    (costaBoundaryArclength_chart_coefficient_abs_one hHM ε hε hερ c hc hu)

end SteklovLean.Costa
