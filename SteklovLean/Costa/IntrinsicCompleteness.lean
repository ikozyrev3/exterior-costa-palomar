module

public import SteklovLean.Costa.GlobalMinimality

@[expose] public section

/-! The actual pullback intrinsic distance and completeness of the Costa immersion. -/
noncomputable section
namespace SteklovLean.Costa
open Set Filter Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal Bundle
open SteklovLean.ImmersionPullbackMetric SteklovLean.ImmersionInducedMetric


/-- The actual positive pullback metric, with no extra geometric metric premise. -/
@[instance_reducible]
def costaIntrinsicRiemannianBundle :
    RiemannianBundle (fun p : costaRegularTorusOpen => TangentSpace 𝓘(ℝ, ℂ) p) :=
  ⟨(pullbackContMDiffRiemannianMetric costaTorusC2Immersion).toRiemannianMetric⟩

lemma costaIntrinsicContinuousRiemannianBundle :
    letI := costaIntrinsicRiemannianBundle
    IsContinuousRiemannianBundle ℂ (fun p : costaRegularTorusOpen => TangentSpace 𝓘(ℝ, ℂ) p) := by
  let := costaIntrinsicRiemannianBundle
  let g := pullbackContMDiffRiemannianMetric costaTorusC2Immersion
  exact ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩


lemma isConnected_costaRegularParameters : IsConnected costaRegularParameters := by
  have hc : Set.Countable (squareLattice : Set ℂ) := countable_of_Lindelof_of_discrete (X := squareLattice)
  have h₁ := hc.preimage (f := fun z : ℂ => z - 1 / 2) (by
    intro z w h
    linear_combination h)
  have h₂ := hc.preimage (f := fun z : ℂ => z - Complex.I / 2) (by
    intro z w h
    linear_combination h)
  have h := ((hc.union h₁).union h₂).isConnected_compl_of_one_lt_rank (by simp)
  have he : costaRegularParameters = ((squareLattice : Set ℂ) ∪
      (fun z : ℂ => z - 1 / 2) ⁻¹' (squareLattice : Set ℂ) ∪
      (fun z : ℂ => z - Complex.I / 2) ⁻¹' (squareLattice : Set ℂ))ᶜ := by
    ext z
    simp [costaRegularParameters, and_assoc]
  rwa [he]

instance costaRegularTorusConnected : ConnectedSpace costaRegularTorusOpen := by
  let : ConnectedSpace costaRegularParameters := isConnected_iff_connectedSpace.mp isConnected_costaRegularParameters
  let f : costaRegularParameters → costaRegularTorusOpen :=
    fun z => ⟨(z.val : CostaParameterTorus), (mem_costaRegularTorusDomain z.val).mpr z.property⟩
  have hf : Continuous f := by
    exact (QuotientAddGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _
  have hs : Function.Surjective f := by
    intro q
    refine ⟨⟨Quotient.out (q : CostaParameterTorus), costa_chart_center_regular q⟩, ?_⟩
    apply Subtype.ext
    exact Quotient.out_eq _
  exact hs.connectedSpace hf


end SteklovLean.Costa
