module

public import SteklovLean.Costa.ArclengthChartTransitions

@[expose] public section

/-! Intrinsic covector norms in genuine arclength coordinates. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set Manifold Bundle
open scoped Topology ContDiff Manifold Bundle

lemma covector_norm_eq_abs_unit_parameter {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E →L[ℝ] ℝ) (A : ℝ →L[ℝ] E)
    (hA : ‖A 1‖ = 1) (hsurj : Function.Surjective A) :
    ‖F‖ = |F (A 1)| := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound F (abs_nonneg _)
    intro v
    obtain ⟨x, rfl⟩ := hsurj v
    have hx : A x = x • A 1 := by
      simpa only [smul_eq_mul, mul_one] using A.map_smul x (1 : ℝ)
    rw [real_clm_norm_of_unit A hA x, hx, map_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
  · simpa only [hA, mul_one, Real.norm_eq_abs] using F.le_opNorm (A 1)

section Generic
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℝ M]
  [RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, ℝ) p)]

lemma unit_arclength_covector_norm
    (c : OpenPartialHomeomorph M ℝ)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ M)
    (hunit : ∀ u ∈ c.target, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) c.symm u 1‖ = 1)
    (t : ℝ) (ht : t ∈ c.target)
    (F : TangentSpace 𝓘(ℝ, ℝ) (c.symm t) →L[ℝ] ℝ) :
    ‖F‖ = |F (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) c.symm t 1)| := by
  have hm : c.MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hc).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hc).mdifferentiableOn (by simp)⟩
  exact covector_norm_eq_abs_unit_parameter F
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) c.symm t) (hunit t ht)
    (hm.symm.mfderiv_surjective ht)

lemma unit_arclength_scalar_differential_norm
    (c : OpenPartialHomeomorph M ℝ)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ M)
    (hunit : ∀ u ∈ c.target, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) c.symm u 1‖ = 1)
    (t : ℝ) (ht : t ∈ c.target) (f : M → ℝ)
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f (c.symm t)) :
    ‖mvfderiv 𝓘(ℝ, ℝ) f (c.symm t)‖ = |deriv (f ∘ c.symm) t| := by
  have hi := (contMDiffAt_symm_of_mem_maximalAtlas hc ht).mdifferentiableAt (by simp)
  have he := mvfderiv_comp_apply (g := f) t hf hi (1 : ℝ)
  have hn := unit_arclength_covector_norm c hc hunit t ht
    (mvfderiv 𝓘(ℝ, ℝ) f (c.symm t))
  refine hn.trans ((congrArg abs he).symm.trans ?_)
  unfold mvfderiv
  rw [mfderiv_eq_fderiv]
  exact congrArg abs (fderiv_apply_one_eq_deriv (f := f ∘ c.symm) (x := t))

end Generic

end SteklovLean.Costa
