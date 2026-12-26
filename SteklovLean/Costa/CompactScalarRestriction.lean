module

public import SteklovLean.Costa.FullTorusSymmetryUniqueness
public import SteklovLean.Costa.RotationJacobi
public import SteklovLean.Costa.TorusEndEscape

@[expose] public section

/-! Restriction from the genuine compact parameter torus to its regular part.
No compactified Fredholm or surjectivity theorem is asserted. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Manifold Filter InnerProductSpace Laplacian
open scoped Topology ContDiff RealInnerProductSpace

lemma costaCompactScalar_restrict_bounded (u : CostaParameterTorus → ℝ) (hu : Continuous u) :
    ∃ C : ℝ, ∀ q : costaRegularTorusOpen, |u q.val| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  exact ⟨C, fun q ↦ by simpa only [Real.norm_eq_abs] using hC q.val (Set.mem_univ _)⟩

lemma costaCompactScalar_restrict_mem_boundedC2 (u : CostaParameterTorus → ℝ)
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 u) :
    (fun q : costaRegularTorusOpen ↦ u q.val) ∈ costaBoundedC2ScalarDomain := by
  exact ⟨hu.comp contMDiff_subtype_val, costaCompactScalar_restrict_bounded u hu.continuous⟩

lemma costaCompactScalar_eq_of_restrict {u v : CostaParameterTorus → ℝ}
    (hu : Continuous u) (hv : Continuous v)
    (he : ∀ q : costaRegularTorusOpen, u q.val = v q.val) : u = v := by
  have hc : IsClosed {q : CostaParameterTorus | u q = v q} := isClosed_eq hu hv
  have hs : costaRegularTorusDomain ⊆ {q : CostaParameterTorus | u q = v q} :=
    fun q hq ↦ he ⟨q, hq⟩
  funext q
  exact closure_minimal hs hc (dense_costaRegularTorusDomain q)

lemma costaCompactScalar_cover_restrict_germ (u : CostaParameterTorus → ℝ)
    {z : ℂ} (hz : z ∈ costaRegularParameters) :
    costaScalarCoverReadout (fun q : costaRegularTorusOpen ↦ u q.val) =ᶠ[𝓝 z]
      (u ∘ costaTorusProjection) := by
  filter_upwards [isOpen_costaRegularParameters.mem_nhds hz] with y hy
  simp only [costaScalarCoverReadout, dite_eq_left hy, Function.comp_apply]

lemma costaCompactScalar_restrict_equivariant (u : CostaParameterTorus → ℝ)
    (he : ∀ e : costaArticleSymmetryGroup, ∀ q,
      u (costaArticleFullTorusAction e q) = costaArticleCharacter e * u q) :
    ∀ e : costaArticleSymmetryGroup, ∀ q : costaRegularTorusOpen,
      u (costaArticleSourceAction e q).val = costaArticleCharacter e * u q.val := by
  intro e q
  simpa only [costaArticleFullTorusAction_restrict] using he e q.val

lemma costaCompactScalar_zero_of_regular_scaled_jacobi (hN : CostaNoEquivariantKernel)
    (u : CostaParameterTorus → ℝ) (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 u)
    (he : ∀ e : costaArticleSymmetryGroup, ∀ q,
      u (costaArticleFullTorusAction e q) = costaArticleCharacter e * u q)
    (hJ : ∀ q : costaRegularTorusOpen,
      laplacian (u ∘ costaTorusProjection) (Quotient.out (q : CostaParameterTorus)) +
        costaConformalMetricFactor q * costaSquaredSecondFundamentalForm q * u q.val = 0) : u = 0 := by
  let ur : costaRegularTorusOpen → ℝ := fun q ↦ u q.val
  have hur := costaCompactScalar_restrict_mem_boundedC2 u hu
  have hker : ur ∈ costaBoundedJacobiFields := by
    apply (mem_costaBoundedJacobiFields_iff ur).mpr
    refine ⟨hur, fun q ↦ ?_⟩
    have h := costaJacobiOperator_conformal ⟨ur, hur⟩ q
    have hg := (laplacian_congr_nhds
      (costaCompactScalar_cover_restrict_germ u (costa_chart_center_regular q))).eq_of_nhds
    change laplacian (costaScalarCoverReadout ur) _ = _ at hg
    change costaConformalMetricFactor q * costaJacobiOperator ⟨ur, hur⟩ q =
      laplacian (costaScalarCoverReadout ur) _ +
        costaConformalMetricFactor q * costaSquaredSecondFundamentalForm q * u q.val at h
    rw [hg, hJ q] at h
    exact (mul_eq_zero.mp h).resolve_left (ne_of_gt (costaConformalMetricFactor_pos q))
  have hz := hN ur hker
    (costaCompactScalar_restrict_equivariant u he)
  apply costaCompactScalar_eq_of_restrict hu.continuous continuous_const
  intro q
  exact congrFun hz q

end SteklovLean.Costa
