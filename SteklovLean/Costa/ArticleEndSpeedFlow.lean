module

public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import SteklovLean.Costa.ArticleEndLabel

@[expose] public section

/-! The signed Costa end velocity is a globally bounded, globally Lipschitz
scalar field. This gives a uniform local existence time for its vertical ODE. -/
noncomputable section
namespace SteklovLean.Costa

open Filter Manifold Metric Set
open scoped ContDiff Topology

/-- The scalar article velocity read from the vertical coordinate. -/
def costaArticleEndSpeed (z : ℝ) : ℝ :=
  2 * Real.smoothTransition ((z ^ 2 - 1) / (5 / 4 : ℝ)) - 1

theorem costaArticleEndSpeed_contDiff : ContDiff ℝ ∞ costaArticleEndSpeed := by
  unfold costaArticleEndSpeed
  fun_prop

theorem costaArticleEndSpeed_bounds (z : ℝ) :
    -1 ≤ costaArticleEndSpeed z ∧ costaArticleEndSpeed z ≤ 1 := by
  unfold costaArticleEndSpeed
  constructor
  · have h := Real.smoothTransition.nonneg ((z ^ 2 - 1) / (5 / 4 : ℝ))
    linarith
  · have h := Real.smoothTransition.le_one ((z ^ 2 - 1) / (5 / 4 : ℝ))
    linarith

theorem costaArticleEndSpeed_eq_neg_one_of_abs_le_one
    (z : ℝ) (hz : |z| ≤ 1) : costaArticleEndSpeed z = -1 := by
  have hsquare : z ^ 2 ≤ 1 := by
    have hprod := mul_nonneg (show 0 ≤ 1 - |z| by linarith)
      (show 0 ≤ 1 + |z| by positivity)
    nlinarith [hprod, sq_abs z]
  have harg : (z ^ 2 - 1) / (5 / 4 : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
  simp [costaArticleEndSpeed, Real.smoothTransition.zero_of_nonpos harg]

theorem costaArticleEndSpeed_eq_one_of_three_halves_le_abs
    (z : ℝ) (hz : (3 / 2 : ℝ) ≤ |z|) : costaArticleEndSpeed z = 1 := by
  have hsquare : (9 / 4 : ℝ) ≤ z ^ 2 := by
    nlinarith [sq_nonneg (|z| - 3 / 2), sq_abs z]
  have harg : 1 ≤ (z ^ 2 - 1) / (5 / 4 : ℝ) := by
    rw [one_le_div₀ (by norm_num : (0 : ℝ) < 5 / 4)]
    norm_num
    linarith
  norm_num [costaArticleEndSpeed, Real.smoothTransition.one_of_one_le harg]

theorem costaArticleEndSpeed_eq_label (x : CostaAmbient) :
    costaArticleEndSpeed (x 2) = costaArticleEndLabel x := rfl

theorem costaArticleEndSpeed_hasDerivAt_one_of_three_halves_lt
    {z : ℝ} (hz : (3 / 2 : ℝ) < z) :
    HasDerivAt costaArticleEndSpeed 0 z := by
  have heq : costaArticleEndSpeed =ᶠ[𝓝 z] fun _ : ℝ => 1 := by
    filter_upwards [Ioi_mem_nhds hz] with y hy
    change (3 / 2 : ℝ) < y at hy
    have hyabs : (3 / 2 : ℝ) ≤ |y| := by
      rw [abs_of_pos (by linarith : 0 < y)]
      linarith
    exact costaArticleEndSpeed_eq_one_of_three_halves_le_abs y
      hyabs
  exact (hasDerivAt_const z (1 : ℝ)).congr_of_eventuallyEq heq

theorem costaArticleEndSpeed_hasDerivAt_one_of_left
    {z : ℝ} (hz : z < -(3 / 2 : ℝ)) :
    HasDerivAt costaArticleEndSpeed 0 z := by
  have heq : costaArticleEndSpeed =ᶠ[𝓝 z] fun _ : ℝ => 1 := by
    filter_upwards [Iio_mem_nhds hz] with y hy
    change y < -(3 / 2 : ℝ) at hy
    have hyabs : (3 / 2 : ℝ) ≤ |y| := by
      rw [abs_of_neg (by linarith : y < 0)]
      linarith
    exact costaArticleEndSpeed_eq_one_of_three_halves_le_abs y
      hyabs
  exact (hasDerivAt_const z (1 : ℝ)).congr_of_eventuallyEq heq

/-- Compactness bounds the derivative through the transition; outside this
compact interval the end speed is locally constant. -/
theorem exists_costaArticleEndSpeed_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, ‖deriv costaArticleEndSpeed z‖ ≤ C := by
  let f : ℝ → ℝ := fun z ↦ ‖deriv costaArticleEndSpeed z‖
  have hf : Continuous f := by
    exact (costaArticleEndSpeed_contDiff.continuous_deriv (n := ∞) (by simp)).norm
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hf.continuousOn
  let C' := max C 0
  refine ⟨C', le_max_right _ _, ?_⟩
  intro z
  by_cases hlo : z < -2
  · have hderiv := costaArticleEndSpeed_hasDerivAt_one_of_left (lt_trans hlo (by norm_num))
    rw [hderiv.deriv]
    simp [C']
  · by_cases hhi : 2 < z
    · have hderiv := costaArticleEndSpeed_hasDerivAt_one_of_three_halves_lt
        (lt_trans (by norm_num : (3 / 2 : ℝ) < 2) hhi)
      rw [hderiv.deriv]
      simp [C']
    · have hz : z ∈ Icc (-2 : ℝ) 2 := by constructor <;> linarith
      have hmem : f z ∈ f '' Icc (-2 : ℝ) 2 := ⟨z, hz, rfl⟩
      exact (hC hmem).trans (le_max_left _ _)

/-- The article's vertical end-speed profile is globally Lipschitz. -/
theorem costaArticleEndSpeed_lipschitz : ∃ K : NNReal,
    LipschitzWith K costaArticleEndSpeed := by
  obtain ⟨C, hC, hbound⟩ := exists_costaArticleEndSpeed_deriv_bound
  refine ⟨⟨C, hC⟩, ?_⟩
  apply lipschitzWith_of_nnnorm_deriv_le
  · exact fun z => (costaArticleEndSpeed_contDiff.differentiable (by simp)) z
  · intro z
    exact_mod_cast hbound z


/-- On the planar end's central height band, the scalar flow is exactly the
linear vertical translation prescribed by the article. -/
theorem costaArticleEndSpeed_solution_eq_sub_of_abs_lt_half
    {z₀ : ℝ} (hz₀ : |z₀| < 1 / 2) {z : ℝ → ℝ}
    (hinit : z 0 = z₀)
    (hz : ∀ t : ℝ, HasDerivAt z (costaArticleEndSpeed (z t)) t)
    {t : ℝ} (ht : |t| < 1 / 3) : z t = z₀ - t := by
  let g : ℝ → ℝ := fun s => z₀ - s
  obtain ⟨K, hK⟩ := costaArticleEndSpeed_lipschitz
  have hv (s : ℝ) (_ : s ∈ Ioo (-(1 / 3 : ℝ)) (1 / 3)) :
      LipschitzOnWith K (fun y : ℝ => costaArticleEndSpeed y) Set.univ := by
    exact hK.lipschitzOnWith.mono (subset_univ _)
  have hf (s : ℝ) (hs : s ∈ Ioo (-(1 / 3 : ℝ)) (1 / 3)) :
      HasDerivAt z (costaArticleEndSpeed (z s)) s ∧ z s ∈ Set.univ :=
    ⟨hz s, Set.mem_univ _⟩
  have hg (s : ℝ) (hs : s ∈ Ioo (-(1 / 3 : ℝ)) (1 / 3)) :
      HasDerivAt g (costaArticleEndSpeed (g s)) s ∧ g s ∈ Set.univ := by
    have hg' : HasDerivAt g (-1) s := by
      simpa [g] using (hasDerivAt_id s).const_sub z₀
    have hsabs : |s| < 1 / 3 := by
      rw [abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hgabs : |g s| < 1 := by
      calc
        |g s| = |z₀ + (-s)| := by congr 1
        _ ≤ |z₀| + |s| := by simpa [abs_neg] using abs_add_le z₀ (-s)
        _ < 1 := by linarith
    have hspeed : costaArticleEndSpeed (g s) = -1 :=
      costaArticleEndSpeed_eq_neg_one_of_abs_le_one (g s) hgabs.le
    rw [hspeed]
    exact ⟨hg', Set.mem_univ _⟩
  have hunique := ODE_solution_unique_of_mem_Ioo
    (a := -(1 / 3 : ℝ)) (b := 1 / 3) (t₀ := 0)
    (v := fun _ : ℝ => fun y : ℝ => costaArticleEndSpeed y)
    (s := fun _ : ℝ => Set.univ) (f := z) (g := g) hv
    (by constructor <;> norm_num) hf hg (by simpa [g] using hinit)
  have ht' : t ∈ Ioo (-(1 / 3 : ℝ)) (1 / 3) := by
    rw [abs_lt] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  simpa [g] using hunique ht'

/-- Above or below the transition region, the scalar flow is exactly unit
vertical translation on the article's time window. -/
theorem costaArticleEndSpeed_solution_eq_add_of_two_le_abs
    {z₀ : ℝ} (hz₀ : 2 ≤ |z₀|) {z : ℝ → ℝ}
    (hinit : z 0 = z₀)
    (hz : ∀ t : ℝ, HasDerivAt z (costaArticleEndSpeed (z t)) t)
    {t : ℝ} (ht : |t| < 1 / 3) : z t = z₀ + t := by
  let g : ℝ → ℝ := fun s => z₀ + s
  obtain ⟨K, hK⟩ := costaArticleEndSpeed_lipschitz
  have hv (s : ℝ) (_ : s ∈ Ioo (-(1 / 3 : ℝ)) (1 / 3)) :
      LipschitzOnWith K (fun y : ℝ => costaArticleEndSpeed y) Set.univ := by
    exact hK.lipschitzOnWith.mono (subset_univ _)
  have hf (s : ℝ) (hs : s ∈ Ioo (-(1 / 3 : ℝ)) (1 / 3)) :
      HasDerivAt z (costaArticleEndSpeed (z s)) s ∧ z s ∈ Set.univ :=
    ⟨hz s, Set.mem_univ _⟩
  have hg (s : ℝ) (hs : s ∈ Ioo (-(1 / 3 : ℝ)) (1 / 3)) :
      HasDerivAt g (costaArticleEndSpeed (g s)) s ∧ g s ∈ Set.univ := by
    have hg' : HasDerivAt g 1 s := by
      simpa [g] using (hasDerivAt_id s).const_add z₀
    have hsabs : |s| < 1 / 3 := by
      rw [abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have htriangle : |z₀| ≤ |z₀ + s| + |s| := by
      calc
        |z₀| = |(z₀ + s) + (-s)| := by congr 1; ring
        _ ≤ |z₀ + s| + |s| := by simpa [abs_neg] using abs_add_le (z₀ + s) (-s)
    have hlarge : (3 / 2 : ℝ) ≤ |g s| := by
      dsimp [g]
      linarith [htriangle]
    have hspeed : costaArticleEndSpeed (g s) = 1 :=
      costaArticleEndSpeed_eq_one_of_three_halves_le_abs (g s) hlarge
    rw [hspeed]
    exact ⟨hg', Set.mem_univ _⟩
  have hunique := ODE_solution_unique_of_mem_Ioo
    (a := -(1 / 3 : ℝ)) (b := 1 / 3) (t₀ := 0)
    (v := fun _ : ℝ => fun y : ℝ => costaArticleEndSpeed y)
    (s := fun _ : ℝ => Set.univ) (f := z) (g := g) hv
    (by constructor <;> norm_num) hf hg (by simpa [g] using hinit)
  have ht' : t ∈ Ioo (-(1 / 3 : ℝ)) (1 / 3) := by
    rw [abs_lt] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  simpa [g] using hunique ht'

/-- The scalar vertical ODE for the actual Costa end label has a solution for
all real times from every initial height. The uniform local interval follows
from the global speed and derivative bounds, then Mathlib's continuation
theorem patches the local curves. -/
theorem costaArticleEndSpeed_exists_global_solution (z₀ : ℝ) :
    ∃ γ : ℝ → ℝ, γ 0 = z₀ ∧
      ∀ t : ℝ, HasDerivAt γ (costaArticleEndSpeed (γ t)) t := by
  let v : (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x := fun x ↦ costaArticleEndSpeed x
  have hv : CMDiff 1
      (fun x ↦ (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) := by
    have hspeed : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ costaArticleEndSpeed :=
      contMDiff_iff_contDiff.mpr costaArticleEndSpeed_contDiff
    intro x
    apply (Bundle.contMDiffAt_section x).mpr
    have he :
        (fun y ↦ (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) x
          (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)).2) =ᶠ[𝓝 x]
          (fun y ↦ costaArticleEndSpeed y) := by
      filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
      simp [v, mfld_simps]
    exact ContMDiffAt.congr_of_eventuallyEq
      ((hspeed.of_le (by norm_num : (1 : ℕ∞) ≤ ∞)).contMDiffAt) he
  obtain ⟨K, hK⟩ := costaArticleEndSpeed_lipschitz
  have hlocal (x : ℝ) : ∃ γ : ℝ → ℝ,
      γ 0 = x ∧ IsMIntegralCurveOn γ v (Ioo (-1) 1) := by
    let f : ℝ → ℝ → ℝ := fun _ y ↦ costaArticleEndSpeed y
    let t₀ : Icc (-1 : ℝ) 1 := ⟨0, by constructor <;> norm_num⟩
    have hpl : IsPicardLindelof f t₀ x 1 0 1 K := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro t ht
        simpa [f] using hK.lipschitzOnWith.mono (subset_univ (Metric.closedBall x 1))
      · intro y hy
        simpa [f] using
          (continuous_const : Continuous (fun _ : ℝ ↦ costaArticleEndSpeed y)).continuousOn
      · intro t ht y hy
        have hbound := costaArticleEndSpeed_bounds y
        change ‖costaArticleEndSpeed y‖ ≤ 1
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [hbound.1], by linarith [hbound.2]⟩
      · norm_num [t₀]
    obtain ⟨γ, hγ₀, hγ⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    have hODE (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
        HasDerivAt γ (costaArticleEndSpeed (γ t)) t := by
      have h := hγ t (Ioo_subset_Icc_self ht)
      simpa [f] using h.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    refine ⟨γ, hγ₀, ?_⟩
    intro t ht
    exact (hODE t ht).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
  obtain ⟨γ, hγ₀, hγ⟩ :=
    exists_isMIntegralCurve_of_isMIntegralCurveOn hv (by norm_num : (0 : ℝ) < 1)
      hlocal z₀
  refine ⟨γ, hγ₀, ?_⟩
  intro t
  have hF : HasFDerivAt γ
      ((1 : ℝ →L[ℝ] ℝ).smulRight (costaArticleEndSpeed (γ t))) t :=
    (hasMFDerivAt_iff_hasFDerivAt).mp (hγ t)
  have hCLM :
      (1 : ℝ →L[ℝ] ℝ).smulRight (costaArticleEndSpeed (γ t)) =
        ContinuousLinearMap.toSpanSingleton ℝ (costaArticleEndSpeed (γ t)) := by
    ext
    simp [ContinuousLinearMap.smulRight_apply]
  rw [hCLM] at hF
  exact (hasDerivAt_iff_hasFDerivAt).2 hF

end SteklovLean.Costa
