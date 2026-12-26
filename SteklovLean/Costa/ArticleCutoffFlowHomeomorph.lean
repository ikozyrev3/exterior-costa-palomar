module

public import SteklovLean.Costa.ArticleCutoffFlowDependence

@[expose] public section

/-! Fixed-time topology of the actual Costa cutoff flow on punctured ambient
space. The proof glues the explicit meridian map to the regularized ODE flow
along their exact common invariant sphere. -/
noncomputable section
namespace SteklovLean.Costa

open Set
open scoped ContDiff Topology

/-- The ambient space with the Costa saddle removed. -/
abbrev CostaPuncturedAmbient := {x : CostaAmbient // x ≠ 0}

/-- The explicit meridian trajectories depend continuously on their nonzero
initial point. -/
theorem costaSphericalMeridianPath_continuousAt (x : CostaAmbient)
    (hx : x ≠ 0) (t : ℝ) :
    ContinuousAt (fun y : CostaAmbient ↦ costaSphericalMeridianPath y t) x := by
  change ContinuousAt
    (fun y : CostaAmbient ↦ costaAmbientCoordinates
      (costaSphericalMeridianPathCoordinates y t)) x
  apply costaAmbientCoordinates.continuous.continuousAt.comp
  have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hq : ContinuousAt (fun y : CostaAmbient ↦ Real.exp (-t / ‖y‖)) x := by
    fun_prop
  have hden : ContinuousAt (fun y : CostaAmbient ↦ costaMeridianDenominator y t) x := by
    unfold costaMeridianDenominator
    fun_prop
  have hden0 : costaMeridianDenominator x t ≠ 0 :=
    (costaMeridianDenominator_pos x hx t).ne'
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · change ContinuousAt
      (fun y : CostaAmbient ↦
        2 * ‖y‖ * Real.exp (-t / ‖y‖) * y 0 / costaMeridianDenominator y t) x
    apply ContinuousAt.div
    · fun_prop
    · exact hden
    · exact hden0
  · change ContinuousAt
      (fun y : CostaAmbient ↦
        2 * ‖y‖ * Real.exp (-t / ‖y‖) * y 1 / costaMeridianDenominator y t) x
    apply ContinuousAt.div
    · fun_prop
    · exact hden
    · exact hden0
  · change ContinuousAt
      (fun y : CostaAmbient ↦
        ‖y‖ * ((‖y‖ + y 2) - (‖y‖ - y 2) * (Real.exp (-t / ‖y‖)) ^ 2) /
          costaMeridianDenominator y t) x
    apply ContinuousAt.div
    · fun_prop
    · exact hden
    · exact hden0

/-- On the gluing sphere, the regularized flow is exactly the explicit
meridian flow. Both solve the same globally Lipschitz regularized ODE. -/
theorem costaArticleCutoffRegularizedFlow_eq_meridian_on_interface
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension) (x : CostaAmbient)
    (hx : x ≠ 0) (hboundary : ‖x‖ = 2 * ρ) (t : ℝ) :
    costaArticleCutoffRegularizedFlow ρ R hρ hgap normalExtension hF x t =
      costaSphericalMeridianPath x t := by
  let G := costaArticleCutoffFieldRegularization ρ R normalExtension
  obtain ⟨K, hK⟩ := costaArticleCutoffFieldRegularization_lipschitz
    ρ R hρ hgap normalExtension hF
  have hLip : ∀ u : ℝ, LipschitzOnWith K (fun y : CostaAmbient ↦ G y)
      (Set.univ : Set CostaAmbient) := by
    intro u
    simpa [G] using hK.lipschitzOnWith (s := Set.univ)
  let f : ℝ → CostaAmbient :=
    costaArticleCutoffRegularizedFlow ρ R hρ hgap normalExtension hF x
  let g : ℝ → CostaAmbient := costaSphericalMeridianPath x
  have hf (u : ℝ) : HasDerivAt f (G (f u)) u ∧ f u ∈ Set.univ := by
    have hderiv := costaArticleCutoffRegularizedFlow_hasDerivAt
      ρ R hρ hgap normalExtension hF x u
    exact ⟨by simpa [f, G] using hderiv, Set.mem_univ _⟩
  have hg (u : ℝ) : HasDerivAt g (G (g u)) u ∧ g u ∈ Set.univ := by
    have hglobal := costaArticleCutoffField_meridianPath_isGlobalSolution
      ρ R hρ hgap normalExtension x hx (by rw [hboundary])
    have hnormsq := costaSphericalMeridianPath_norm_sq x u hx
    have hnorm : ‖g u‖ = 2 * ρ := by
      dsimp [g]
      nlinarith [hnormsq, hboundary, norm_nonneg (costaSphericalMeridianPath x u)]
    have hfield := costaArticleCutoffFieldRegularization_eq_cutoffField
      ρ R hρ normalExtension (g u) (by rw [hnorm])
    have hderiv := hglobal.2 u
    rw [← hfield] at hderiv
    exact ⟨by simpa [g, G] using hderiv, Set.mem_univ _⟩
  have hstart : f 0 = g 0 := by
    dsimp [f, g]
    rw [costaArticleCutoffRegularizedFlow_zero ρ R hρ hgap normalExtension hF,
      costaSphericalMeridianPath_zero x hx]
  have heq := ODE_solution_unique_univ (K := K)
    (v := fun _ : ℝ ↦ fun y : CostaAmbient ↦ G y)
    (s := fun _ : ℝ ↦ (Set.univ : Set CostaAmbient))
    (f := f) (g := g) (t₀ := 0) hLip hf hg hstart
  exact congrFun heq t

/-- The actual cutoff-flow time map, viewed on the punctured ambient space. -/
def costaArticleCutoffFlowTimeMap
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension) (t : ℝ) :
    CostaPuncturedAmbient → CostaAmbient := fun x ↦
      costaArticleCutoffFlow ρ R hρ hgap normalExtension hF x.val x.property t

/-- The actual cutoff-flow time map is continuous on the punctured ambient
space. Continuity at the interface follows from exact agreement of both flow
formulas on the sphere of radius `2ρ`. -/
theorem costaArticleCutoffFlowTimeMap_continuous
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension) (t : ℝ) :
    Continuous (costaArticleCutoffFlowTimeMap ρ R hρ hgap normalExtension hF t) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let m : CostaPuncturedAmbient → CostaAmbient := fun y ↦
    costaSphericalMeridianPath y.val t
  let r : CostaPuncturedAmbient → CostaAmbient := fun y ↦
    costaArticleCutoffRegularizedFlow ρ R hρ hgap normalExtension hF y.val t
  let f : CostaPuncturedAmbient → CostaAmbient :=
    costaArticleCutoffFlowTimeMap ρ R hρ hgap normalExtension hF t
  change ContinuousAt f x
  have hm : ContinuousAt m x := by
    exact (costaSphericalMeridianPath_continuousAt x.val x.property t).comp
      continuousAt_subtype_val
  obtain ⟨L, hL⟩ := costaArticleCutoffRegularizedFlow_lipschitz
    ρ R hρ hgap normalExtension hF t
  have hr : ContinuousAt r x := by
    exact hL.continuous.continuousAt.comp continuousAt_subtype_val
  have hfx : f x = if hinner : ‖x.val‖ ≤ 2 * ρ then m x else r x := by
    simp [f, m, r, costaArticleCutoffFlowTimeMap, costaArticleCutoffFlow]
  have hmerid (ε : ℝ) (hε : 0 < ε) :
      ∃ δ > 0, ∀ y : CostaPuncturedAmbient, dist y x < δ →
        dist (m y) (m x) < ε := by
    exact (Metric.continuousAt_iff.mp hm) ε hε
  have hregular (ε : ℝ) (hε : 0 < ε) :
      ∃ δ > 0, ∀ y : CostaPuncturedAmbient, dist y x < δ →
        dist (r y) (r x) < ε := by
    exact (Metric.continuousAt_iff.mp hr) ε hε
  have hdistVal {y : CostaPuncturedAmbient} {δ : ℝ}
      (hy : dist y x < δ) : dist y.val x.val < δ := by
    simpa only [Subtype.dist_eq] using hy
  have hcloseNorm {y : CostaPuncturedAmbient} {δ : ℝ}
      (hy : dist y x < δ) :
      ‖y.val - x.val‖ < δ := by
    have := hdistVal hy
    simpa [dist_eq_norm] using this
  by_cases hlt : ‖x.val‖ < 2 * ρ
  · have hxinner : ‖x.val‖ ≤ 2 * ρ := hlt.le
    have hxbranch : f x = m x := by simp [f, m, costaArticleCutoffFlowTimeMap,
      costaArticleCutoffFlow, hxinner]
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ₀, hδ₀, hnear⟩ := hmerid ε hε
    let δ := min δ₀ ((2 * ρ - ‖x.val‖) / 2)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    refine ⟨δ, hδ, ?_⟩
    intro y hy
    have hyclose := hcloseNorm hy
    have hnormUpper : ‖y.val‖ ≤ ‖y.val - x.val‖ + ‖x.val‖ := by
      calc
        ‖y.val‖ = ‖(y.val - x.val) + x.val‖ := by congr 1; abel
        _ ≤ ‖y.val - x.val‖ + ‖x.val‖ := norm_add_le _ _
    have hyinner : ‖y.val‖ ≤ 2 * ρ := by
      dsimp [δ] at hy
      have hy0 : dist y.val x.val < δ₀ := by
        have := hdistVal hy
        exact lt_of_lt_of_le this (min_le_left _ _)
      have hyδ : ‖y.val - x.val‖ < (2 * ρ - ‖x.val‖) / 2 :=
        lt_of_lt_of_le hyclose (min_le_right _ _)
      linarith
    have hybranch : f y = m y := by
      simp [f, m, costaArticleCutoffFlowTimeMap, costaArticleCutoffFlow, hyinner]
    rw [hybranch, hxbranch]
    exact hnear y (lt_of_lt_of_le hy (min_le_left _ _))
  · by_cases hgt : 2 * ρ < ‖x.val‖
    · have hxouter : ¬ ‖x.val‖ ≤ 2 * ρ := not_le_of_gt hgt
      have hxbranch : f x = r x := by simp [f, r, costaArticleCutoffFlowTimeMap,
        costaArticleCutoffFlow, hxouter]
      apply Metric.continuousAt_iff.mpr
      intro ε hε
      obtain ⟨δ₀, hδ₀, hnear⟩ := hregular ε hε
      let δ := min δ₀ ((‖x.val‖ - 2 * ρ) / 2)
      have hδ : 0 < δ := by dsimp [δ]; positivity
      refine ⟨δ, hδ, ?_⟩
      intro y hy
      have hyclose := hcloseNorm hy
      have hnormLower : ‖x.val‖ ≤ ‖x.val - y.val‖ + ‖y.val‖ := by
        calc
          ‖x.val‖ = ‖(x.val - y.val) + y.val‖ := by congr 1; abel
          _ ≤ ‖x.val - y.val‖ + ‖y.val‖ := norm_add_le _ _
      have hyouter : 2 * ρ < ‖y.val‖ := by
        dsimp [δ] at hy
        have hyδ : ‖y.val - x.val‖ < (‖x.val‖ - 2 * ρ) / 2 :=
          lt_of_lt_of_le hyclose (min_le_right _ _)
        rw [norm_sub_rev] at hyδ
        linarith
      have hybranch : f y = r y := by
        simp [f, r, costaArticleCutoffFlowTimeMap, costaArticleCutoffFlow,
          not_le_of_gt hyouter]
      rw [hybranch, hxbranch]
      exact hnear y (lt_of_lt_of_le hy (min_le_left _ _))
    · have hboundary : ‖x.val‖ = 2 * ρ := by
        have hle : 2 * ρ ≤ ‖x.val‖ := le_of_not_gt hlt
        exact le_antisymm (le_of_not_gt hgt) hle
      have hxinner : ‖x.val‖ ≤ 2 * ρ := by rw [hboundary]
      have hxbranch : f x = m x := by simp [f, m, costaArticleCutoffFlowTimeMap,
        costaArticleCutoffFlow, hxinner]
      have hinterface : r x = m x := by
        dsimp [r, m]
        exact costaArticleCutoffRegularizedFlow_eq_meridian_on_interface
          ρ R hρ hgap normalExtension hF x.val x.property hboundary t
      apply Metric.continuousAt_iff.mpr
      intro ε hε
      obtain ⟨δm, hδm, hnearM⟩ := hmerid ε hε
      obtain ⟨δr, hδr, hnearR⟩ := hregular ε hε
      let δ := min δm δr
      have hδ : 0 < δ := by dsimp [δ]; positivity
      refine ⟨δ, hδ, ?_⟩
      intro y hy
      have hdy := hdistVal hy
      by_cases hyinner : ‖y.val‖ ≤ 2 * ρ
      · have hybranch : f y = m y := by simp [f, m, costaArticleCutoffFlowTimeMap,
          costaArticleCutoffFlow, hyinner]
        rw [hybranch, hxbranch]
        apply hnearM y
        exact lt_of_lt_of_le hy (min_le_left _ _)
      · have hybranch : f y = r y := by simp [f, r, costaArticleCutoffFlowTimeMap,
          costaArticleCutoffFlow, hyinner]
        rw [hybranch, hxbranch, ← hinterface]
        apply hnearR y
        exact lt_of_lt_of_le hy (min_le_right _ _)


/-- Extend the actual cutoff-flow time map across the Costa saddle by fixing
the origin. The explicit inner meridian flow preserves every sufficiently
small centered sphere. -/
def costaArticleCutoffFlowAmbientMap
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension) (t : ℝ) (x : CostaAmbient) :
    CostaAmbient :=
  if hx : x ≠ 0 then
    costaArticleCutoffFlow ρ R hρ hgap normalExtension hF x hx t
  else 0

/-- The origin-fixed extension of each cutoff-flow time map is continuous on
all of ambient space, including at the saddle. -/
theorem costaArticleCutoffFlowAmbientMap_continuous
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension) (t : ℝ) :
    Continuous (costaArticleCutoffFlowAmbientMap
      ρ R hρ hgap normalExtension hF t) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ≠ 0
  · let x' : CostaPuncturedAmbient := ⟨x, hx⟩
    let f : CostaAmbient → CostaAmbient :=
      costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF t
    let g : CostaPuncturedAmbient → CostaAmbient :=
      costaArticleCutoffFlowTimeMap ρ R hρ hgap normalExtension hF t
    have hg : ContinuousAt g x' :=
      (costaArticleCutoffFlowTimeMap_continuous
        ρ R hρ hgap normalExtension hF t).continuousAt
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ₀, hδ₀, hnear⟩ := (Metric.continuousAt_iff.mp hg) ε hε
    let δ := min δ₀ (‖x‖ / 2)
    have hδ : 0 < δ := by
      dsimp [δ]
      positivity
    refine ⟨δ, hδ, ?_⟩
    intro y hdy
    have hy : y ≠ 0 := by
      intro hy0
      subst y
      have hnormx : dist (0 : CostaAmbient) x = ‖x‖ := by
        simp [dist_eq_norm]
      rw [hnormx] at hdy
      have hδx : δ ≤ ‖x‖ / 2 := by
        dsimp [δ]
        exact min_le_right _ _
      linarith
    let y' : CostaPuncturedAmbient := ⟨y, hy⟩
    have hdist : dist y' x' < δ₀ := by
      rw [Subtype.dist_eq]
      exact lt_of_lt_of_le hdy (min_le_left _ _)
    have hfy : f y = g y' := by
      simp [f, g, costaArticleCutoffFlowAmbientMap,
        costaArticleCutoffFlowTimeMap, y', hy]
    have hfx : f x = g x' := by
      simp [f, g, costaArticleCutoffFlowAmbientMap,
        costaArticleCutoffFlowTimeMap, x', hx]
    change dist (f y) (f x) < ε
    rw [hfy, hfx]
    exact hnear hdist
  · have hx0 : x = 0 := by
      by_contra hne
      exact hx (by simpa using hne)
    subst x
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    let δ := min ε ρ
    have hδ : 0 < δ := by dsimp [δ]; positivity
    refine ⟨δ, hδ, ?_⟩
    intro y hdy
    by_cases hy : y = 0
    · subst y
      simpa [costaArticleCutoffFlowAmbientMap] using hε
    · have hynorm : ‖y‖ < δ := by
        simpa [dist_eq_norm] using hdy
      have hinner : ‖y‖ ≤ 2 * ρ := by
        have hδρ : δ ≤ ρ := min_le_right _ _
        linarith
      have hflow : costaArticleCutoffFlowAmbientMap
          ρ R hρ hgap normalExtension hF t y =
          costaSphericalMeridianPath y t := by
        simp [costaArticleCutoffFlowAmbientMap, hy,
          costaArticleCutoffFlow, hinner]
      have hnormsq := costaSphericalMeridianPath_norm_sq y t hy
      have hnorm : ‖costaSphericalMeridianPath y t‖ = ‖y‖ := by
        nlinarith [hnormsq, norm_nonneg (costaSphericalMeridianPath y t), norm_nonneg y]
      have hzero : costaArticleCutoffFlowAmbientMap
          ρ R hρ hgap normalExtension hF t 0 = 0 := by
        simp [costaArticleCutoffFlowAmbientMap]
      rw [hflow, hzero, dist_eq_norm, sub_zero, hnorm]
      exact lt_of_lt_of_le hynorm (min_le_left _ _)


/-- The ambient cutoff flow has a time-Lipschitz bound independent of its
initial point. This follows from the global speed bound for the article field. -/
theorem costaArticleCutoffFlowAmbientMap_time_distance_bound
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (x : CostaAmbient) (s t : ℝ),
      dist (costaArticleCutoffFlowAmbientMap
        ρ R hρ hgap normalExtension hF s x)
        (costaArticleCutoffFlowAmbientMap
          ρ R hρ hgap normalExtension hF t x) ≤ B * |s - t| := by
  obtain ⟨C, hC⟩ := costaArticleCutoffField_exists_global_bound
    ρ R hρ hgap normalExtension hF
  have hC_nonneg : 0 ≤ C := le_trans (norm_nonneg _) (hC 0)
  let B := max C 1
  have hB : 1 ≤ B := le_max_right _ _
  have hfield (y : CostaAmbient) :
      ‖costaArticleCutoffField ρ R normalExtension costaArticleEndLabel y‖ ≤ B :=
    le_trans (hC y) (le_max_left _ _)
  refine ⟨B, hB, ?_⟩
  intro x s t
  by_cases hx : x ≠ 0
  · let γ : ℝ → CostaAmbient :=
      costaArticleCutoffFlow ρ R hρ hgap normalExtension hF x hx
    let K : NNReal := ⟨B, le_trans (by norm_num : (0 : ℝ) ≤ 1) hB⟩
    have hdiff : Differentiable ℝ γ := by
      intro u
      exact (costaArticleCutoffFlow_hasDerivAt
        ρ R hρ hgap normalExtension hF x hx u).differentiableAt
    have hderivBound (u : ℝ) : ‖deriv γ u‖₊ ≤ K := by
      rw [(costaArticleCutoffFlow_hasDerivAt
        ρ R hρ hgap normalExtension hF x hx u).deriv]
      change ‖costaArticleCutoffField ρ R normalExtension
        costaArticleEndLabel (γ u)‖₊ ≤ K
      exact_mod_cast hfield (γ u)
    have hLip : LipschitzWith K γ :=
      lipschitzWith_of_nnnorm_deriv_le hdiff hderivBound
    have hdist := hLip.dist_le_mul s t
    have hdist' : dist
        (costaArticleCutoffFlow ρ R hρ hgap normalExtension hF x hx s)
        (costaArticleCutoffFlow ρ R hρ hgap normalExtension hF x hx t) ≤
          (K : ℝ) * |s - t| := by
      simpa [γ, dist_eq_norm, Real.norm_eq_abs] using hdist
    simp only [costaArticleCutoffFlowAmbientMap, dite_eq_left hx]
    change dist
      (costaArticleCutoffFlow ρ R hρ hgap normalExtension hF x hx s)
      (costaArticleCutoffFlow ρ R hρ hgap normalExtension hF x hx t) ≤
        B * |s - t|
    have hKval : (K : ℝ) = B := rfl
    rw [← hKval]
    exact hdist'
  · have hx0 : x = 0 := by
      by_contra hne
      exact hx (by simpa using hne)
    subst x
    simp [costaArticleCutoffFlowAmbientMap]
    positivity

/-- The actual ambient flow is jointly continuous in the initial point and
time. The time modulus is uniform in the initial point, while each fixed-time
slice is the homeomorphism proved above. -/
theorem costaArticleCutoffFlowAmbientHomotopy_continuous
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension) :
    Continuous (fun z : CostaAmbient × ℝ ↦
      costaArticleCutoffFlowAmbientMap
        ρ R hρ hgap normalExtension hF z.2 z.1) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let f : CostaAmbient → CostaAmbient := fun x ↦
    costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF z.2 x
  have hf : ContinuousAt f z.1 := by
    exact (costaArticleCutoffFlowAmbientMap_continuous
      ρ R hρ hgap normalExtension hF z.2).continuousAt
  obtain ⟨B, hB, htime⟩ := costaArticleCutoffFlowAmbientMap_time_distance_bound
    ρ R hρ hgap normalExtension hF
  have hBpos : 0 < B := lt_of_lt_of_le (by norm_num) hB
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ₀, hδ₀, hnear⟩ := (Metric.continuousAt_iff.mp hf) (ε / 2) (by linarith)
  let δ := min δ₀ (ε / (2 * B))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, ?_⟩
  intro w hdist
  have hprod : max (dist w.1 z.1) (dist w.2 z.2) < δ := by
    simpa [Prod.dist_eq] using hdist
  have hx : dist w.1 z.1 < δ := lt_of_le_of_lt (le_max_left _ _) hprod
  have ht : dist w.2 z.2 < δ := lt_of_le_of_lt (le_max_right _ _) hprod
  have hx₀ : dist w.1 z.1 < δ₀ := lt_of_lt_of_le hx (min_le_left _ _)
  have hspace : dist (f w.1) (f z.1) < ε / 2 := hnear hx₀
  have habs : |w.2 - z.2| < ε / (2 * B) := by
    have ht' : dist w.2 z.2 < ε / (2 * B) :=
      lt_of_lt_of_le ht (min_le_right _ _)
    simpa [dist_eq_norm, Real.norm_eq_abs] using ht'
  have htime' : dist
      (costaArticleCutoffFlowAmbientMap
        ρ R hρ hgap normalExtension hF w.2 w.1)
      (costaArticleCutoffFlowAmbientMap
        ρ R hρ hgap normalExtension hF z.2 w.1) < ε / 2 := by
    have hle := htime w.1 w.2 z.2
    have hmul := mul_lt_mul_of_pos_left habs hBpos
    have hmul' : B * |w.2 - z.2| < ε / 2 := by
      calc
        B * |w.2 - z.2| < B * (ε / (2 * B)) := hmul
        _ = ε / 2 := by field_simp [ne_of_gt hBpos]
    exact lt_of_le_of_lt hle hmul'
  change dist
      (costaArticleCutoffFlowAmbientMap
        ρ R hρ hgap normalExtension hF w.2 w.1)
      (costaArticleCutoffFlowAmbientMap
        ρ R hρ hgap normalExtension hF z.2 z.1) < ε
  calc
    _ ≤ dist
          (costaArticleCutoffFlowAmbientMap
            ρ R hρ hgap normalExtension hF w.2 w.1)
          (costaArticleCutoffFlowAmbientMap
            ρ R hρ hgap normalExtension hF z.2 w.1) +
        dist
          (costaArticleCutoffFlowAmbientMap
            ρ R hρ hgap normalExtension hF z.2 w.1)
          (costaArticleCutoffFlowAmbientMap
            ρ R hρ hgap normalExtension hF z.2 z.1) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add htime' hspace
    _ = ε := by ring

/-- A continuous family of initial points and continuous time choices produce
a continuous variable-time image under the actual ambient cutoff flow. -/
theorem costaArticleCutoffFlowAmbientMap_continuous_variable_time
    {X : Type*} [TopologicalSpace X]
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension)
    (initial : X → CostaAmbient) (time : X → ℝ)
    (hinitial : Continuous initial) (htime : Continuous time) :
    Continuous (fun x ↦ costaArticleCutoffFlowAmbientMap
      ρ R hρ hgap normalExtension hF (time x) (initial x)) := by
  exact (costaArticleCutoffFlowAmbientHomotopy_continuous
    ρ R hρ hgap normalExtension hF).comp (hinitial.prodMk htime)

end SteklovLean.Costa
