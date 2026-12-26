module

public import SteklovLean.Costa.ExternalObliqueSchauder

@[expose] public section

/-! Uniform coefficient controls for the actual smaller GT square. The
article chart estimates live before the final spatial dilation; this module
transports the exact flattened coefficients through that dilation and keeps
its radius in the Holder constants. -/

noncomputable section
namespace SteklovLean.Costa

open Set Metric
open Filter
open scoped NNReal ContDiff Topology

def costaGTCoefficientSquare : Set CostaGTPlane :=
  closedBall 0 (1 / 32 : ℝ) ×ˢ closedBall 0 (1 / 32 : ℝ)

/-- The principal and drift coefficient estimates required on the fixed GT
square after dilation of a boundary graph. The holder constants preserve the
exact scale factors, while ellipticity and coefficient suprema are uniform. -/
def costaGTScaledFlattenedLaplacianControls
    (ρ α H : ℝ≥0) (g : ℝ → ℝ) : Prop :=
  HolderOnWith (32 * ρ ^ (α : ℝ)) α
      (costaFlattenedLaplacianA12 (costaGTScaledGraph (ρ : ℝ) g))
      costaGTCoefficientSquare ∧
  HolderOnWith (64 * ρ ^ (α : ℝ)) α
      (costaFlattenedLaplacianA22 (costaGTScaledGraph (ρ : ℝ) g))
      costaGTCoefficientSquare ∧
  HolderOnWith (ρ * H * ρ ^ (α : ℝ)) α
      (costaFlattenedLaplacianB2 (costaGTScaledGraph (ρ : ℝ) g))
      costaGTCoefficientSquare ∧
  (∀ z ∈ costaGTCoefficientSquare,
    ‖costaFlattenedLaplacianA12 (costaGTScaledGraph (ρ : ℝ) g) z‖ ≤ 1 ∧
    ‖costaFlattenedLaplacianA22 (costaGTScaledGraph (ρ : ℝ) g) z‖ ≤ 2 ∧
    ‖costaFlattenedLaplacianB2 (costaGTScaledGraph (ρ : ℝ) g) z‖ ≤ 4) ∧
  (∀ z ∈ costaGTCoefficientSquare, ∀ ξ : CostaGTPlane,
    (1 / 3 : ℝ) * (ξ.1 ^ 2 + ξ.2 ^ 2) ≤
      costaFlattenedLaplacianPrincipalForm (costaGTScaledGraph (ρ : ℝ) g) z ξ ∧
    costaFlattenedLaplacianPrincipalForm (costaGTScaledGraph (ρ : ℝ) g) z ξ ≤
      3 * (ξ.1 ^ 2 + ξ.2 ^ 2))

/-- Dilating the actual tangent-normal chart to the fixed GT square preserves
the principal ellipticity constants. The Holder constants record the exact
powers of the chart radius: `rho^alpha` for principal coefficients and
`rho^(1+alpha)` for the second-order graph drift. The pointwise controls are
uniform when `rho ≤ 1/8`. -/
theorem costaGTScaledFlattenedLaplacian_coefficients_holder
    (ρ : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8)
    (α : ℝ≥0) (g : ℝ → ℝ)
    (T : Set ℝ) (hTopen : IsOpen T)
    (hTball : closedBall 0 (1 / 32 : ℝ) ⊆ T)
    (hg : ContDiffOn ℝ ∞ g T)
    (hA12 : HolderOnWith 32 α (costaFlattenedLaplacianA12 g)
      costaGTCoefficientSquare)
    (hA22 : HolderOnWith 64 α (costaFlattenedLaplacianA22 g)
      costaGTCoefficientSquare)
    (H : ℝ≥0)
    (hB2 : HolderOnWith H α (costaFlattenedLaplacianB2 g)
      costaGTCoefficientSquare)
    (hSlope : ∀ x : ℝ, x ∈ closedBall 0 (1 / 32 : ℝ) →
      ‖deriv g x‖ ≤ 1)
    (hSecond : ∀ x : ℝ, x ∈ closedBall 0 (1 / 32 : ℝ) →
      ‖iteratedDeriv 2 g x‖ ≤ 32) :
    let G := costaGTScaledGraph ρ g
    HolderOnWith (32 * (Real.toNNReal ρ) ^ (α : ℝ)) α
      (costaFlattenedLaplacianA12 G) costaGTCoefficientSquare ∧
    HolderOnWith (64 * (Real.toNNReal ρ) ^ (α : ℝ)) α
      (costaFlattenedLaplacianA22 G) costaGTCoefficientSquare ∧
    HolderOnWith ((Real.toNNReal ρ) * H * (Real.toNNReal ρ) ^ (α : ℝ)) α
      (costaFlattenedLaplacianB2 G) costaGTCoefficientSquare ∧
    (∀ z ∈ costaGTCoefficientSquare,
      ‖costaFlattenedLaplacianA12 G z‖ ≤ 1 ∧
      ‖costaFlattenedLaplacianA22 G z‖ ≤ 2 ∧
      ‖costaFlattenedLaplacianB2 G z‖ ≤ 4) ∧
    (∀ z ∈ costaGTCoefficientSquare, ∀ ξ : CostaGTPlane,
      (1 / 3 : ℝ) * (ξ.1 ^ 2 + ξ.2 ^ 2) ≤
        costaFlattenedLaplacianPrincipalForm G z ξ ∧
      costaFlattenedLaplacianPrincipalForm G z ξ ≤
        3 * (ξ.1 ^ 2 + ξ.2 ^ 2)) := by
  dsimp only
  let Q : Set CostaGTPlane := costaGTCoefficientSquare
  let L : ℝ≥0 := Real.toNNReal ρ
  let dilate : CostaGTPlane → CostaGTPlane := fun z => ρ • z
  have hρleOne : ρ ≤ 1 := by linarith
  have hQmap : MapsTo dilate Q Q := by
    intro z hz
    rcases hz with ⟨hz₁, hz₂⟩
    have hz₁' : ‖z.1‖ ≤ (1 / 32 : ℝ) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz₁
    have hz₂' : ‖z.2‖ ≤ (1 / 32 : ℝ) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz₂
    have h₁ : ‖ρ * z.1‖ ≤ (1 / 32 : ℝ) := by
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos hρ]
      exact (mul_le_mul_of_nonneg_left hz₁' hρ.le).trans
        (by nlinarith [hρleOne])
    have h₂ : ‖ρ * z.2‖ ≤ (1 / 32 : ℝ) := by
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos hρ]
      exact (mul_le_mul_of_nonneg_left hz₂' hρ.le).trans
        (by nlinarith [hρleOne])
    refine ⟨?_, ?_⟩
    · simpa [dilate, Prod.smul_mk, Metric.mem_closedBall, dist_eq_norm] using h₁
    · simpa [dilate, Prod.smul_mk, Metric.mem_closedBall, dist_eq_norm] using h₂
  have hcoordBall (z : CostaGTPlane) (hz : z ∈ Q) :
      ρ * z.1 ∈ closedBall 0 (1 / 32 : ℝ) := by
    have hz' := hQmap hz
    have hx := hz'.1
    simpa [dilate, Prod.smul_mk] using hx
  have hdilateLip : LipschitzOnWith L dilate Q := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm, dist_eq_norm]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hρ,
      Real.coe_toNNReal _ hρ.le]
  have hdilateHolder : HolderOnWith L 1 dilate Q := hdilateLip.holderOnWith
  have hAt (z : CostaGTPlane) (hz : z ∈ Q) :
      ContDiffAt ℝ ∞ g (ρ * z.1) :=
    hg.contDiffAt (hTopen.mem_nhds (hTball (hcoordBall z hz)))
  have hfirstAt (z : CostaGTPlane) (hz : z ∈ Q) :
      DifferentiableAt ℝ g (ρ * z.1) :=
    (hAt z hz).differentiableAt (by norm_num)
  have hsecondAt (z : CostaGTPlane) (hz : z ∈ Q) :
      DifferentiableAt ℝ (deriv g) (ρ * z.1) := by
    have hd := (hAt z hz).fderiv_right (m := 1) (by norm_num)
    have hd' : DifferentiableAt ℝ (fun y : ℝ => fderiv ℝ g y (1 : ℝ)) (ρ * z.1) :=
      (hd.differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const (1 : ℝ))
    change DifferentiableAt ℝ (fun y : ℝ => fderiv ℝ g y (1 : ℝ)) (ρ * z.1)
    exact hd'
  have hsecondScale (z : CostaGTPlane) (hz : z ∈ Q) :
      iteratedDeriv 2 (costaGTScaledGraph ρ g) z.1 =
        ρ * iteratedDeriv 2 g (ρ * z.1) := by
    let U : Set ℝ := (fun t : ℝ => ρ * t) ⁻¹' T
    have hUopen : IsOpen U := hTopen.preimage (continuous_const.mul continuous_id)
    have hxU : z.1 ∈ U := by
      change ρ * z.1 ∈ T
      exact hTball (hcoordBall z hz)
    have hevent : (fun t : ℝ => deriv (costaGTScaledGraph ρ g) t) =ᶠ[𝓝 z.1]
        (fun t : ℝ => deriv g (ρ * t)) := by
      filter_upwards [hUopen.mem_nhds hxU] with t ht
      have ht' : ρ * t ∈ T := by simpa [U] using ht
      exact costaGTScaledGraph_deriv ρ t (ne_of_gt hρ) g
        ((hg.contDiffAt (hTopen.mem_nhds ht')).differentiableAt (by norm_num))
    have harg : HasDerivAt (fun t : ℝ => ρ * t) ρ z.1 := by
      simpa using (hasDerivAt_id z.1).const_mul ρ
    have hchain := (hsecondAt z hz).hasDerivAt.comp z.1 harg
    have hscaledDeriv : HasDerivAt (fun t : ℝ => deriv (costaGTScaledGraph ρ g) t)
        (deriv (deriv g) (ρ * z.1) * ρ) z.1 :=
      hchain.congr_of_eventuallyEq hevent
    calc
      iteratedDeriv 2 (costaGTScaledGraph ρ g) z.1 =
          deriv (deriv (costaGTScaledGraph ρ g)) z.1 := by
        simp [iteratedDeriv_succ']
      _ = deriv (deriv g) (ρ * z.1) * ρ := hscaledDeriv.deriv
      _ = ρ * iteratedDeriv 2 g (ρ * z.1) := by
        simp [iteratedDeriv_succ']
        ring
  have hcoeff (z : CostaGTPlane) (hz : z ∈ Q) :
      costaFlattenedLaplacianA12 (costaGTScaledGraph ρ g) z =
          costaFlattenedLaplacianA12 g (dilate z) ∧
      costaFlattenedLaplacianA22 (costaGTScaledGraph ρ g) z =
          costaFlattenedLaplacianA22 g (dilate z) ∧
      costaFlattenedLaplacianB2 (costaGTScaledGraph ρ g) z =
          ρ * costaFlattenedLaplacianB2 g (dilate z) := by
    have hfirst := costaGTScaledGraph_deriv ρ z.1 (ne_of_gt hρ) g
      (hfirstAt z hz)
    refine ⟨?_, ?_, ?_⟩
    · change -deriv (costaGTScaledGraph ρ g) z.1 = -deriv g (ρ * z.1)
      rw [hfirst]
    · change 1 + (deriv (costaGTScaledGraph ρ g) z.1) ^ 2 =
        1 + (deriv g (ρ * z.1)) ^ 2
      rw [hfirst]
    · change -iteratedDeriv 2 (costaGTScaledGraph ρ g) z.1 =
        ρ * (-iteratedDeriv 2 g (ρ * z.1))
      rw [hsecondScale z hz]
      ring
  have hA12comp : HolderOnWith (32 * L ^ (α : ℝ)) α
      (costaFlattenedLaplacianA12 g ∘ dilate) Q := by
    simpa only [mul_one] using hA12.comp hdilateHolder hQmap
  have hA22comp : HolderOnWith (64 * L ^ (α : ℝ)) α
      (costaFlattenedLaplacianA22 g ∘ dilate) Q := by
    simpa only [mul_one] using hA22.comp hdilateHolder hQmap
  have hB2comp : HolderOnWith (H * L ^ (α : ℝ)) α
      (costaFlattenedLaplacianB2 g ∘ dilate) Q := by
    simpa only [mul_one] using hB2.comp hdilateHolder hQmap
  have hρlip : LipschitzWith L (fun x : ℝ => ρ * x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    rw [show ρ * x - ρ * y = ρ * (x - y) by ring,
      abs_mul, abs_of_pos hρ, Real.coe_toNNReal _ hρ.le]
  have hρholder : HolderWith L 1 (fun x : ℝ => ρ * x) := hρlip.holderWith
  have hB2scaled : HolderOnWith (L * H * L ^ (α : ℝ)) α
      (fun z : CostaGTPlane => ρ * costaFlattenedLaplacianB2 g (dilate z)) Q := by
    have hmul := hρholder.comp_holderOnWith hB2comp
    simpa only [Function.comp_def, NNReal.coe_one, one_mul, mul_one,
      NNReal.rpow_one, mul_assoc] using hmul
  have hA12scaled : HolderOnWith (32 * L ^ (α : ℝ)) α
      (costaFlattenedLaplacianA12 (costaGTScaledGraph ρ g)) Q := by
    intro z hz w hw
    rw [(hcoeff z hz).1, (hcoeff w hw).1]
    exact hA12comp z hz w hw
  have hA22scaled : HolderOnWith (64 * L ^ (α : ℝ)) α
      (costaFlattenedLaplacianA22 (costaGTScaledGraph ρ g)) Q := by
    intro z hz w hw
    rw [(hcoeff z hz).2.1, (hcoeff w hw).2.1]
    exact hA22comp z hz w hw
  have hB2scaled' : HolderOnWith (L * H * L ^ (α : ℝ)) α
      (costaFlattenedLaplacianB2 (costaGTScaledGraph ρ g)) Q := by
    intro z hz w hw
    rw [(hcoeff z hz).2.2, (hcoeff w hw).2.2]
    exact hB2scaled z hz w hw
  have hscaledSlope (z : CostaGTPlane) (hz : z ∈ Q) :
      ‖deriv (costaGTScaledGraph ρ g) z.1‖ ≤ 1 := by
    have hs := hSlope (ρ * z.1) (hcoordBall z hz)
    rw [costaGTScaledGraph_deriv ρ z.1 (ne_of_gt hρ) g (hfirstAt z hz)]
    simpa using hs
  refine ⟨hA12scaled, hA22scaled, hB2scaled', ?_, ?_⟩
  · intro z hz
    have hfirstBound := hscaledSlope z hz
    have hsecondEq := hsecondScale z hz
    have hsecondBound : ‖iteratedDeriv 2 (costaGTScaledGraph ρ g) z.1‖ ≤ 4 := by
      rw [hsecondEq]
      have hs := hSecond (ρ * z.1) (hcoordBall z hz)
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos hρ]
      calc
        ρ * ‖iteratedDeriv 2 g (ρ * z.1)‖ ≤ ρ * 32 :=
          mul_le_mul_of_nonneg_left hs hρ.le
        _ ≤ 4 := by nlinarith [hρle]
    constructor
    · simpa [costaFlattenedLaplacianA12] using hfirstBound
    constructor
    · have hnorm : ‖1 + (deriv (costaGTScaledGraph ρ g) z.1) ^ 2‖ ≤ 2 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have habs : |deriv (costaGTScaledGraph ρ g) z.1| ≤ 1 := by
          simpa [Real.norm_eq_abs] using hfirstBound
        have hsq : |deriv (costaGTScaledGraph ρ g) z.1| ^ 2 ≤ 1 := by
          calc
            |deriv (costaGTScaledGraph ρ g) z.1| ^ 2 =
                |deriv (costaGTScaledGraph ρ g) z.1| *
                  |deriv (costaGTScaledGraph ρ g) z.1| := by ring
            _ ≤ |deriv (costaGTScaledGraph ρ g) z.1| * 1 :=
              mul_le_mul_of_nonneg_left habs (abs_nonneg _)
            _ ≤ 1 := by nlinarith [habs]
        have hsq' : (deriv (costaGTScaledGraph ρ g) z.1) ^ 2 ≤ 1 := by
          simpa only [sq_abs] using hsq
        linarith
      simpa [costaFlattenedLaplacianA22] using hnorm
    · simpa [costaFlattenedLaplacianB2, iteratedDeriv_succ'] using hsecondBound
  · intro z hz ξ
    exact costaFlattenedLaplacianPrincipalForm_uniform_elliptic
      (costaGTScaledGraph ρ g) z ξ (hscaledSlope z hz)

/-- Apply the scale transport to the actual article-coordinate Costa boundary
family. Every actual central chart has the same pre-dilation coefficient
bounds, and every GT radius at most `1/8` yields the displayed controls on
the fixed coefficient square. -/
theorem saddleRescaledSphereLevel_global_article_boundary_GT_scaled_laplacian_coefficients_holder
    (α : ℝ≥0) (hα : α ≤ 1) :
    ∃ C : ℝ≥0, 0 < C ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ y : ℂ, ‖y‖ = 1 →
        ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
          (∀ t : ℝ, radius (t + 2 * Real.pi) = radius t) ∧
          ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y) ∧
          (∀ t : ℝ,
            saddleRescaledBoundaryArticleCoordinate ε radius y
              (t + 2 * Real.pi) = saddleRescaledBoundaryArticleCoordinate ε radius y t) ∧
          (∀ t : ℝ,
            radius t ∈ Ioo (1 / 2) (3 / 2) ∧
              ε • (radius t • saddleUnitCircleDirection y t) ∈
                saddleHorizontalChart.target ∧
              ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
                saddleGraphHeight
                  (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 ∧
              (1 / 2 : ℝ) ≤
                ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ∧
              ‖deriv (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)) t‖ ≤ 2 ∧
              ‖iteratedDeriv 3 (saddleRescaledBoundaryArticleCoordinate ε radius y) t‖ ≤ (C : ℝ)) ∧
          ∀ t₀ : ℝ,
            ∃ c : CostaBoundaryProjectionFlatteningChart
                (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀,
              ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 8 →
                costaGTScaledFlattenedLaplacianControls
                  (Real.toNNReal ρ) α (32 * C + 4608) c.graphFunction := by
  obtain ⟨C, hC, ε₀, hε₀, hfamily⟩ :=
    saddleRescaledSphereLevel_global_article_boundary_flattened_laplacian_coefficients_holder
      α hα
  refine ⟨C, hC, ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  obtain ⟨radius, hradius, hperiod, hcurve, hcurvePeriod, hspec, hcharts⟩ :=
    hfamily ε hε hεsmall y hy
  refine ⟨radius, hradius, hperiod, hcurve, hcurvePeriod, hspec, ?_⟩
  intro t₀
  obtain ⟨c, hA12, hA22, hB2, _helliptic, _hoblique⟩ := hcharts t₀
  refine ⟨c, ?_⟩
  intro ρ hρ hρle
  have hspeed : (1 / 2 : ℝ) ≤
      ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀‖ :=
    (hspec t₀).2.2.2.1
  have hcurveSecond : ∀ t : ℝ,
      ‖deriv (deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)) t‖ ≤ 2 :=
    fun t ↦ (hspec t).2.2.2.2.1
  have hSlope : ∀ x : ℝ, x ∈ closedBall 0 (1 / 32 : ℝ) →
      ‖deriv c.graphFunction x‖ ≤ 1 := by
    intro x hx
    exact c.graph_deriv_norm_le_one
      (saddleRescaledBoundaryArticleCoordinate ε radius y) hcurve hcurveSecond
      t₀ hspeed x hx
  have hSecond : ∀ x : ℝ, x ∈ closedBall 0 (1 / 32 : ℝ) →
      ‖iteratedDeriv 2 c.graphFunction x‖ ≤ 32 := by
    intro x hx
    exact c.graph_iteratedDeriv_two_norm_le_32
      (saddleRescaledBoundaryArticleCoordinate ε radius y) hcurve hcurveSecond
      t₀ hspeed x hx
  have hTball : closedBall 0 (1 / 32 : ℝ) ⊆ c.parameterChart.target := by
    intro x hx
    exact c.target_uniform_radius hx
  have hscaled := costaGTScaledFlattenedLaplacian_coefficients_holder
    ρ hρ hρle α c.graphFunction c.parameterChart.target
    c.parameterChart.open_target hTball c.graph_smooth hA12 hA22
    (32 * C + 4608) hB2 hSlope hSecond
  simpa [costaGTScaledFlattenedLaplacianControls,
    Real.coe_toNNReal _ hρ.le] using hscaled

end SteklovLean.Costa


