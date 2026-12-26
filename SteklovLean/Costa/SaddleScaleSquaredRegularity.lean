module

public import SteklovLean.Costa.HessianComposition
public import SteklovLean.Costa.InvariantTorusSaddleScale

@[expose] public section

/-! Smoothness of the squared physical scale at the Costa saddle.  The scale
itself is a norm and need not be differentiable at its zero; its square is the
actual squared position norm in the saddle germ. -/

noncomputable section
namespace SteklovLean.Costa

open Filter Metric
open scoped Topology ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The squared article scale lifted to the universal cover. -/
def costaInvariantSaddleScaleLiftSquared (z : ℂ) : ℝ :=
  ((costaInvariantTorusSaddleScale ∘ costaTorusProjection) z) ^ 2

/-- The Hessian bound for a scalar level pulls back through an affine chart
with the square of the chart differential. The map's second derivative
vanishes, so this estimate has no curvature correction. -/
theorem norm_iteratedFDeriv_two_affine_pullback_le
    (f : F → ℝ) (b : F) (A : E →L[ℝ] F) (x : E) (M : ℝ)
    (hf : ContDiffAt ℝ 2 f (b + A x))
    (hbound : ‖iteratedFDeriv ℝ 2 f (b + A x)‖ ≤ M) :
    ‖iteratedFDeriv ℝ 2 (fun y : E ↦ f (b + A y)) x‖ ≤ M * ‖A‖ ^ 2 := by
  let g : E → F := fun y ↦ b + A y
  let G : E → ℝ := f ∘ g
  have hg : ContDiffAt ℝ 2 g x := by
    change ContDiffAt ℝ 2 (fun y : E ↦ b + A y) x
    fun_prop
  have hG : ContDiffAt ℝ 2 G x := by
    change ContDiffAt ℝ 2 (f ∘ g) x
    exact hf.comp x hg
  have hgderiv (y : E) : fderiv ℝ g y = A := by
    have hAt : HasFDerivAt g A y := by
      change HasFDerivAt (fun z : E ↦ b + A z) A y
      simpa [g] using (A.hasFDerivAt (x := y)).const_add b
    exact hAt.fderiv
  have hgsecond (v : E) :
      fderiv ℝ (fun y : E ↦ fderiv ℝ g y v) x = 0 := by
    have hfun : (fun y : E ↦ fderiv ℝ g y v) = fun _ ↦ A v := by
      funext y
      rw [hgderiv]
    rw [hfun]
    exact (hasFDerivAt_const (𝕜 := ℝ) (A v) x).fderiv
  have hfderiv : DifferentiableAt ℝ (fderiv ℝ f) (g x) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfeval (v w : E) :
      fderiv ℝ (fun y ↦ fderiv ℝ f y (A w)) (g x) (A v) =
        iteratedFDeriv ℝ 2 f (g x) ![A v, A w] := by
    have hclm := fderiv_clm_apply hfderiv (differentiableAt_const (A w))
    have heval := congrArg (fun L : F →L[ℝ] ℝ ↦ L (A v)) hclm
    have hzero : fderiv ℝ (fun _ : F ↦ A w) (g x) = 0 :=
      (hasFDerivAt_const (𝕜 := ℝ) (A w) (g x)).fderiv
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.flip_apply] at heval
    rw [hzero] at heval
    simp only [zero_apply, map_zero, zero_add] at heval
    simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] using heval
  have hGderiv : DifferentiableAt ℝ (fderiv ℝ G) x :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hGeval (v w : E) :
      fderiv ℝ (fun y : E ↦ fderiv ℝ G y w) x v =
        fderiv ℝ (fderiv ℝ G) x v w := by
    have hclm := fderiv_clm_apply hGderiv (differentiableAt_const w)
    have heval := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hclm
    have hzero : fderiv ℝ (fun _ : E ↦ w) x = 0 :=
      (hasFDerivAt_const (𝕜 := ℝ) w x).fderiv
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.flip_apply] at heval
    rw [hzero] at heval
    simp only [zero_apply, map_zero, zero_add] at heval
    exact heval
  have hcompose (v w : E) :
    iteratedFDeriv ℝ 2 G x ![v, w] =
        iteratedFDeriv ℝ 2 f (g x) ![A v, A w] := by
    calc
      _ = fderiv ℝ (fderiv ℝ G) x v w := by
        simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using
          (iteratedFDeriv_two_apply G x ![v, w])
      _ = fderiv ℝ (fun y : E ↦ fderiv ℝ G y w) x v := (hGeval v w).symm
      _ = fderiv ℝ (fun y ↦ fderiv ℝ f y (A w)) (g x) (A v) := by
        have hchain := fderiv_hessian_slice_comp
          (f := f) (g := g) (x := x) hf hg w v
        have hzero := hgsecond w
        rw [hgderiv x, hzero] at hchain
        simp only [zero_apply, map_zero, add_zero] at hchain
        simpa only [G, Function.comp_def] using hchain
      _ = iteratedFDeriv ℝ 2 f (g x) ![A v, A w] := hfeval v w
  have hM : 0 ≤ M := le_trans (norm_nonneg _) hbound
  have hpoint (v w : E) :
      ‖iteratedFDeriv ℝ 2 G x ![v, w]‖ ≤
        (M * ‖A‖ ^ 2) * ‖v‖ * ‖w‖ := by
    rw [hcompose]
    have hprod :
        ∏ i : Fin 2, ‖(![A v, A w] : Fin 2 → F) i‖ = ‖A v‖ * ‖A w‖ := by
      simp [Fin.prod_univ_two]
    have hmult := (iteratedFDeriv ℝ 2 f (g x)).le_opNorm ![A v, A w]
    rw [hprod] at hmult
    have hv : ‖A v‖ ≤ ‖A‖ * ‖v‖ := A.le_opNorm v
    have hw : ‖A w‖ ≤ ‖A‖ * ‖w‖ := A.le_opNorm w
    have hprodBound : ‖A v‖ * ‖A w‖ ≤
        (‖A‖ * ‖v‖) * (‖A‖ * ‖w‖) :=
      mul_le_mul hv hw (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    calc
      _ ≤ ‖iteratedFDeriv ℝ 2 f (g x)‖ * (‖A v‖ * ‖A w‖) := hmult
      _ ≤ M * (‖A v‖ * ‖A w‖) :=
        mul_le_mul_of_nonneg_right hbound (by positivity)
      _ ≤ M * ((‖A‖ * ‖v‖) * (‖A‖ * ‖w‖)) :=
        mul_le_mul_of_nonneg_left hprodBound hM
      _ = (M * ‖A‖ ^ 2) * ‖v‖ * ‖w‖ := by ring
  change ‖iteratedFDeriv ℝ 2 G x‖ ≤ M * ‖A‖ ^ 2
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro m
  have hm : ![m 0, m 1] = m := by
    ext i
    fin_cases i <;> simp
  rw [← hm]
  simpa [Fin.prod_univ_two, mul_assoc] using hpoint (m 0) (m 1)

/-- At the saddle, the square of the invariant physical scale is smooth:
the exact position germ identifies it with the squared norm of the Costa
immersion, which is smooth even where the unsquared norm is not. -/
theorem costaInvariantSaddleScaleLiftSquared_contDiffAt_saddle :
    ContDiffAt ℝ ∞ costaInvariantSaddleScaleLiftSquared omega := by
  have hcover : ContDiffAt ℝ ∞ costaEuclideanCover omega :=
    contDiffAt_costaEuclideanCover omega_mem_costaRegularParameters
  have hposition : ContDiffAt ℝ ∞
      (fun z : ℂ ↦ ‖costaEuclideanCover z‖ ^ 2) omega :=
    (contDiff_norm_sq ℝ).contDiffAt.comp omega hcover
  have hscale : costaInvariantSaddleScaleLiftSquared =ᶠ[𝓝 omega]
      (fun z : ℂ ↦ ‖costaEuclideanCover z‖ ^ 2) := by
    filter_upwards [costaInvariantTorusSaddleScale_lift_eq_position_germ]
      with z hz
    apply congrArg (fun r : ℝ ↦ r ^ 2) at hz
    simpa [costaInvariantSaddleScaleLiftSquared] using hz
  exact hposition.congr_of_eventuallyEq hscale

/-- The squared physical scale is smooth on one actual source-coordinate
neighborhood of the saddle, not just at its center. On this neighborhood it
is exactly the squared norm of the Costa immersion. -/
theorem costaInvariantSaddleScaleLiftSquared_contDiffOn_saddle_ball :
    ∃ δ > 0, ContDiffOn ℝ ∞ costaInvariantSaddleScaleLiftSquared
      (Metric.ball omega δ) := by
  have hscale := costaInvariantTorusSaddleScale_lift_eq_position_germ
  obtain ⟨δscale, hδscale, hscaleBall⟩ :=
    Metric.eventually_nhds_iff_ball.mp hscale
  have hregular : ∀ᶠ z : ℂ in 𝓝 omega,
      z ∈ costaRegularParameters :=
    isOpen_costaRegularParameters.mem_nhds omega_mem_costaRegularParameters
  obtain ⟨δregular, hδregular, hregularBall⟩ :=
    Metric.eventually_nhds_iff_ball.mp hregular
  let δ : ℝ := min δscale δregular
  have hδ : 0 < δ := by dsimp [δ]; exact lt_min hδscale hδregular
  refine ⟨δ, hδ, ?_⟩
  have hopen : IsOpen (Metric.ball omega δ) := Metric.isOpen_ball
  rw [hopen.contDiffOn_iff]
  intro z hz
  have hdist : dist z omega < δ := Metric.mem_ball.mp hz
  have hdistScale : dist z omega < δscale :=
    hdist.trans_le (min_le_left _ _)
  have hdistRegular : dist z omega < δregular :=
    hdist.trans_le (min_le_right _ _)
  have hzregular : z ∈ costaRegularParameters := hregularBall z hdistRegular
  have hcover : ContDiffAt ℝ ∞ costaEuclideanCover z :=
    contDiffAt_costaEuclideanCover hzregular
  have hposition : ContDiffAt ℝ ∞
      (fun w : ℂ ↦ ‖costaEuclideanCover w‖ ^ 2) z :=
    (contDiff_norm_sq ℝ).contDiffAt.comp z hcover
  let ρ : ℝ := δscale - dist z omega
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have heq : costaInvariantSaddleScaleLiftSquared =ᶠ[𝓝 z]
      (fun w : ℂ ↦ ‖costaEuclideanCover w‖ ^ 2) := by
    filter_upwards [Metric.ball_mem_nhds z hρ] with w hw
    have hwz : dist w z < ρ := Metric.mem_ball.mp hw
    have hwomega : dist w omega < δscale := by
      calc
        dist w omega ≤ dist w z + dist z omega := dist_triangle w z omega
        _ < ρ + dist z omega := by dsimp [ρ]; linarith
        _ = δscale := by dsimp [ρ]; ring
    have hlevel := hscaleBall w hwomega
    apply congrArg (fun r : ℝ ↦ r ^ 2) at hlevel
    simpa [costaInvariantSaddleScaleLiftSquared] using hlevel
  exact hposition.congr_of_eventuallyEq heq

/-- The Hessian of the actual squared physical level is bounded on some
fixed source neighborhood of the Costa saddle. This is the compact local
input for scale-uniform tangent-normal chart estimates. -/
theorem costaInvariantSaddleScaleLiftSquared_hessian_locally_bounded :
    ∃ C > 0, ∃ δ > 0, ∀ z : ℂ, z ∈ Metric.ball omega δ →
      ‖iteratedFDeriv ℝ 2 costaInvariantSaddleScaleLiftSquared z‖ ≤ C := by
  have hHcont : ContinuousAt
      (iteratedFDeriv ℝ 2 costaInvariantSaddleScaleLiftSquared) omega :=
    costaInvariantSaddleScaleLiftSquared_contDiffAt_saddle
      |>.continuousAt_iteratedFDeriv (by norm_num)
  have hnorm : ContinuousAt
      (fun z : ℂ ↦ ‖iteratedFDeriv ℝ 2 costaInvariantSaddleScaleLiftSquared z‖)
      omega := hHcont.norm
  have hnear := hnorm.eventually
    (gt_mem_nhds (show
      ‖iteratedFDeriv ℝ 2 costaInvariantSaddleScaleLiftSquared omega‖ <
        ‖iteratedFDeriv ℝ 2 costaInvariantSaddleScaleLiftSquared omega‖ + 1 by linarith))
  obtain ⟨δ, hδ, hbound⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  refine ⟨‖iteratedFDeriv ℝ 2 costaInvariantSaddleScaleLiftSquared omega‖ + 1,
    by positivity, δ, hδ, ?_⟩
  intro z hz
  exact (hbound z hz).le

end SteklovLean.Costa
