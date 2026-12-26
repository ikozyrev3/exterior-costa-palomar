module

public import SteklovLean.Costa.PositiveWeightLocalCompactness

@[expose] public section

/-! The positive-weight local `C²` limit satisfies the actual Costa Jacobi
equation when the source sequence carries the article's vanishing Jacobi
targets and exact readback. -/
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 120000
namespace SteklovLean.Costa

open Filter Metric Set InnerProductSpace Laplacian
open scoped BoundedContinuousFunction NNReal Topology Uniformity

lemma costa_laplacian_eq_hessian_trace_of_local_derivatives
    (f : ℂ → ℝ) (gradient : ℂ → CostaRescaledGradientCLM)
    (hessian : ℂ → CostaRescaledHessianCLM) (U : Set ℂ)
    (hU : IsOpen U) (x : ℂ) (hx : x ∈ U)
    (hfirst : ∀ y ∈ U, HasFDerivAt f (gradient y) y)
    (hsecond : ∀ y ∈ U, HasFDerivAt gradient (hessian y) y) :
    laplacian f x = hessian x 1 1 + hessian x Complex.I Complex.I := by
  have hgradientEq : fderiv ℝ f =ᶠ[𝓝 x] gradient := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (hfirst y hy).fderiv
  have hsecond' : HasFDerivAt (fderiv ℝ f) (hessian x) x :=
    (hsecond x hx).congr_of_eventuallyEq hgradientEq
  have hsecondValue : fderiv ℝ (fderiv ℝ f) x = hessian x := hsecond'.fderiv
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hsecondValue]

theorem costa_positive_away_limit_sources_have_local_jacobi_limit
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (hα : 0 < (α : ℝ))
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hεlim : Tendsto ε atTop (𝓝 0))
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (jacobiTarget : ∀ n, CostaPhysicalHoleHolderTarget hHM (ε n) α)
    (hjacobiNorm : Tendsto (fun n => ‖jacobiTarget n‖) atTop (𝓝 0))
    (hjacobiRead : ∀ n, costaPhysicalHoleHolderTargetToContinuous hHM
      (ε n) (hε n) α (jacobiTarget n) =
        costaWeightedHoleJacobiContinuousOperator hHM (ε n) (hε n) α (u n))
    (qLimit : CostaParameterTorus)
    (hqLimit : qLimit ≠ costaTorusProjection omega)
    (hscale : 0 < costaInvariantTorusSaddleScale qLimit) :
    ∃ a : ℂ, ∃ r c : ℝ, ∃ N : ℕ,
      costaTorusProjection a = qLimit ∧ 0 < r ∧ r ≤ 1 / 8 ∧ 0 < c ∧
      (∀ z : CostaActualLocalLiftBall a r,
        c ≤ costaArticleSaddleWeight hHM (costaTorusProjection z.val)) ∧
      ∃ hinside : ∀ n, ∀ z : CostaActualLocalLiftBall a r,
        z.val ∈ costaPhysicalHoleInteriorLift (ε (n + N)),
      ∃ limit : CostaActualLocalLiftBall a r →ᵇ CostaWeightScaleJet,
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        Tendsto (fun n => costaActualLocalJetMap hHM α
          (ε (ψ n + N)) (hε (ψ n + N)) (u (ψ n + N)) a r
          (hinside (ψ n))) atTop (𝓝 limit) ∧
        (∀ x ∈ Metric.ball a r,
          HasFDerivAt (costaActualLocalJetLimitValue a r limit)
            (costaActualLocalJetLimitGradient a r limit x) x) ∧
        (∀ x ∈ Metric.ball a r,
          HasFDerivAt (costaActualLocalJetLimitGradient a r limit)
            (costaActualLocalJetLimitHessian a r limit x) x) ∧
        (∀ x ∈ Metric.ball a r,
          laplacian (costaActualLocalJetLimitValue a r limit) x +
            costaCompactifiedPotential (costaTorusProjection x) *
              costaActualLocalJetLimitValue a r limit x = 0) := by
  obtain ⟨a, r, c, N, ha, hr, hrle, hc, hweight, hinside, limit, ψ,
      hψ, hjet, hfirstLimit, hsecondLimit⟩ :=
    costa_positive_away_limit_actual_sources_have_local_C2_limit hHM α hα
      ε hε hεlim u hu qLimit hqLimit hscale
  refine ⟨a, r, c, N, ha, hr, hrle, hc, hweight, hinside, limit, ψ,
    hψ, hjet, hfirstLimit, hsecondLimit, ?_⟩
  intro x hx
  let index : ℕ → ℕ := fun n => ψ n + N
  let K := CostaActualLocalLiftBall a r
  let embed (x : {x : ℂ // x ∈ Metric.ball a r}) : K :=
    ⟨x.val, Metric.ball_subset_closedBall x.property⟩
  let F (n : ℕ) : K →ᵇ CostaWeightScaleJet :=
    costaActualLocalJetMap hHM α (ε (index n)) (hε (index n)) (u (index n))
      a r (hinside (ψ n))
  have hFlim : Tendsto F atTop (𝓝 limit) := by
    simpa [F, index] using hjet
  have hjetUniform : TendstoUniformly (fun n z => F n z)
      (fun z => limit z) atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hFlim
  let S (n : ℕ) := costaPhysicalHoleInteriorLift (ε (index n))
  let π (n : ℕ) := costaPhysicalHoleInteriorReading (ε (index n))
  let w (n : ℕ) := costaPhysicalHoleWeight hHM (ε (index n))
  let H (n : ℕ) := scaledLocalHolderToContinuous α (w n)
    (costaPhysicalHoleWeight_pos hHM (ε (index n)) (hε (index n)))
      (u (index n)).val.2.2
  let value (n : ℕ) : ℂ → ℝ := openLiftReading (S n) (π n)
    (localWeightedHolderScalarMultiplier (w n) (u (index n)).val.1)
  let gradient (n : ℕ) : ℂ → CostaRescaledGradientCLM :=
    openLiftReading (S n) (π n) (u (index n)).val.2.1
  let hessian (n : ℕ) : ℂ → CostaRescaledHessianCLM :=
    openLiftReading (S n) (π n) (H n)
  let z (x : {x : ℂ // x ∈ Metric.ball a r}) : K := embed x
  let q (n : ℕ) (x : {x : ℂ // x ∈ Metric.ball a r}) :
      CostaPhysicalHoleCarrier (ε (index n)) :=
    π n ⟨x.val, hinside (ψ n) (embed x)⟩
  have hfield (n : ℕ) (x : {x : ℂ // x ∈ Metric.ball a r}) :
      F n (z x) =
        (value n x.val, (gradient n x.val, hessian n x.val)) := by
    change costaActualLocalJetField hHM α (ε (index n)) (hε (index n))
      (u (index n)) a r (hinside (ψ n)) (embed x) = _
    change (costaWeightedSourceValueContinuousOperator hHM (ε (index n))
        (hε (index n)) α (u (index n)) (q n x),
      ((u (index n)).val.2.1 (q n x), H n (q n x))) = _
    apply Prod.ext
    · change costaWeightedSourceValueContinuousOperator hHM (ε (index n))
        (hε (index n)) α (u (index n)) (q n x) = value n x.val
      rw [costaWeightedSourceValueContinuousOperator_apply,
        localWeightedHolderScalarMultiplier_apply, smul_eq_mul]
      exact (openLiftReading_mem (S n) (π n)
        (localWeightedHolderScalarMultiplier (w n) (u (index n)).val.1)
        ⟨x.val, hinside (ψ n) (embed x)⟩).symm
    · apply Prod.ext
      · change (u (index n)).val.2.1 (q n x) = gradient n x.val
        exact (openLiftReading_mem (S n) (π n) (u (index n)).val.2.1
          ⟨x.val, hinside (ψ n) (embed x)⟩).symm
      · change H n (q n x) = hessian n x.val
        exact (openLiftReading_mem (S n) (π n) (H n)
          ⟨x.val, hinside (ψ n) (embed x)⟩).symm
  have hvaluePoint : Tendsto (fun n => value n x) atTop
      (𝓝 (costaActualLocalJetLimitValue a r limit x)) := by
    have hpoint := hjetUniform.tendsto_at (z ⟨x, hx⟩)
    have hcomponent := (continuous_fst.tendsto (limit (z ⟨x, hx⟩))).comp hpoint
    have hseq : (fun n => value n x) = fun n => (F n (z ⟨x, hx⟩)).1 := by
      funext n
      exact congrArg Prod.fst (hfield n ⟨x, hx⟩).symm
    have hlimValue : costaActualLocalJetLimitValue a r limit x =
        (limit (z ⟨x, hx⟩)).1 := by
      simp [costaActualLocalJetLimitValue, z, embed, hx]
    rw [hseq, hlimValue]
    exact hcomponent
  have hhessianPoint : Tendsto (fun n => hessian n x) atTop
      (𝓝 (costaActualLocalJetLimitHessian a r limit x)) := by
    have hpoint := hjetUniform.tendsto_at (z ⟨x, hx⟩)
    have hcomponent := ((continuous_snd.comp continuous_snd).tendsto
      (limit (z ⟨x, hx⟩))).comp hpoint
    have hseq : (fun n => hessian n x) = fun n => (F n (z ⟨x, hx⟩)).2.2 := by
      funext n
      exact congrArg (fun j : CostaWeightScaleJet => j.2.2)
        (hfield n ⟨x, hx⟩).symm
    have hlimHessian : costaActualLocalJetLimitHessian a r limit x =
        (limit (z ⟨x, hx⟩)).2.2 := by
      simp [costaActualLocalJetLimitHessian, z, embed, hx]
    rw [hseq, hlimHessian]
    exact hcomponent
  have htraceContinuous : Continuous
      (fun H : CostaRescaledHessianCLM => H 1 1 + H Complex.I Complex.I) := by
    fun_prop
  have htracePoint : Tendsto
      (fun n => hessian n x 1 1 + hessian n x Complex.I Complex.I) atTop
      (𝓝 (costaActualLocalJetLimitHessian a r limit x 1 1 +
        costaActualLocalJetLimitHessian a r limit x Complex.I Complex.I)) := by
    have h := (htraceContinuous.tendsto (costaActualLocalJetLimitHessian a r limit x)).comp
      hhessianPoint
    change Tendsto (fun n => hessian n x 1 1 + hessian n x Complex.I Complex.I)
      atTop (𝓝 (costaActualLocalJetLimitHessian a r limit x 1 1 +
        costaActualLocalJetLimitHessian a r limit x Complex.I Complex.I)) at h
    exact h
  have hindexAtTop : Tendsto index atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro m
    filter_upwards [hψ.tendsto_atTop.eventually (eventually_ge_atTop m)] with n hn
    dsimp [index]
    omega
  have hjacobiNorm' : Tendsto (fun n => ‖jacobiTarget (index n)‖)
      atTop (𝓝 0) := hjacobiNorm.comp hindexAtTop
  let operator (n : ℕ) : ℝ :=
    costaWeightedHoleJacobiContinuousOperator hHM (ε (index n))
      (hε (index n)) α (u (index n)) (q n ⟨x, hx⟩)
  have hoperatorBound (n : ℕ) : ‖operator n‖ ≤ ‖jacobiTarget (index n)‖ / c := by
    have hnorm := (costaPhysicalHoleHolderTarget_norm_iff hHM
      (ε (index n)) (hε (index n)) α (jacobiTarget (index n))
      ‖jacobiTarget (index n)‖ (norm_nonneg _)).mp le_rfl
    have hweighted := hnorm.1 (q n ⟨x, hx⟩)
    have hread := congrArg (fun f : C(CostaPhysicalHoleCarrier (ε (index n)), ℝ) =>
      f (q n ⟨x, hx⟩)) (hjacobiRead (index n))
    rw [hread] at hweighted
    have hw : c ≤ costaPhysicalHoleWeight hHM (ε (index n))
        (q n ⟨x, hx⟩) := by
      have hz := hweight (embed ⟨x, hx⟩)
      change c ≤ costaArticleSaddleWeight hHM (costaTorusProjection x) at hz
      exact hz
    have hprod : c * ‖operator n‖ ≤ ‖jacobiTarget (index n)‖ := by
      calc
        c * ‖operator n‖ ≤
            costaPhysicalHoleWeight hHM (ε (index n)) (q n ⟨x, hx⟩) *
              ‖operator n‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg _)
        _ ≤ ‖jacobiTarget (index n)‖ := hweighted
    apply (le_div_iff₀ hc).2
    calc
      ‖operator n‖ * c = c * ‖operator n‖ := mul_comm _ _
      _ ≤ ‖jacobiTarget (index n)‖ := hprod
  have hoperatorNorm : Tendsto (fun n => ‖operator n‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => norm_nonneg (operator n)) hoperatorBound
    have hdiv := (tendsto_const_nhds : Tendsto (fun _ : ℕ => c⁻¹) atTop (𝓝 c⁻¹)).mul
      hjacobiNorm'
    simpa [div_eq_mul_inv, mul_comm] using hdiv
  have hoperator : Tendsto operator atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hoperatorNorm
  let zLift (n : ℕ) : costaPhysicalHoleInteriorLift (ε (index n)) :=
    ⟨x, hinside (ψ n) (embed ⟨x, hx⟩)⟩
  have hoperatorFormula (n : ℕ) : operator n =
      laplacian (value n) x + costaCompactifiedPotential (costaTorusProjection x) *
        value n x := by
    change costaWeightedHoleJacobiContinuousOperator hHM (ε (index n))
      (hε (index n)) α (u (index n)) (π n (zLift n)) = _
    rw [costaWeightedHoleJacobiContinuousOperator_actual hHM (ε (index n))
      (hε (index n)) α (u (index n)) (zLift n)]
  have hactualFirst (n : ℕ) (y : ℂ) (hy : y ∈ Metric.ball a r) :
      HasFDerivAt (value n) (gradient n y) y := by
    have hyinside : y ∈ S n := hinside (ψ n) (embed ⟨y, hy⟩)
    have hderiv := weightedOpenC2Graph_first_derivative α (w n)
      (costaPhysicalHoleWeight_pos hHM (ε (index n)) (hε (index n)))
      (S n) (π n) (u (index n)) ⟨y, hyinside⟩
    have hread := openLiftReading_mem (S n) (π n) (u (index n)).val.2.1
      ⟨y, hyinside⟩
    change HasFDerivAt (openLiftReading (S n) (π n)
      (localWeightedHolderScalarMultiplier (w n) (u (index n)).val.1))
      (openLiftReading (S n) (π n) (u (index n)).val.2.1 y) y
    rw [hread]
    exact hderiv
  have hactualSecond (n : ℕ) (y : ℂ) (hy : y ∈ Metric.ball a r) :
      HasFDerivAt (gradient n) (hessian n y) y := by
    have hyinside : y ∈ S n := hinside (ψ n) (embed ⟨y, hy⟩)
    have hderiv := weightedOpenC2Graph_second_derivative α (w n)
      (costaPhysicalHoleWeight_pos hHM (ε (index n)) (hε (index n)))
      (S n) (π n) (u (index n)) ⟨y, hyinside⟩
    have hread := openLiftReading_mem (S n) (π n) (H n) ⟨y, hyinside⟩
    change HasFDerivAt (openLiftReading (S n) (π n) (u (index n)).val.2.1)
      (openLiftReading (S n) (π n) (H n) y) y
    rw [hread]
    exact hderiv
  have hlapActual (n : ℕ) : laplacian (value n) x =
      hessian n x 1 1 + hessian n x Complex.I Complex.I :=
    costa_laplacian_eq_hessian_trace_of_local_derivatives (value n)
      (gradient n) (hessian n) (Metric.ball a r) isOpen_ball x hx
      (hactualFirst n) (hactualSecond n)
  have hlapLimit : laplacian (costaActualLocalJetLimitValue a r limit) x =
      costaActualLocalJetLimitHessian a r limit x 1 1 +
        costaActualLocalJetLimitHessian a r limit x Complex.I Complex.I :=
    costa_laplacian_eq_hessian_trace_of_local_derivatives
      (costaActualLocalJetLimitValue a r limit)
      (costaActualLocalJetLimitGradient a r limit)
      (costaActualLocalJetLimitHessian a r limit) (Metric.ball a r)
      isOpen_ball x hx hfirstLimit hsecondLimit
  have hresidual : Tendsto
      (fun n => laplacian (value n) x +
        costaCompactifiedPotential (costaTorusProjection x) * value n x)
      atTop (𝓝 0) := by
    have heq : (fun n => operator n) = fun n => laplacian (value n) x +
        costaCompactifiedPotential (costaTorusProjection x) * value n x := by
      funext n
      exact hoperatorFormula n
    rw [← heq]
    exact hoperator
  have hpotential : Tendsto (fun _ : ℕ => costaCompactifiedPotential
      (costaTorusProjection x)) atTop
        (𝓝 (costaCompactifiedPotential (costaTorusProjection x))) := tendsto_const_nhds
  have hproduct := hpotential.mul hvaluePoint
  have hlimitResidual : Tendsto
      (fun n => laplacian (value n) x +
        costaCompactifiedPotential (costaTorusProjection x) * value n x)
      atTop
        (𝓝 (laplacian (costaActualLocalJetLimitValue a r limit) x +
          costaCompactifiedPotential (costaTorusProjection x) *
            costaActualLocalJetLimitValue a r limit x)) := by
    have heqSeq : (fun n => laplacian (value n) x +
        costaCompactifiedPotential (costaTorusProjection x) * value n x) =
        fun n => hessian n x 1 1 + hessian n x Complex.I Complex.I +
          costaCompactifiedPotential (costaTorusProjection x) * value n x := by
      funext n
      rw [hlapActual n]
    have hsum := htracePoint.add hproduct
    rw [heqSeq, hlapLimit]
    simpa [add_assoc] using hsum
  have hzero := tendsto_nhds_unique hresidual hlimitResidual
  exact hzero.symm

/-- The local Jacobi limit retains a nonzero value when actual source values
stay nonzero at moving torus points converging to the positive-weight anchor.
The quotient-chart lift and the local uniform jet convergence identify those
moving readings with the value of the limiting field at the anchor. -/
theorem costa_positive_away_limit_sources_have_nonzero_local_jacobi_limit
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (hα : 0 < (α : ℝ))
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hεlim : Tendsto ε atTop (𝓝 0))
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (qLimit : CostaParameterTorus)
    (hqLimit : qLimit ≠ costaTorusProjection omega)
    (hscale : 0 < costaInvariantTorusSaddleScale qLimit)
    (q : ∀ n, CostaPhysicalHoleCarrier (ε n))
    (hq : Tendsto (fun n => (q n).val) atTop (𝓝 qLimit))
    (valueLower : ℝ)
    (hsourceLower : ∀ᶠ n in atTop,
      valueLower ≤ ‖costaWeightedSourceValueContinuousOperator hHM
        (ε n) (hε n) α (u n) (q n)‖)
    (jacobiTarget : ∀ n, CostaPhysicalHoleHolderTarget hHM (ε n) α)
    (hjacobiNorm : Tendsto (fun n => ‖jacobiTarget n‖) atTop (𝓝 0))
    (hjacobiRead : ∀ n, costaPhysicalHoleHolderTargetToContinuous hHM
      (ε n) (hε n) α (jacobiTarget n) =
        costaWeightedHoleJacobiContinuousOperator hHM (ε n) (hε n) α (u n)) :
    ∃ a : ℂ, ∃ r c : ℝ, ∃ N : ℕ,
      costaTorusProjection a = qLimit ∧ 0 < r ∧ r ≤ 1 / 8 ∧ 0 < c ∧
      (∀ z : CostaActualLocalLiftBall a r,
        c ≤ costaArticleSaddleWeight hHM (costaTorusProjection z.val)) ∧
      ∃ hinside : ∀ n, ∀ z : CostaActualLocalLiftBall a r,
        z.val ∈ costaPhysicalHoleInteriorLift (ε (n + N)),
      ∃ limit : CostaActualLocalLiftBall a r →ᵇ CostaWeightScaleJet,
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        Tendsto (fun n => costaActualLocalJetMap hHM α
          (ε (ψ n + N)) (hε (ψ n + N)) (u (ψ n + N)) a r
          (hinside (ψ n))) atTop (𝓝 limit) ∧
        (∀ x ∈ Metric.ball a r,
          HasFDerivAt (costaActualLocalJetLimitValue a r limit)
            (costaActualLocalJetLimitGradient a r limit x) x) ∧
        (∀ x ∈ Metric.ball a r,
          HasFDerivAt (costaActualLocalJetLimitGradient a r limit)
            (costaActualLocalJetLimitHessian a r limit x) x) ∧
        (∀ x ∈ Metric.ball a r,
          laplacian (costaActualLocalJetLimitValue a r limit) x +
            costaCompactifiedPotential (costaTorusProjection x) *
              costaActualLocalJetLimitValue a r limit x = 0) ∧
        valueLower ≤ ‖costaActualLocalJetLimitValue a r limit a‖ := by
  obtain ⟨a, r, c, N, ha, hr, hrle, hc, hweight, hinside, limit, ψ,
      hψ, hjet, hfirst, hsecond, hjacobi⟩ :=
    costa_positive_away_limit_sources_have_local_jacobi_limit hHM α hα
      ε hε hεlim u hu jacobiTarget hjacobiNorm hjacobiRead
      qLimit hqLimit hscale
  refine ⟨a, r, c, N, ha, hr, hrle, hc, hweight, hinside, limit, ψ,
    hψ, hjet, hfirst, hsecond, hjacobi, ?_⟩
  let index : ℕ → ℕ := fun n => ψ n + N
  have hindex : Tendsto index atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro m
    filter_upwards [hψ.tendsto_atTop.eventually (eventually_ge_atTop m)] with n hn
    dsimp [index]
    omega
  have hqIndex : Tendsto (fun n => (q (index n)).val) atTop (𝓝 qLimit) :=
    hq.comp hindex
  let chart := costaTorusChart qLimit
  have hchartSource : qLimit ∈ chart.source := by
    exact mem_costaTorusChart_source qLimit
  have hchartContinuous : ContinuousAt chart qLimit :=
    chart.continuousOn.continuousAt (chart.open_source.mem_nhds hchartSource)
  have hchartIndex : Tendsto (fun n => chart ((q (index n)).val))
      atTop (𝓝 (Quotient.out qLimit)) := by
    have h := hchartContinuous.tendsto.comp hqIndex
    change Tendsto (fun n => chart ((q (index n)).val)) atTop
      (𝓝 (chart qLimit)) at h
    rw [costaTorusChart_apply] at h
    exact h
  have hprojOut : costaTorusProjection a =
      costaTorusProjection (Quotient.out qLimit) := by
    calc
      costaTorusProjection a = qLimit := ha
      _ = costaTorusProjection (Quotient.out qLimit) :=
        (Quotient.out_eq qLimit).symm
  have hperiod : a - Quotient.out qLimit ∈ squareLattice :=
    QuotientAddGroup.eq_iff_sub_mem.mp hprojOut
  let period : squareLattice := ⟨a - Quotient.out qLimit, hperiod⟩
  have hout : Quotient.out qLimit + (period : ℂ) = a := by
    dsimp [period]
    ring
  let z (n : ℕ) : ℂ := chart ((q (index n)).val) + (period : ℂ)
  have hz : Tendsto z atTop (𝓝 a) := by
    have h := hchartIndex.add_const (period : ℂ)
    simpa [z, hout] using h
  let K := CostaActualLocalLiftBall a r
  let center : K := ⟨a, Metric.mem_closedBall_self hr.le⟩
  classical
  let zK (n : ℕ) : K := if hn : z n ∈ Metric.closedBall a r then
      ⟨z n, hn⟩ else center
  have hzball : ∀ᶠ n in atTop, z n ∈ Metric.ball a r :=
    hz.eventually (Metric.ball_mem_nhds a hr)
  have hzKval : ∀ᶠ n in atTop, (zK n).val = z n := by
    filter_upwards [hzball] with n hn
    have hn' : z n ∈ Metric.closedBall a r := Metric.ball_subset_closedBall hn
    simp only [zK, dite_eq_left hn']
  have hzKvalTendsto : Tendsto (fun n => (zK n).val) atTop (𝓝 a) :=
    hz.congr' (Filter.EventuallyEq.symm hzKval)
  have hzK : Tendsto zK atTop (𝓝 center) :=
    tendsto_subtype_rng.2 hzKvalTendsto
  let F (n : ℕ) : K →ᵇ CostaWeightScaleJet :=
    costaActualLocalJetMap hHM α (ε (index n)) (hε (index n)) (u (index n))
      a r (hinside (ψ n))
  have hjet' : Tendsto F atTop (𝓝 limit) := by
    simpa [F, index] using hjet
  have hjetUniform : TendstoUniformly (fun n z => F n z)
      (fun z => limit z) atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hjet'
  have hpair : Tendsto (fun n => (limit (zK n), F n (zK n))) atTop
      (𝓤 CostaWeightScaleJet) := by
    have hpair' := (tendstoUniformly_iff_tendsto.mp hjetUniform).comp
      (tendsto_id.prodMk (tendsto_top : Tendsto zK atTop ⊤))
    simpa [Function.comp_def] using hpair'
  have hdist : Tendsto (fun n => dist (limit (zK n)) (F n (zK n)))
      atTop (𝓝 0) :=
    (tendsto_uniformity_iff_dist_tendsto_zero
      (f := fun n => (limit (zK n), F n (zK n)))).mp hpair
  have hlimitEval : Tendsto (fun n => limit (zK n)) atTop (𝓝 (limit center)) :=
    (limit.continuous.tendsto center).comp hzK
  have hfieldEval : Tendsto (fun n => F n (zK n)) atTop (𝓝 (limit center)) :=
    hlimitEval.congr_dist hdist
  have hfieldValue : Tendsto (fun n => (F n (zK n)).1) atTop
      (𝓝 (limit center).1) := (continuous_fst.tendsto _).comp hfieldEval
  have hchartMem : ∀ᶠ n in atTop, (q (index n)).val ∈ chart.source :=
    hqIndex.eventually (chart.open_source.mem_nhds hchartSource)
  have hprojection : ∀ᶠ n in atTop,
      costaTorusProjection (z n) = (q (index n)).val := by
    filter_upwards [hchartMem] with n hn
    dsimp [z]
    rw [costaTorusProjection_add_period]
    have hright := chart.left_inv hn
    change costaTorusProjection (chart ((q (index n)).val)) = _
    rw [← costaTorusChart_symm qLimit]
    exact hright
  have hsourceIndex : ∀ᶠ n in atTop,
      valueLower ≤ ‖costaWeightedSourceValueContinuousOperator hHM
        (ε (index n)) (hε (index n)) α (u (index n)) (q (index n))‖ := by
    obtain ⟨m, hm⟩ := Filter.eventually_atTop.1 hsourceLower
    filter_upwards [hindex.eventually (eventually_ge_atTop m)] with n hn
    exact hm (index n) hn
  have hfieldFormula : ∀ᶠ n in atTop,
      (F n (zK n)).1 = costaWeightedSourceValueContinuousOperator hHM
        (ε (index n)) (hε (index n)) α (u (index n)) (q (index n)) := by
    filter_upwards [hzball, hzKval, hprojection, hchartMem] with n hnball hnval hnproj hnchart
    have hread : costaPhysicalHoleInteriorReading (ε (index n))
        ⟨(zK n).val, hinside (ψ n) (zK n)⟩ = q (index n) := by
      apply Subtype.ext
      change costaTorusProjection (zK n).val = (q (index n)).val
      rw [hnval]
      exact hnproj
    change (costaActualLocalJetField hHM α (ε (index n)) (hε (index n))
      (u (index n)) a r (hinside (ψ n)) (zK n)).1 = _
    simp only [costaActualLocalJetField]
    rw [hread]
  have hnormValue : Tendsto (fun n => ‖(F n (zK n)).1‖) atTop
      (𝓝 ‖(limit center).1‖) := (continuous_norm.tendsto _).comp hfieldValue
  have hsourceLowerLimit : valueLower ≤ ‖(limit center).1‖ := by
    by_contra hnot
    have hupper : ‖(limit center).1‖ < valueLower := lt_of_not_ge hnot
    have heventUpper := hnormValue.eventually (Iio_mem_nhds hupper)
    have heventLower : ∀ᶠ n in atTop, valueLower ≤ ‖(F n (zK n)).1‖ := by
      filter_upwards [hsourceIndex, hfieldFormula] with n hsource hformula
      rw [hformula]
      exact hsource
    obtain ⟨n, hnLower, hnUpper⟩ := (heventLower.and heventUpper).exists
    linarith
  have hcenterValue : costaActualLocalJetLimitValue a r limit a =
      (limit center).1 := by
    simp [costaActualLocalJetLimitValue, center, Metric.mem_ball_self hr]
  simpa [hcenterValue] using hsourceLowerLimit

end SteklovLean.Costa
