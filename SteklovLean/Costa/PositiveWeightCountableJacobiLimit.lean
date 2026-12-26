module

public import SteklovLean.Costa.EquivariantWeightedHoleSpaces
public import SteklovLean.Costa.PhysicalHoleLiftSymmetry
public import SteklovLean.Costa.PositiveWeightCountableLocalDiagonal
public import SteklovLean.Costa.PositiveWeightLocalJacobiLimit

@[expose] public section

/-! Passage of the actual Jacobi equation through a prescribed convergent
local jet subsequence. This lets the countable regular-locus diagonal retain
the equation, rather than extracting unrelated local subsequences. -/
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 100000

namespace SteklovLean.Costa

open Filter Metric Set InnerProductSpace Laplacian
open scoped BoundedContinuousFunction NNReal Topology Uniformity Manifold ContDiff

attribute [local instance] weightedRobinSourceNormedAddCommGroup
  weightedRobinSourceNormedSpace weightedRobinSourceCompleteSpace


lemma costaWeightedSourceValueContinuousOperator_norm_le_weight
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℝ) (hε : 0 < ε)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (hu : ‖u‖ ≤ 1)
    (q : CostaPhysicalHoleCarrier ε) :
    ‖costaWeightedSourceValueContinuousOperator hHM ε hε α u q‖ ≤
      costaPhysicalHoleWeight hHM ε q := by
  have hgraph := (weightedOpenC2Graph_norm_iff α (costaPhysicalHoleWeight hHM ε)
    (costaPhysicalHoleWeight_pos hHM ε hε)
    (costaPhysicalHoleInteriorLift ε) (costaPhysicalHoleInteriorReading ε)
    u 1 (by norm_num)).1 hu
  have hwpos := costaPhysicalHoleWeight_pos hHM ε hε q
  have hcoord : ‖u.val.1 q‖ ≤ 1 := hgraph.1 q
  rw [costaWeightedSourceValueContinuousOperator_apply,
    localWeightedHolderScalarMultiplier_apply, smul_eq_mul, norm_mul,
    Real.norm_of_nonneg hwpos.le]
  calc
    costaPhysicalHoleWeight hHM ε q * ‖u.val.1 q‖ ≤
        costaPhysicalHoleWeight hHM ε q * 1 :=
          mul_le_mul_of_nonneg_left hcoord hwpos.le
    _ = costaPhysicalHoleWeight hHM ε q := by ring

/-- The actual value-gradient-Hessian reading of one Costa source is invariant
under translating its covering-plane point by a square-lattice period. The
translated chart may be different; equality follows because both points read
the same quotient-carrier point, so all three source components agree there. -/
theorem costa_actual_local_jet_field_add_period
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℝ) (hε : 0 < ε)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (a b : ℂ) (r s : ℝ) (l : squareLattice)
    (insideA : ∀ z : CostaActualLocalLiftBall a r,
      z.val ∈ costaPhysicalHoleInteriorLift ε)
    (insideB : ∀ z : CostaActualLocalLiftBall b s,
      z.val ∈ costaPhysicalHoleInteriorLift ε)
    (z : ℂ) (hzA : z ∈ Metric.closedBall a r)
    (hzB : z + l ∈ Metric.closedBall b s) :
    costaActualLocalJetField hHM α ε hε u a r insideA ⟨z, hzA⟩ =
      costaActualLocalJetField hHM α ε hε u b s insideB ⟨z + l, hzB⟩ := by
  let qA : CostaPhysicalHoleCarrier ε :=
    costaPhysicalHoleInteriorReading ε ⟨z, insideA ⟨z, hzA⟩⟩
  let qB : CostaPhysicalHoleCarrier ε :=
    costaPhysicalHoleInteriorReading ε ⟨z + l, insideB ⟨z + l, hzB⟩⟩
  have hq : qB = qA := by
    apply Subtype.ext
    exact costaTorusProjection_add_period z l
  change (costaWeightedSourceValueContinuousOperator hHM ε hε α u qA,
      (u.val.2.1 qA, scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
        (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 qA)) =
    (costaWeightedSourceValueContinuousOperator hHM ε hε α u qB,
      (u.val.2.1 qB, scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
        (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 qB))
  rw [hq]

/-- A fixed-ball actual jet limit solves the compactified Costa Jacobi equation
when the article Jacobi targets vanish along that same jet-convergent
subsequence. -/
theorem costa_actual_local_jet_limit_jacobi_of_target_decay
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (a : ℂ) (r c : ℝ) (hr : 0 < r) (hc : 0 < c)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (index : ℕ → ℕ) (hindex : Tendsto index atTop atTop)
    (inside : ∀ n, ∀ z : CostaActualLocalLiftBall a r,
      z.val ∈ costaPhysicalHoleInteriorLift (ε (index n)))
    (hweight : ∀ z : CostaActualLocalLiftBall a r,
      c ≤ costaArticleSaddleWeight hHM (costaTorusProjection z.val))
    (limit : CostaActualLocalLiftBall a r →ᵇ CostaWeightScaleJet)
    (hjet : Tendsto (fun n => costaActualLocalJetMap hHM α
      (ε (index n)) (hε (index n)) (u (index n)) a r (inside n))
        atTop (𝓝 limit))
    (hfirst : ∀ x, x ∈ Metric.ball a r →
      HasFDerivAt (costaActualLocalJetLimitValue a r limit)
        (costaActualLocalJetLimitGradient a r limit x) x)
    (hsecond : ∀ x, x ∈ Metric.ball a r →
      HasFDerivAt (costaActualLocalJetLimitGradient a r limit)
        (costaActualLocalJetLimitHessian a r limit x) x)
    (jacobiTarget : ∀ n, CostaPhysicalHoleHolderTarget hHM (ε n) α)
    (hjacobiNorm : Tendsto (fun n => ‖jacobiTarget n‖) atTop (𝓝 0))
    (hjacobiRead : ∀ n, costaPhysicalHoleHolderTargetToContinuous hHM
      (ε n) (hε n) α (jacobiTarget n) =
        costaWeightedHoleJacobiContinuousOperator hHM (ε n) (hε n) α (u n))
    (x : ℂ) (hx : x ∈ Metric.ball a r) :
    laplacian (costaActualLocalJetLimitValue a r limit) x +
      costaCompactifiedPotential (costaTorusProjection x) *
        costaActualLocalJetLimitValue a r limit x = 0 := by
  let K := CostaActualLocalLiftBall a r
  have hclosed : IsCompact (Metric.closedBall a r) := isCompact_closedBall _ _
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hclosed
  let embed (x : {x : ℂ // x ∈ Metric.ball a r}) : K :=
    ⟨x.val, Metric.ball_subset_closedBall x.property⟩
  let F (n : ℕ) : K →ᵇ CostaWeightScaleJet :=
    costaActualLocalJetMap hHM α (ε (index n)) (hε (index n)) (u (index n))
      a r (inside n)
  have hFlim : Tendsto F atTop (𝓝 limit) := by
    simpa [F] using hjet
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
  let q (n : ℕ) (x : {x : ℂ // x ∈ Metric.ball a r}) :
      CostaPhysicalHoleCarrier (ε (index n)) :=
    π n ⟨x.val, inside n (embed x)⟩
  have hfield (n : ℕ) (x : {x : ℂ // x ∈ Metric.ball a r}) :
      F n (embed x) = (value n x.val, (gradient n x.val, hessian n x.val)) := by
    change costaActualLocalJetField hHM α (ε (index n)) (hε (index n))
      (u (index n)) a r (inside n) (embed x) = _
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
        ⟨x.val, inside n (embed x)⟩).symm
    · apply Prod.ext
      · change (u (index n)).val.2.1 (q n x) = gradient n x.val
        exact (openLiftReading_mem (S n) (π n) (u (index n)).val.2.1
          ⟨x.val, inside n (embed x)⟩).symm
      · change H n (q n x) = hessian n x.val
        exact (openLiftReading_mem (S n) (π n) (H n)
          ⟨x.val, inside n (embed x)⟩).symm
  have hvaluePoint : Tendsto (fun n => value n x) atTop
      (𝓝 (costaActualLocalJetLimitValue a r limit x)) := by
    have hpoint := hjetUniform.tendsto_at (embed ⟨x, hx⟩)
    have hcomponent := (continuous_fst.tendsto
      (limit (embed ⟨x, hx⟩))).comp hpoint
    have hseq : (fun n => value n x) = fun n => (F n (embed ⟨x, hx⟩)).1 := by
      funext n
      exact congrArg Prod.fst (hfield n ⟨x, hx⟩).symm
    have hlimValue : costaActualLocalJetLimitValue a r limit x =
        (limit (embed ⟨x, hx⟩)).1 := by
      simp [costaActualLocalJetLimitValue, embed, hx]
    rw [hseq, hlimValue]
    exact hcomponent
  have hhessianPoint : Tendsto (fun n => hessian n x) atTop
      (𝓝 (costaActualLocalJetLimitHessian a r limit x)) := by
    have hpoint := hjetUniform.tendsto_at (embed ⟨x, hx⟩)
    have hcomponent := ((continuous_snd.comp continuous_snd).tendsto
      (limit (embed ⟨x, hx⟩))).comp hpoint
    have hseq : (fun n => hessian n x) = fun n => (F n (embed ⟨x, hx⟩)).2.2 := by
      funext n
      exact congrArg (fun j : CostaWeightScaleJet => j.2.2)
        (hfield n ⟨x, hx⟩).symm
    have hlimHessian : costaActualLocalJetLimitHessian a r limit x =
        (limit (embed ⟨x, hx⟩)).2.2 := by
      simp [costaActualLocalJetLimitHessian, embed, hx]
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
  have hjacobiNorm' : Tendsto (fun n => ‖jacobiTarget (index n)‖)
      atTop (𝓝 0) := hjacobiNorm.comp hindex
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
        c * ‖operator n‖ ≤ costaPhysicalHoleWeight hHM (ε (index n))
            (q n ⟨x, hx⟩) * ‖operator n‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg _)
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
    ⟨x, inside n (embed ⟨x, hx⟩)⟩
  have hoperatorFormula (n : ℕ) : operator n =
      laplacian (value n) x + costaCompactifiedPotential (costaTorusProjection x) *
        value n x := by
    change costaWeightedHoleJacobiContinuousOperator hHM (ε (index n))
      (hε (index n)) α (u (index n)) (π n (zLift n)) = _
    rw [costaWeightedHoleJacobiContinuousOperator_actual hHM (ε (index n))
      (hε (index n)) α (u (index n)) (zLift n)]
  have hactualFirst (n : ℕ) (y : ℂ) (hy : y ∈ Metric.ball a r) :
      HasFDerivAt (value n) (gradient n y) y := by
    have hyinside : y ∈ S n := inside n (embed ⟨y, hy⟩)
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
    have hyinside : y ∈ S n := inside n (embed ⟨y, hy⟩)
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
      isOpen_ball x hx hfirst hsecond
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
  exact tendsto_nhds_unique hresidual hlimitResidual |>.symm

/-- Each chart limit from the same countable diagonal solves the true
compactified Jacobi equation when the article targets vanish. A chart-specific
finite shift discards precisely the terms before that chart lies in the
physical-hole interior; the remaining subsequence is still the common global
diagonal subsequence. -/
theorem costa_actual_saddle_away_diagonal_chart_jacobi
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u)
    (jacobiTarget : ∀ n, CostaPhysicalHoleHolderTarget hHM (ε n) α)
    (hjacobiNorm : Tendsto (fun n => ‖jacobiTarget n‖) atTop (𝓝 0))
    (hjacobiRead : ∀ n, costaPhysicalHoleHolderTargetToContinuous hHM
      (ε n) (hε n) α (jacobiTarget n) =
        costaWeightedHoleJacobiContinuousOperator hHM (ε n) (hε n) α (u n))
    (i : ℕ) (x : ℂ) (hx : x ∈ Metric.ball (D.center i) (D.radius i)) :
    laplacian (costaActualLocalJetLimitValue (D.center i) (D.radius i) (D.limit i)) x +
      costaCompactifiedPotential (costaTorusProjection x) *
        costaActualLocalJetLimitValue (D.center i) (D.radius i) (D.limit i) x = 0 := by
  have hsubsequenceAtTop : Tendsto D.subsequence atTop atTop :=
    D.subsequence_strictMono.tendsto_atTop
  have hthreshold : ∀ᶠ n in atTop, D.threshold i ≤ D.subsequence n :=
    hsubsequenceAtTop.eventually (eventually_ge_atTop (D.threshold i))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hthreshold
  let shift : ℕ → ℕ := fun n => n + N
  let index : ℕ → ℕ := fun n => D.subsequence (shift n)
  have hshift : Tendsto shift atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop m] with n hn
    dsimp [shift]
    omega
  have hindex : Tendsto index atTop atTop := hsubsequenceAtTop.comp hshift
  have hinside (n : ℕ) (z : CostaActualLocalLiftBall (D.center i) (D.radius i)) :
      z.val ∈ costaPhysicalHoleInteriorLift (ε (index n)) :=
    D.inside i (index n) (hN (shift n) (by dsimp [shift]; omega)) z
  have hfields : Tendsto (fun n => D.fields i (index n)) atTop (𝓝 (D.limit i)) := by
    simpa [index, shift, Function.comp_def] using (D.fields_tendsto i).comp hshift
  have hjet : Tendsto (fun n => costaActualLocalJetMap hHM α
      (ε (index n)) (hε (index n)) (u (index n)) (D.center i) (D.radius i)
      (hinside n)) atTop (𝓝 (D.limit i)) := by
    apply hfields.congr'
    exact Filter.Eventually.of_forall (fun n =>
      D.fields_actual i (index n) (hN (shift n) (by dsimp [shift]; omega)))
  exact costa_actual_local_jet_limit_jacobi_of_target_decay hHM α
    (D.center i) (D.radius i) (D.weightFloor i)
    (D.chartSpec i).1 (D.weightSpec i).1 ε hε u index hindex hinside
    (D.weightSpec i).2 (D.limit i) hjet
    (D.value_hasFDerivAt_gradient i) (D.gradient_hasFDerivAt_hessian i)
    jacobiTarget hjacobiNorm hjacobiRead x hx

/-- The local chart Jacobi equations glue to one global C² Jacobi field on the
entire regular covering-plane locus. This is an interior regular-locus result;
the deleted saddle still requires a separate removability argument. -/
theorem costa_actual_saddle_away_diagonal_global_jacobi
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u)
    (jacobiTarget : ∀ n, CostaPhysicalHoleHolderTarget hHM (ε n) α)
    (hjacobiNorm : Tendsto (fun n => ‖jacobiTarget n‖) atTop (𝓝 0))
    (hjacobiRead : ∀ n, costaPhysicalHoleHolderTargetToContinuous hHM
      (ε n) (hε n) α (jacobiTarget n) =
        costaWeightedHoleJacobiContinuousOperator hHM (ε n) (hε n) α (u n))
    (z : ℂ) (hz : z ∈ costaSaddleAwayLiftDomain) :
    laplacian (costaActualSaddleAwayLimitValue D) z +
      costaCompactifiedPotential (costaTorusProjection z) *
        costaActualSaddleAwayLimitValue D z = 0 := by
  obtain ⟨i, hi⟩ := D.cover z hz
  have hlocal := costa_actual_saddle_away_diagonal_chart_jacobi
    hHM α ε hε u D jacobiTarget hjacobiNorm hjacobiRead i z hi
  have hglobalLap := costa_laplacian_eq_hessian_trace_of_local_derivatives
    (costaActualSaddleAwayLimitValue D) (costaActualSaddleAwayLimitGradient D)
    (costaActualSaddleAwayLimitHessian D) costaSaddleAwayLiftDomain
    costaSaddleAwayLiftDomain_isOpen z hz
    (fun y hy => (costaActualSaddleAwayLimitJet_has_derivatives D y hy).1)
    (fun y hy => (costaActualSaddleAwayLimitJet_has_derivatives D y hy).2)
  have hlocalLap := costa_laplacian_eq_hessian_trace_of_local_derivatives
    (costaActualLocalJetLimitValue (D.center i) (D.radius i) (D.limit i))
    (costaActualLocalJetLimitGradient (D.center i) (D.radius i) (D.limit i))
    (costaActualLocalJetLimitHessian (D.center i) (D.radius i) (D.limit i))
    (Metric.ball (D.center i) (D.radius i)) isOpen_ball z hi
    (D.value_hasFDerivAt_gradient i) (D.gradient_hasFDerivAt_hessian i)
  have hjetAt := costaActualSaddleAwayLimitJet_eq_chart D i z hi
  have hvalueEq : costaActualSaddleAwayLimitValue D z =
      costaActualLocalJetLimitValue (D.center i) (D.radius i) (D.limit i) z := by
    simpa [costaActualSaddleAwayLimitValue, costaActualLocalJetLimitValue, hi] using
      congrArg Prod.fst hjetAt
  have hhessianEq : costaActualSaddleAwayLimitHessian D z =
      costaActualLocalJetLimitHessian (D.center i) (D.radius i) (D.limit i) z := by
    simpa [costaActualSaddleAwayLimitHessian,
      costaActualLocalJetLimitHessian, hi] using
        congrArg (fun j : CostaWeightScaleJet => j.2.2) hjetAt
  calc
    laplacian (costaActualSaddleAwayLimitValue D) z +
        costaCompactifiedPotential (costaTorusProjection z) *
          costaActualSaddleAwayLimitValue D z =
      (costaActualSaddleAwayLimitHessian D z 1 1 +
        costaActualSaddleAwayLimitHessian D z Complex.I Complex.I) +
        costaCompactifiedPotential (costaTorusProjection z) *
          costaActualSaddleAwayLimitValue D z := by rw [hglobalLap]
    _ = (costaActualLocalJetLimitHessian (D.center i) (D.radius i) (D.limit i) z 1 1 +
        costaActualLocalJetLimitHessian (D.center i) (D.radius i) (D.limit i) z Complex.I Complex.I) +
        costaCompactifiedPotential (costaTorusProjection z) *
          costaActualLocalJetLimitValue (D.center i) (D.radius i) (D.limit i) z := by
            rw [hhessianEq, hvalueEq]
    _ = laplacian (costaActualLocalJetLimitValue (D.center i) (D.radius i) (D.limit i)) z +
        costaCompactifiedPotential (costaTorusProjection z) *
          costaActualLocalJetLimitValue (D.center i) (D.radius i) (D.limit i) z := by
            rw [← hlocalLap]
    _ = 0 := hlocal

/-- The globally patched two-jet is periodic under the full square lattice.
For each translated pair of points, the chart limits agree because the actual
weighted sources read the same value, gradient, and Hessian at the same torus
point along the common diagonal subsequence. -/
theorem costa_actual_saddle_away_diagonal_global_jet_add_period
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u)
    (z : ℂ) (hz : z ∈ costaSaddleAwayLiftDomain) (l : squareLattice) :
    costaActualSaddleAwayLimitJet D (z + l) =
      costaActualSaddleAwayLimitJet D z := by
  obtain ⟨i, hzi⟩ := D.cover z hz
  have hz' : z + l ∈ costaSaddleAwayLiftDomain := by
    change costaTorusProjection (z + l) ≠ costaTorusProjection omega
    rw [costaTorusProjection_add_period]
    exact hz
  obtain ⟨j, hzj⟩ := D.cover (z + l) hz'
  let zi : CostaActualLocalLiftBall (D.center i) (D.radius i) :=
    ⟨z, Metric.ball_subset_closedBall hzi⟩
  let zj : CostaActualLocalLiftBall (D.center j) (D.radius j) :=
    ⟨z + l, Metric.ball_subset_closedBall hzj⟩
  have hsubsequenceAtTop : Tendsto D.subsequence atTop atTop :=
    D.subsequence_strictMono.tendsto_atTop
  have htaili : ∀ᶠ n in atTop, D.threshold i ≤ D.subsequence n :=
    hsubsequenceAtTop.eventually (eventually_ge_atTop (D.threshold i))
  have htailj : ∀ᶠ n in atTop, D.threshold j ≤ D.subsequence n :=
    hsubsequenceAtTop.eventually (eventually_ge_atTop (D.threshold j))
  let fi : ℕ → CostaWeightScaleJet := fun n => D.fields i (D.subsequence n) zi
  let fj : ℕ → CostaWeightScaleJet := fun n => D.fields j (D.subsequence n) zj
  have hsame : fi =ᶠ[atTop] fj := by
    filter_upwards [htaili, htailj] with n hni hnj
    dsimp [fi, fj]
    rw [D.fields_actual i (D.subsequence n) hni,
      D.fields_actual j (D.subsequence n) hnj]
    change costaActualLocalJetField hHM α (ε (D.subsequence n))
        (hε (D.subsequence n)) (u (D.subsequence n)) (D.center i) (D.radius i)
        (D.inside i (D.subsequence n) hni) zi =
      costaActualLocalJetField hHM α (ε (D.subsequence n))
        (hε (D.subsequence n)) (u (D.subsequence n)) (D.center j) (D.radius j)
        (D.inside j (D.subsequence n) hnj) zj
    exact costa_actual_local_jet_field_add_period hHM α (ε (D.subsequence n))
      (hε (D.subsequence n)) (u (D.subsequence n)) (D.center i) (D.center j)
      (D.radius i) (D.radius j) l (D.inside i (D.subsequence n) hni)
      (D.inside j (D.subsequence n) hnj) z zi.property zj.property
  have hfi : Tendsto fi atTop (𝓝 (D.limit i zi)) := by
    simpa [fi, Function.comp_def] using
      ((continuous_eval_const zi).continuousAt.tendsto.comp (D.fields_tendsto i))
  have hfj : Tendsto fj atTop (𝓝 (D.limit j zj)) := by
    simpa [fj, Function.comp_def] using
      ((continuous_eval_const zj).continuousAt.tendsto.comp (D.fields_tendsto j))
  have hlimit : D.limit i zi = D.limit j zj :=
    tendsto_nhds_unique (hfi.congr' hsame) hfj
  rw [costaActualSaddleAwayLimitJet_eq_chart D j (z + l) hzj,
    costaActualSaddleAwayLimitJet_eq_chart D i z hzi]
  exact hlimit.symm


/-- At every point of the regular locus the patched limiting value is bounded
by the actual article weight at that point. In particular the bound tends to
zero at the deleted saddle, giving a canonical continuous value there. -/
theorem costa_actual_saddle_away_diagonal_global_value_le_weight
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u)
    (z : ℂ) (hz : z ∈ costaSaddleAwayLiftDomain) :
    ‖costaActualSaddleAwayLimitValue D z‖ ≤
      costaArticleSaddleWeight hHM (costaTorusProjection z) := by
  obtain ⟨i, hi⟩ := D.cover z hz
  let K := CostaActualLocalLiftBall (D.center i) (D.radius i)
  have hclosed : IsCompact (Metric.closedBall (D.center i) (D.radius i)) :=
    isCompact_closedBall _ _
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hclosed
  let zi : K := ⟨z, Metric.ball_subset_closedBall hi⟩
  have hsubsequenceAtTop : Tendsto D.subsequence atTop atTop :=
    D.subsequence_strictMono.tendsto_atTop
  have hthreshold : ∀ᶠ n in atTop, D.threshold i ≤ D.subsequence n :=
    hsubsequenceAtTop.eventually (eventually_ge_atTop (D.threshold i))
  have hvalueBound : ∀ᶠ n in atTop,
      ‖(D.fields i (D.subsequence n) zi).1‖ ≤
        costaArticleSaddleWeight hHM (costaTorusProjection z) := by
    filter_upwards [hthreshold] with n hn
    rw [D.fields_actual i (D.subsequence n) hn]
    let q : CostaPhysicalHoleCarrier (ε (D.subsequence n)) :=
      costaPhysicalHoleInteriorReading (ε (D.subsequence n))
        ⟨z, D.inside i (D.subsequence n) hn zi⟩
    have hactual := costaWeightedSourceValueContinuousOperator_norm_le_weight hHM α
      (ε (D.subsequence n)) (hε (D.subsequence n)) (u (D.subsequence n))
      (hu (D.subsequence n)) q
    change ‖(costaActualLocalJetField hHM α (ε (D.subsequence n))
      (hε (D.subsequence n)) (u (D.subsequence n)) (D.center i) (D.radius i)
      (D.inside i (D.subsequence n) hn) zi).1‖ ≤ _
    dsimp [costaActualLocalJetField]
    change ‖costaWeightedSourceValueContinuousOperator hHM (ε (D.subsequence n))
      (hε (D.subsequence n)) α (u (D.subsequence n)) q‖ ≤ _ at hactual
    simpa [costaPhysicalHoleWeight, q, costaPhysicalHoleInteriorReading] using hactual
  have hpoint : Tendsto (fun n => D.fields i (D.subsequence n) zi)
      atTop (𝓝 (D.limit i zi)) := by
    simpa [Function.comp_def] using
      ((continuous_eval_const zi).continuousAt.tendsto.comp (D.fields_tendsto i))
  have hvalue : Tendsto (fun n => (D.fields i (D.subsequence n) zi).1)
      atTop (𝓝 ((D.limit i zi).1)) := by
    exact (continuous_fst.tendsto (D.limit i zi)).comp hpoint
  have hnorm : Tendsto (fun n => ‖(D.fields i (D.subsequence n) zi).1‖)
      atTop (𝓝 ‖(D.limit i zi).1‖) :=
    continuous_norm.continuousAt.tendsto.comp hvalue
  have hlimBound : ‖(D.limit i zi).1‖ ≤
      costaArticleSaddleWeight hHM (costaTorusProjection z) := by
    have hmem : ‖(D.limit i zi).1‖ ∈
        Set.Iic (costaArticleSaddleWeight hHM (costaTorusProjection z)) :=
      isClosed_Iic.mem_of_tendsto hnorm (hvalueBound.mono fun _ h => h)
    exact hmem
  have hjetAt := costaActualSaddleAwayLimitJet_eq_chart D i z hi
  have hvalueEq : costaActualSaddleAwayLimitValue D z = (D.limit i zi).1 := by
    simpa [costaActualSaddleAwayLimitValue, zi] using congrArg Prod.fst hjetAt
  rw [hvalueEq]
  exact hlimBound

/-- The weight domination also holds at the removed saddle coset, where both
the auxiliary value and the article weight are zero. -/
theorem costa_actual_saddle_away_diagonal_global_value_le_weight_everywhere
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u)
    (z : ℂ) :
    ‖costaActualSaddleAwayLimitValue D z‖ ≤
      costaArticleSaddleWeight hHM (costaTorusProjection z) := by
  by_cases hz : z ∈ costaSaddleAwayLiftDomain
  · exact costa_actual_saddle_away_diagonal_global_value_le_weight
      hHM α ε hε u hu D z hz
  · have hproj : costaTorusProjection z = costaTorusProjection omega := by
      change ¬ costaTorusProjection z ≠ costaTorusProjection omega at hz
      exact not_ne_iff.mp hz
    simp [costaActualSaddleAwayLimitValue, costaActualSaddleAwayLimitJet,
      costaSaddleAwayLiftDomain, hproj, costaArticleSaddleWeight_saddle]

/-- The regular-locus limit extends continuously to the saddle with value
zero. The pointwise article-weight domination rules out a hidden singular
value there, while the PDE and derivative claims remain stated separately on
the regular locus. -/
theorem costa_actual_saddle_away_diagonal_global_value_tendsto_saddle
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u)
    (z₀ : ℂ) (hz₀ : costaTorusProjection z₀ = costaTorusProjection omega) :
    Tendsto (costaActualSaddleAwayLimitValue D) (𝓝 z₀) (𝓝 0) := by
  have hweightContinuous : Continuous
      (fun z : ℂ => costaArticleSaddleWeight hHM (costaTorusProjection z)) :=
    costaArticleSaddleWeight_continuous hHM |>.comp
      isCoveringMap_costaTorusProjection.continuous
  have hweightLimit : Tendsto
      (fun z : ℂ => costaArticleSaddleWeight hHM (costaTorusProjection z))
      (𝓝 z₀) (𝓝 0) := by
    have hweightAtSaddle :
        costaArticleSaddleWeight hHM (costaTorusProjection z₀) = 0 := by
      rw [hz₀]
      exact costaArticleSaddleWeight_saddle hHM
    simpa only [hweightAtSaddle] using
      (hweightContinuous.continuousAt (x := z₀)).tendsto
  apply Metric.tendsto_nhds.2
  intro δ hδ
  filter_upwards [hweightLimit.eventually (Metric.ball_mem_nhds 0 hδ)] with z hz
  have hweightNonneg := (costaArticleSaddleWeight_bounds hHM
    (costaTorusProjection z)).1
  have hweightLt : costaArticleSaddleWeight hHM (costaTorusProjection z) < δ := by
    have hz' : dist (costaArticleSaddleWeight hHM (costaTorusProjection z)) 0 < δ :=
      Metric.mem_ball.mp hz
    simpa [Real.dist_eq, sub_zero, Real.norm_eq_abs, abs_of_nonneg hweightNonneg] using hz'
  have hbound := costa_actual_saddle_away_diagonal_global_value_le_weight_everywhere
    hHM α ε hε u hu D z
  rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
  calc
    ‖costaActualSaddleAwayLimitValue D z‖ ≤
        costaArticleSaddleWeight hHM (costaTorusProjection z) := hbound
    _ < δ := hweightLt

/-- The auxiliary global jet is periodic even on the saddle coset, where it
was defined to be zero. Thus regular-locus periodicity gives an actual
quotient-descent statement rather than a choice of a fundamental domain. -/
theorem costa_actual_saddle_away_diagonal_global_jet_add_period_everywhere
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u)
    (z : ℂ) (l : squareLattice) :
    costaActualSaddleAwayLimitJet D (z + l) =
      costaActualSaddleAwayLimitJet D z := by
  by_cases hz : z ∈ costaSaddleAwayLiftDomain
  · exact costa_actual_saddle_away_diagonal_global_jet_add_period
      hHM α ε hε u D z hz l
  · have hz' : z + l ∉ costaSaddleAwayLiftDomain := by
      intro hz'
      apply hz
      change costaTorusProjection z ≠ costaTorusProjection omega
      calc
        costaTorusProjection z = costaTorusProjection (z + l) :=
          (costaTorusProjection_add_period z l).symm
        _ ≠ costaTorusProjection omega := hz'
    simp [costaActualSaddleAwayLimitJet, hz, hz']

/-- Domination by the article weight forces the auxiliary value to vanish at
every lift of the Costa saddle; this is not an extra normalization premise. -/
theorem costa_actual_saddle_away_diagonal_global_value_eq_zero_at_saddle
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u)
    (z : ℂ) (hz : costaTorusProjection z = costaTorusProjection omega) :
    costaActualSaddleAwayLimitValue D z = 0 := by
  have hbound := costa_actual_saddle_away_diagonal_global_value_le_weight_everywhere
    hHM α ε hε u hu D z
  rw [hz, costaArticleSaddleWeight_saddle] at hbound
  exact norm_eq_zero.mp (le_antisymm hbound (norm_nonneg _))

/-- The candidate scalar is continuous on the covering plane: it is C1 on
the regular locus, and its article-weight bound gives continuity at every
removed saddle lift. -/
theorem costa_actual_saddle_away_diagonal_global_value_continuous
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u) :
    Continuous (costaActualSaddleAwayLimitValue D) := by
  apply continuous_iff_continuousAt.2
  intro z
  by_cases hz : z ∈ costaSaddleAwayLiftDomain
  · exact (costaActualSaddleAwayLimitJet_has_derivatives D z hz).1.continuousAt
  · have hzproj : costaTorusProjection z = costaTorusProjection omega := by
      change ¬ costaTorusProjection z ≠ costaTorusProjection omega at hz
      exact not_ne_iff.mp hz
    have hzero := costa_actual_saddle_away_diagonal_global_value_eq_zero_at_saddle
      hHM α ε hε u hu D z hzproj
    change Tendsto (costaActualSaddleAwayLimitValue D)
      (𝓝 z) (𝓝 (costaActualSaddleAwayLimitValue D z))
    rw [hzero]
    exact costa_actual_saddle_away_diagonal_global_value_tendsto_saddle
      hHM α ε hε u hu D z hzproj

/-- View the globally defined, weight-dominated candidate scalar on the actual
compact parameter torus using a representative of each quotient class. -/
def costaActualSaddleAwayLimitValueOnTorus
    {hHM : HoffmanMeeks1985CostaEmbeddedness} {α : ℝ≥0}
    {ε : ℕ → ℝ} {hε : ∀ n, 0 < ε n}
    {u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α}
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u) :
    CostaParameterTorus → ℝ :=
  fun q => costaActualSaddleAwayLimitValue D (Quotient.out q)

lemma costaActualSaddleAwayLimitValueOnTorus_lift
    {hHM : HoffmanMeeks1985CostaEmbeddedness} {α : ℝ≥0}
    {ε : ℕ → ℝ} {hε : ∀ n, 0 < ε n}
    {u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α}
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u) (z : ℂ) :
    costaActualSaddleAwayLimitValueOnTorus D (costaTorusProjection z) =
      costaActualSaddleAwayLimitValue D z := by
  have hm : Quotient.out (costaTorusProjection z) - z ∈ squareLattice :=
    QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq (costaTorusProjection z))
  let l : squareLattice := ⟨_, hm⟩
  have hl : z + l = Quotient.out (costaTorusProjection z) := by
    dsimp [l, costaTorusProjection]
    ring
  change costaActualSaddleAwayLimitValue D
      (Quotient.out (costaTorusProjection z)) =
    costaActualSaddleAwayLimitValue D z
  rw [← hl]
  change (costaActualSaddleAwayLimitJet D (z + l)).1 =
    (costaActualSaddleAwayLimitJet D z).1
  exact congrArg Prod.fst
    (costa_actual_saddle_away_diagonal_global_jet_add_period_everywhere
      hHM α ε hε u D z l)

theorem costaActualSaddleAwayLimitValueOnTorus_continuous
    {hHM : HoffmanMeeks1985CostaEmbeddedness} {α : ℝ≥0}
    {ε : ℕ → ℝ} {hε : ∀ n, 0 < ε n}
    {u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α}
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u) :
    Continuous (costaActualSaddleAwayLimitValueOnTorus D) := by
  apply (QuotientAddGroup.isQuotientMap_mk squareLattice.toAddSubgroup).continuous_iff.mpr
  change Continuous (fun z : ℂ =>
    costaActualSaddleAwayLimitValueOnTorus D (QuotientAddGroup.mk z))
  have hcover : (fun z : ℂ => costaActualSaddleAwayLimitValueOnTorus D
      (QuotientAddGroup.mk z)) = costaActualSaddleAwayLimitValue D := by
    funext z
    change costaActualSaddleAwayLimitValueOnTorus D (costaTorusProjection z) = _
    exact costaActualSaddleAwayLimitValueOnTorus_lift D z
  rw [hcover]
  exact costa_actual_saddle_away_diagonal_global_value_continuous
    hHM α ε hε u hu D


lemma costaActualLocalJetLimitHessian_continuousOn
    (a : ℂ) (r : ℝ)
    (limit : CostaActualLocalLiftBall a r →ᵇ CostaWeightScaleJet) :
    ContinuousOn (costaActualLocalJetLimitHessian a r limit)
      (Metric.ball a r) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let lift : (Metric.ball a r) → CostaActualLocalLiftBall a r :=
    fun z => ⟨z.val, Metric.ball_subset_closedBall z.property⟩
  have hlift : Continuous lift := continuous_subtype_val.subtype_mk _
  have hjet : Continuous (fun z : Metric.ball a r => limit (lift z)) :=
    limit.continuous.comp hlift
  have hhessian : Continuous (fun z : Metric.ball a r => (limit (lift z)).2.2) :=
    (continuous_snd.comp continuous_snd).comp hjet
  apply hhessian.congr
  intro z
  simp [costaActualLocalJetLimitHessian, lift, z.property]


theorem costaActualSaddleAwayLimitHessian_continuousOn
    {hHM : HoffmanMeeks1985CostaEmbeddedness} {α : ℝ≥0}
    {ε : ℕ → ℝ} {hε : ∀ n, 0 < ε n}
    {u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α}
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u) :
    ContinuousOn (costaActualSaddleAwayLimitHessian D)
      costaSaddleAwayLiftDomain := by
  apply continuousOn_of_forall_continuousAt
  intro z hz
  obtain ⟨i, hi⟩ := D.cover z hz
  have hlocal := costaActualLocalJetLimitHessian_continuousOn
    (D.center i) (D.radius i) (D.limit i)
  have hlocalAt := hlocal.continuousAt (isOpen_ball.mem_nhds hi)
  have heq : costaActualSaddleAwayLimitHessian D =ᶠ[𝓝 z]
      costaActualLocalJetLimitHessian (D.center i) (D.radius i) (D.limit i) := by
    filter_upwards [isOpen_ball.mem_nhds hi] with y hy
    have hjet := costaActualSaddleAwayLimitJet_eq_chart D i y hy
    simpa [costaActualSaddleAwayLimitHessian,
      costaActualLocalJetLimitHessian, hy] using
        congrArg (fun j : CostaWeightScaleJet => j.2.2) hjet
  exact hlocalAt.congr_of_eventuallyEq heq

/-- The global value is a genuine C2 function at every regular point. -/
theorem costaActualSaddleAwayLimitValue_contDiffAt_regular
    {hHM : HoffmanMeeks1985CostaEmbeddedness} {α : ℝ≥0}
    {ε : ℕ → ℝ} {hε : ∀ n, 0 < ε n}
    {u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α}
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u)
    (z : ℂ) (hz : z ∈ costaSaddleAwayLiftDomain) :
    ContDiffAt ℝ 2 (costaActualSaddleAwayLimitValue D) z := by
  obtain ⟨i, hi⟩ := D.cover z hz
  have hball : Metric.ball (D.center i) (D.radius i) ⊆ costaSaddleAwayLiftDomain :=
    Metric.ball_subset_closedBall.trans (D.chartSpec i).2.2
  have hhessianZero : ContDiffAt ℝ 0 (costaActualSaddleAwayLimitHessian D) z := by
    apply contDiffAt_zero.mpr
    refine ⟨Metric.ball (D.center i) (D.radius i), isOpen_ball.mem_nhds hi, ?_⟩
    exact (costaActualSaddleAwayLimitHessian_continuousOn D).mono hball
  apply (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
  refine ⟨costaActualSaddleAwayLimitGradient D,
    ⟨Metric.ball (D.center i) (D.radius i), isOpen_ball.mem_nhds hi, ?_⟩, ?_⟩
  · intro y hy
    exact (costaActualSaddleAwayLimitJet_has_derivatives D y (hball hy)).1
  · apply (contDiffAt_succ_iff_hasFDerivAt (n := 0)).mpr
    refine ⟨costaActualSaddleAwayLimitHessian D,
      ⟨Metric.ball (D.center i) (D.radius i), isOpen_ball.mem_nhds hi, ?_⟩,
      hhessianZero⟩
    intro y hy
    exact (costaActualSaddleAwayLimitJet_has_derivatives D y (hball hy)).2

/-- The continuously descended candidate is a C2 function on the actual
parameter torus away from the Costa saddle. The chart expression is exactly
the covering-plane value because the quotient chart inverse is the torus
projection. -/
theorem costaActualSaddleAwayLimitValueOnTorus_contMDiffAt_regular
    {hHM : HoffmanMeeks1985CostaEmbeddedness} {α : ℝ≥0}
    {ε : ℕ → ℝ} {hε : ∀ n, 0 < ε n}
    {u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α}
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u)
    (q : CostaParameterTorus)
    (hq : q ≠ costaTorusProjection omega) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2
      (costaActualSaddleAwayLimitValueOnTorus D) q := by
  apply contMDiffAt_iff.mpr
  refine ⟨(costaActualSaddleAwayLimitValueOnTorus_continuous hu D).continuousAt, ?_⟩
  have hz : Quotient.out q ∈ costaSaddleAwayLiftDomain := by
    change costaTorusProjection (Quotient.out q) ≠ costaTorusProjection omega
    have hout : costaTorusProjection (Quotient.out q) = q := by
      simpa only [costaTorusProjection] using Quotient.out_eq q
    rw [hout]
    exact hq
  have h := costaActualSaddleAwayLimitValue_contDiffAt_regular D
    (Quotient.out q) hz
  apply ContDiffAt.contDiffWithinAt
  convert! h using 1
  · funext w
    change costaActualSaddleAwayLimitValueOnTorus D
      ((costaTorusChart q).symm w) = _
    rw [costaTorusChart_symm]
    exact costaActualSaddleAwayLimitValueOnTorus_lift D w
  · exact costaTorusChart_apply q

/-- The quotient limit has the classical C2 regularity on the punctured
parameter torus; the Costa saddle is the only excluded point. -/
theorem costaActualSaddleAwayLimitValueOnTorus_contMDiffOn_regular
    {hHM : HoffmanMeeks1985CostaEmbeddedness} {α : ℝ≥0}
    {ε : ℕ → ℝ} {hε : ∀ n, 0 < ε n}
    {u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α}
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u) :
  ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2
      (costaActualSaddleAwayLimitValueOnTorus D)
      {q | q ≠ costaTorusProjection omega} := by
  intro q hq
  exact (costaActualSaddleAwayLimitValueOnTorus_contMDiffAt_regular hu D q hq).contMDiffWithinAt

/-- The actual article character passes to the patched value limit on the
regular covering-plane locus. The proof compares the same diagonal at a point
and its genuine lifted article image, then identifies the local limits by
uniqueness. -/
theorem costa_actual_saddle_away_diagonal_global_value_article_action
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hequiv : ∀ n, u n ∈ costaPhysicalHoleArticleWeightedSource hHM
      (ε n) (hε n) α)
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u)
    (e : costaArticleSymmetryGroup) (z : ℂ)
    (hz : z ∈ costaSaddleAwayLiftDomain) :
    costaActualSaddleAwayLimitValue D (costaPhysicalHolePlaneIsometry e z) =
      costaArticleCharacter e * costaActualSaddleAwayLimitValue D z := by
  let y := costaPhysicalHolePlaneIsometry e z
  have hy : y ∈ costaSaddleAwayLiftDomain := by
    change costaTorusProjection y ≠ costaTorusProjection omega
    rw [show y = costaPhysicalHolePlaneIsometry e z from rfl,
      costaPhysicalHolePlaneIsometry_projection]
    intro h
    apply hz
    exact (costaArticleFullTorusAction e).injective
      (h.trans (costaArticleFullTorusAction_saddle e).symm)
  obtain ⟨i, hzi⟩ := D.cover z hz
  obtain ⟨j, hyj⟩ := D.cover y hy
  let zi : CostaActualLocalLiftBall (D.center i) (D.radius i) :=
    ⟨z, Metric.ball_subset_closedBall hzi⟩
  let yj : CostaActualLocalLiftBall (D.center j) (D.radius j) :=
    ⟨y, Metric.ball_subset_closedBall hyj⟩
  have hsubsequenceAtTop : Tendsto D.subsequence atTop atTop :=
    D.subsequence_strictMono.tendsto_atTop
  have htaili : ∀ᶠ n in atTop, D.threshold i ≤ D.subsequence n :=
    hsubsequenceAtTop.eventually (eventually_ge_atTop (D.threshold i))
  have htailj : ∀ᶠ n in atTop, D.threshold j ≤ D.subsequence n :=
    hsubsequenceAtTop.eventually (eventually_ge_atTop (D.threshold j))
  let fi : ℕ → CostaWeightScaleJet := fun n => D.fields i (D.subsequence n) zi
  let fj : ℕ → CostaWeightScaleJet := fun n => D.fields j (D.subsequence n) yj
  have hsame : (fun n => (fj n).1) =ᶠ[atTop]
      (fun n => costaArticleCharacter e * (fi n).1) := by
    filter_upwards [htaili, htailj] with n hni hnj
    dsimp [fi, fj]
    rw [D.fields_actual i (D.subsequence n) hni,
      D.fields_actual j (D.subsequence n) hnj]
    let li : costaPhysicalHoleInteriorLift (ε (D.subsequence n)) :=
      ⟨z, D.inside i (D.subsequence n) hni zi⟩
    let lj : costaPhysicalHoleInteriorLift (ε (D.subsequence n)) :=
      ⟨y, D.inside j (D.subsequence n) hnj yj⟩
    have hlift : costaPhysicalHoleInteriorLiftAction (ε (D.subsequence n)) e li = lj := by
      apply Subtype.ext
      rfl
    have hread : costaPhysicalHoleInteriorReading (ε (D.subsequence n)) lj =
        costaPhysicalHoleAction (ε (D.subsequence n)) e
          (costaPhysicalHoleInteriorReading (ε (D.subsequence n)) li) := by
      rw [← hlift, costaPhysicalHoleInteriorReading_action]
    have hsource := (costaPhysicalHoleArticleWeightedSource_mem hHM
      (ε (D.subsequence n)) (hε (D.subsequence n)) α (u (D.subsequence n))).mp
        (hequiv (D.subsequence n)) e
        (costaPhysicalHoleInteriorReading (ε (D.subsequence n)) li)
    have hfield :
        (costaActualLocalJetField hHM α (ε (D.subsequence n))
          (hε (D.subsequence n)) (u (D.subsequence n)) (D.center j) (D.radius j)
          (D.inside j (D.subsequence n) hnj) yj).1 =
        costaArticleCharacter e *
          (costaActualLocalJetField hHM α (ε (D.subsequence n))
            (hε (D.subsequence n)) (u (D.subsequence n)) (D.center i) (D.radius i)
            (D.inside i (D.subsequence n) hni) zi).1 := by
      change costaWeightedSourceValueContinuousOperator hHM (ε (D.subsequence n))
          (hε (D.subsequence n)) α (u (D.subsequence n))
          (costaPhysicalHoleInteriorReading (ε (D.subsequence n)) lj) = _
      rw [hread]
      exact hsource
    exact hfield
  have hfiPoint : Tendsto (fun n => fi n) atTop (𝓝 (D.limit i zi)) := by
    simpa [fi, Function.comp_def] using
      ((continuous_eval_const zi).continuousAt.tendsto.comp (D.fields_tendsto i))
  have hfjPoint : Tendsto (fun n => fj n) atTop (𝓝 (D.limit j yj)) := by
    simpa [fj, Function.comp_def] using
      ((continuous_eval_const yj).continuousAt.tendsto.comp (D.fields_tendsto j))
  have hfiValue : Tendsto (fun n => (fi n).1) atTop (𝓝 ((D.limit i zi).1)) :=
    (continuous_fst.tendsto (D.limit i zi)).comp hfiPoint
  have hfjValue : Tendsto (fun n => (fj n).1) atTop (𝓝 ((D.limit j yj).1)) :=
    (continuous_fst.tendsto (D.limit j yj)).comp hfjPoint
  have hscaled : Tendsto (fun n => costaArticleCharacter e * (fi n).1) atTop
      (𝓝 (costaArticleCharacter e * (D.limit i zi).1)) :=
    tendsto_const_nhds.mul hfiValue
  have hlimit := tendsto_nhds_unique (hfjValue.congr' hsame) hscaled
  have hvalueY : costaActualSaddleAwayLimitValue D y = (D.limit j yj).1 := by
    simpa [costaActualSaddleAwayLimitValue, yj] using
      congrArg Prod.fst (costaActualSaddleAwayLimitJet_eq_chart D j y hyj)
  have hvalueZ : costaActualSaddleAwayLimitValue D z = (D.limit i zi).1 := by
    simpa [costaActualSaddleAwayLimitValue, zi] using
      congrArg Prod.fst (costaActualSaddleAwayLimitJet_eq_chart D i z hzi)
  rw [hvalueY, hvalueZ]
  exact hlimit

/-- The same exact article character identity holds on the quotient torus,
including the continuous value assigned at the saddle. -/
theorem costaActualSaddleAwayLimitValueOnTorus_article_action
    {hHM : HoffmanMeeks1985CostaEmbeddedness} {α : ℝ≥0}
    {ε : ℕ → ℝ} {hε : ∀ n, 0 < ε n}
    {u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α}
    (hequiv : ∀ n, u n ∈ costaPhysicalHoleArticleWeightedSource hHM
      (ε n) (hε n) α)
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u)
    (e : costaArticleSymmetryGroup) (q : CostaParameterTorus) :
      costaActualSaddleAwayLimitValueOnTorus D (costaArticleFullTorusAction e q) =
      costaArticleCharacter e * costaActualSaddleAwayLimitValueOnTorus D q := by
  by_cases hq : q = costaTorusProjection omega
  · subst q
    change costaActualSaddleAwayLimitValueOnTorus D
        ((costaArticleFullTorusAction e) (omega : CostaParameterTorus)) =
      costaArticleCharacter e * costaActualSaddleAwayLimitValueOnTorus D
        (omega : CostaParameterTorus)
    rw [costaArticleFullTorusAction_saddle]
    have hzero : costaActualSaddleAwayLimitValueOnTorus D
        (costaTorusProjection omega) = 0 := by
      rw [costaActualSaddleAwayLimitValueOnTorus_lift D omega]
      have homega : omega ∉ costaSaddleAwayLiftDomain := by
        change ¬ costaTorusProjection omega ≠ costaTorusProjection omega
        simp
      simp [costaActualSaddleAwayLimitValue, costaActualSaddleAwayLimitJet, homega]
    have hzero' : costaActualSaddleAwayLimitValueOnTorus D
        (omega : CostaParameterTorus) = 0 := by
      simpa [costaTorusProjection] using hzero
    rw [hzero']
    simp
  · let z : ℂ := Quotient.out q
    have hzproj : costaTorusProjection z = q := by
      simpa only [z, costaTorusProjection] using Quotient.out_eq q
    have hz : z ∈ costaSaddleAwayLiftDomain := by
      change costaTorusProjection z ≠ costaTorusProjection omega
      rw [hzproj]
      exact hq
    have hglobal := costa_actual_saddle_away_diagonal_global_value_article_action
      hHM α ε hε u hequiv D e z hz
    calc
      costaActualSaddleAwayLimitValueOnTorus D (costaArticleFullTorusAction e q) =
          costaActualSaddleAwayLimitValue D (costaPhysicalHolePlaneIsometry e z) := by
            rw [← hzproj, ← costaPhysicalHolePlaneIsometry_projection]
            exact costaActualSaddleAwayLimitValueOnTorus_lift D
              (costaPhysicalHolePlaneIsometry e z)
      _ = costaArticleCharacter e * costaActualSaddleAwayLimitValue D z := hglobal
      _ = costaArticleCharacter e *
          costaActualSaddleAwayLimitValueOnTorus D q := by
            rw [← costaActualSaddleAwayLimitValueOnTorus_lift D z, hzproj]

end SteklovLean.Costa
