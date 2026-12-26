module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import SteklovLean.Costa.BoundedWeightedHoleJacobi
public import SteklovLean.Costa.RescaledMovingHoleEquicontinuity
public import SteklovLean.Costa.UniformAwayWeightSelection
public import SteklovLean.Costa.UniformNonvanishingSelection

@[expose] public section

/-! The bounded positive-ratio hole regime is incompatible with the actual
diagonal decay once the selected points carry a uniformly positive source
value. -/

noncomputable section
namespace SteklovLean.Costa

open Filter Topology
open scoped NNReal

set_option maxHeartbeats 20000000

attribute [local instance] weightedRobinSourceNormedAddCommGroup
  weightedRobinSourceNormedSpace weightedHoleTargetNormedAddCommGroup
  weightedHoleTargetNormedSpace

/-- A positive finite limit of `epsilon / theta` gives bounded saddle
coordinates. If the same source sequence has vanishing readout at every
bounded moving-interior evaluation point, a uniformly positive value at the
selected physical-hole readings is impossible. The points and weights stay
on the actual Costa carrier throughout. -/
theorem costa_positive_ratio_physical_readings_contradict_diagonal_decay
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (εcap : ℝ)
    (sequence : ℕ → CostaRescaledHessianDatum hHM α εcap)
    (hεlim : Tendsto (fun n => (sequence n).ε) atTop (𝓝 0))
    (ψ : ℕ → ℕ) (hψ : StrictMono ψ)
    (q : ∀ n, CostaPhysicalHoleCarrier ((sequence (ψ n)).ε))
    (hinterior : ∀ᶠ n in atTop,
      (q n).val ∈ interior (costaPhysicalHoleDomain ((sequence (ψ n)).ε)))
    (hweight : Tendsto (fun n => costaPhysicalHoleWeight hHM
      ((sequence (ψ n)).ε) (q n)) atTop (𝓝 0))
    (r : ℝ) (hr : 0 < r)
    (hratio : Tendsto (fun n => (sequence (ψ n)).ε /
      costaPhysicalHoleWeight hHM ((sequence (ψ n)).ε) (q n)) atTop (𝓝 r))
    (a : ℝ) (ha : 0 < a)
    (hsource : ∀ᶠ n in atTop, a ≤
      ‖(sequence (ψ n)).u.val.1 (q n)‖)
    (hdecay : ∀ B : ℝ, 0 < B → ∀ x : ℕ → ℂ,
      (∀ᶠ n in atTop, ‖x n‖ ≤ B) →
      (∀ᶠ n in atTop,
        omega + ((sequence n).ε / Real.pi) • x n ∈
          costaPhysicalHoleInteriorLift (sequence n).ε) →
      Tendsto (fun n => costaPhysicalHoleRescaledJacobiReadout hHM
        (sequence n).ε (sequence n).hε α (sequence n).u (x n))
        atTop (𝓝 0)) :
    False := by
  let ε : ℕ → ℝ := fun n => (sequence (ψ n)).ε
  have hε : ∀ n, 0 < ε n := fun n => (sequence (ψ n)).hε
  obtain ⟨z, B, hB, hzInterior, hzProjection, hzBound⟩ :=
    costa_actual_hole_positive_ratio_has_bounded_local_coordinates
      hHM ε hε q hinterior hweight r hr hratio
  let xlocal : ℕ → ℂ := fun n => (Real.pi / ε n) • (z n - omega)
  have hxlocalBound : ∀ᶠ n in atTop, ‖xlocal n‖ ≤ B := by
    simpa [xlocal] using hzBound
  have hxlocalInterior : ∀ᶠ n in atTop,
      omega + (ε n / Real.pi) • xlocal n ∈ costaPhysicalHoleInteriorLift (ε n) := by
    have hcoordinate (n : ℕ) :
        omega + (ε n / Real.pi) • xlocal n = z n := by
      have hscalar : (ε n / Real.pi) * (Real.pi / ε n) = 1 := by
        field_simp [ne_of_gt (hε n), Real.pi_ne_zero]
      calc
        omega + (ε n / Real.pi) • xlocal n =
            omega + ((ε n / Real.pi) * (Real.pi / ε n)) • (z n - omega) := by
              simp [xlocal]
              ring
        _ = z n := by simp [hscalar]
    filter_upwards [hzInterior] with n hn
    rw [hcoordinate n]
    exact hn
  obtain ⟨ε₀, hε₀, hcrossing⟩ :=
    costaPhysicalHoleInteriorLift_contains_rescaled_annulus_eventually
      hHM 2 2 (by norm_num) le_rfl
  have hεSmall : ∀ᶠ n in atTop, (sequence n).ε < ε₀ :=
    hεlim.eventually (Iio_mem_nhds hε₀)
  have htail : ∀ᶠ n in atTop,
      ‖xlocal n‖ ≤ B ∧
      (omega + (ε n / Real.pi) • xlocal n ∈ costaPhysicalHoleInteriorLift (ε n)) ∧
      a ≤ ‖(sequence (ψ n)).u.val.1 (q n)‖ ∧
      ε n / costaPhysicalHoleWeight hHM (ε n) (q n) < 2 * r :=
    hxlocalBound.and (hxlocalInterior.and (hsource.and
      (hratio.eventually (Iio_mem_nhds (by linarith)))))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 htail
  classical
  let goodIndex (m : ℕ) : Prop := ∃ n, N ≤ n ∧ ψ n = m
  let xall : ℕ → ℂ := fun m =>
    if hm : goodIndex m then xlocal (Classical.choose hm) else 2
  have hxallBound (m : ℕ) : ‖xall m‖ ≤ max B 2 := by
    by_cases hm : goodIndex m
    · have hchoose := Classical.choose_spec hm
      rw [show xall m = xlocal (Classical.choose hm) by simp [xall, hm]]
      exact (hN (Classical.choose hm) hchoose.1).1.trans (le_max_left _ _)
    · simpa [xall, hm] using (le_max_right B (2 : ℝ))
  have hgoodValue (n : ℕ) (hn : N ≤ n) : xall (ψ n) = xlocal n := by
    have hm : goodIndex (ψ n) := ⟨n, hn, rfl⟩
    have hchoose : Classical.choose hm = n := by
      apply hψ.injective
      exact (Classical.choose_spec hm).2
    simp [xall, hm, hchoose]
  have hxallInterior : ∀ᶠ m in atTop,
      omega + ((sequence m).ε / Real.pi) • xall m ∈
        costaPhysicalHoleInteriorLift (sequence m).ε := by
    filter_upwards [hεSmall] with m hmSmall
    by_cases hg : goodIndex m
    · let n := Classical.choose hg
      have hspec := Classical.choose_spec hg
      have htailN := hN n hspec.1
      have hvalue : xall m = xlocal n := by
        rw [← hspec.2]
        exact hgoodValue n hspec.1
      rw [hvalue, ← hspec.2]
      simpa [ε] using htailN.2.1
    · have hx : xall m = (2 : ℂ) := by simp [xall, hg]
      rw [hx]
      exact hcrossing _ (sequence m).hε hmSmall (2 : ℂ)
        (by norm_num) (by norm_num)
  have hM : 0 < max B 2 := lt_of_lt_of_le hB (le_max_left _ _)
  have hxallBoundEvent : ∀ᶠ m in atTop, ‖xall m‖ ≤ max B 2 :=
    Filter.Eventually.of_forall hxallBound
  have hreadAll := hdecay (max B 2) hM xall hxallBoundEvent hxallInterior
  have hreadSub := hreadAll.comp hψ.tendsto_atTop
  have hreadLocal : Tendsto (fun n => costaPhysicalHoleRescaledJacobiReadout hHM
      ((sequence (ψ n)).ε) (sequence (ψ n)).hε α (sequence (ψ n)).u (xlocal n))
      atTop (𝓝 0) := by
    have heq : (fun n => costaPhysicalHoleRescaledJacobiReadout hHM
        ((sequence (ψ n)).ε) (sequence (ψ n)).hε α (sequence (ψ n)).u
        (xall (ψ n))) =ᶠ[atTop] fun n =>
          costaPhysicalHoleRescaledJacobiReadout hHM
            ((sequence (ψ n)).ε) (sequence (ψ n)).hε α
            (sequence (ψ n)).u (xlocal n) := by
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      rw [hgoodValue n hn]
    exact hreadSub.congr' heq
  have hreadLower : ∀ᶠ n in atTop,
      a / (2 * r) ≤ ‖costaPhysicalHoleRescaledJacobiReadout hHM
        ((sequence (ψ n)).ε) (sequence (ψ n)).hε α
        (sequence (ψ n)).u (xlocal n)‖ := by
    filter_upwards [hzInterior, hzProjection, htail] with n hnInterior hnProjection hnTail
    let θ := costaPhysicalHoleWeight hHM ((sequence (ψ n)).ε) (q n)
    let zLift : costaPhysicalHoleInteriorLift ((sequence (ψ n)).ε) :=
      ⟨z n, hnInterior⟩
    have hsame : costaPhysicalHoleInteriorReading ((sequence (ψ n)).ε) zLift = q n := by
      apply Subtype.ext
      exact hnProjection
    have hθpos : 0 < θ := costaPhysicalHoleWeight_pos hHM
      ((sequence (ψ n)).ε) ((sequence (ψ n)).hε) (q n)
    have hratioUpper : ε n / θ < 2 * r := by simpa [θ, ε] using hnTail.2.2.2
    have hcross : ε n < (2 * r) * θ := (div_lt_iff₀ hθpos).mp hratioUpper
    have hthetaLower : 1 / (2 * r) < θ / ε n := by
      apply (div_lt_div_iff₀ (by positivity : 0 < 2 * r) (hε n)).2
      nlinarith
    have hnorm := costaPhysicalHoleRescaledJacobiReadout_norm_at_interior_lift
      hHM ((sequence (ψ n)).ε) ((sequence (ψ n)).hε) α
      (sequence (ψ n)).u zLift
    rw [hsame] at hnorm
    have hnormLocal :
        ‖costaPhysicalHoleRescaledJacobiReadout hHM
          ((sequence (ψ n)).ε) ((sequence (ψ n)).hε) α
          (sequence (ψ n)).u (xlocal n)‖ =
        (θ / ε n) * ‖(sequence (ψ n)).u.val.1 (q n)‖ := by
      simpa [xlocal, ε, θ] using hnorm
    rw [hnormLocal]
    calc
      a / (2 * r) = (1 / (2 * r)) * a := by ring
      _ ≤ (θ / ε n) * a :=
        mul_le_mul_of_nonneg_right hthetaLower.le (le_of_lt ha)
      _ ≤ (θ / ε n) * ‖(sequence (ψ n)).u.val.1 (q n)‖ :=
        mul_le_mul_of_nonneg_left hnTail.2.2.1
          (div_nonneg hθpos.le (hε n).le)
  have hreadSmall : ∀ᶠ n in atTop,
      ‖costaPhysicalHoleRescaledJacobiReadout hHM
        ((sequence (ψ n)).ε) ((sequence (ψ n)).hε) α
        (sequence (ψ n)).u (xlocal n)‖ < a / (2 * r) :=
    hreadLocal.norm.eventually (Iio_mem_nhds
      (show ‖(0 : ℝ)‖ < a / (2 * r) by
        simpa using div_pos ha (mul_pos (by norm_num) hr)))
  obtain ⟨n, hnLower, hnSmall⟩ := (hreadLower.and hreadSmall).exists
  linarith

/-- The finite-positive-ratio contradiction stated directly for the article's
original scale and equivariant source sequences. This adapter builds the
actual geometric data sequence from those same sources, so applications do
not need to identify separately chosen source and diagonal carriers. -/
theorem costa_positive_ratio_article_sources_contradict_diagonal_decay
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (e : ℕ → CostaSmallParameter (costaUniformSequenceCutoff hHM))
    (u : ∀ n, CostaUniformSequenceSource hHM α (e n))
    (hunit : ∀ n, ‖u n‖ = 1)
    (hεlim : Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0))
    (ψ : ℕ → ℕ) (hψ : StrictMono ψ)
    (q : ∀ n, CostaPhysicalHoleCarrier (e (ψ n) : ℝ))
    (hinterior : ∀ᶠ n in atTop,
      (q n).val ∈ interior (costaPhysicalHoleDomain (e (ψ n) : ℝ)))
    (hweight : Tendsto (fun n => costaPhysicalHoleWeight hHM
      (e (ψ n) : ℝ) (q n)) atTop (𝓝 0))
    (r : ℝ) (hr : 0 < r)
    (hratio : Tendsto (fun n => (e (ψ n) : ℝ) /
      costaPhysicalHoleWeight hHM (e (ψ n) : ℝ) (q n)) atTop (𝓝 r))
    (a : ℝ) (ha : 0 < a)
    (hsource : ∀ᶠ n in atTop, a ≤ ‖(u (ψ n)).val.val.1 (q n)‖)
    (hdecay : ∀ B : ℝ, 0 < B → ∀ x : ℕ → ℂ,
      (∀ᶠ n in atTop, ‖x n‖ ≤ B) →
      (∀ᶠ n in atTop,
        omega + ((e n : ℝ) / Real.pi) • x n ∈
          costaPhysicalHoleInteriorLift (e n : ℝ)) →
      Tendsto (fun n => costaPhysicalHoleRescaledJacobiReadout hHM
        (e n : ℝ) (e n).property.1 α (u n).val (x n)) atTop (𝓝 0)) :
    False := by
  let εcap := costaUniformSequenceCutoff hHM
  let sequence : ℕ → CostaRescaledHessianDatum hHM α εcap := fun n =>
    { ε := (e n).val
      hε := (e n).property.1
      hεscale := costaUniformSequenceParameter_lt_articleScaleRadius hHM (e n)
      hε₀ := (e n).property.2
      u := (u n).val
      hu := by
        change ‖u n‖ ≤ 1
        rw [hunit n] }
  have hεSequence : Tendsto (fun n => (sequence n).ε) atTop (𝓝 0) := by
    simpa [sequence] using hεlim
  let q' : ∀ n, CostaPhysicalHoleCarrier ((sequence (ψ n)).ε) := fun n => by
    simpa [sequence] using q n
  have hinterior' : ∀ᶠ n in atTop,
      (q' n).val ∈ interior (costaPhysicalHoleDomain ((sequence (ψ n)).ε)) := by
    filter_upwards [hinterior] with n hn
    simpa [q', sequence] using hn
  have hweight' : Tendsto (fun n => costaPhysicalHoleWeight hHM
      ((sequence (ψ n)).ε) (q' n)) atTop (𝓝 0) := by
    simpa [q', sequence] using hweight
  have hratio' : Tendsto (fun n => (sequence (ψ n)).ε /
      costaPhysicalHoleWeight hHM ((sequence (ψ n)).ε) (q' n)) atTop (𝓝 r) := by
    simpa [q', sequence] using hratio
  have hsource' : ∀ᶠ n in atTop,
      a ≤ ‖(sequence (ψ n)).u.val.1 (q' n)‖ := by
    filter_upwards [hsource] with n hn
    simpa [q', sequence] using hn
  have hdecay' : ∀ B : ℝ, 0 < B → ∀ x : ℕ → ℂ,
      (∀ᶠ n in atTop, ‖x n‖ ≤ B) →
      (∀ᶠ n in atTop,
        omega + ((sequence n).ε / Real.pi) • x n ∈
          costaPhysicalHoleInteriorLift (sequence n).ε) →
      Tendsto (fun n => costaPhysicalHoleRescaledJacobiReadout hHM
        (sequence n).ε (sequence n).hε α (sequence n).u (x n))
        atTop (𝓝 0) := by
    intro B hB x hxBound hinside
    have hinside' : ∀ᶠ n in atTop,
        omega + ((e n : ℝ) / Real.pi) • x n ∈
          costaPhysicalHoleInteriorLift (e n : ℝ) := by
      filter_upwards [hinside] with n hn
      simpa [sequence] using hn
    have hread := hdecay B hB x hxBound hinside'
    simpa [sequence] using hread
  exact costa_positive_ratio_physical_readings_contradict_diagonal_decay
    hHM α εcap sequence hεSequence ψ hψ q' hinterior' hweight' r hr hratio'
    a ha hsource' hdecay'


/-- In the positive-weight branch, a residual that controls the actual
weighted Jacobi target yields nonzero field values and vanishing unweighted
Jacobi residuals at the selected points. The continuous readback is the
proved Jacobi-reading identity. -/
theorem costa_positive_weight_article_sequence_has_pointwise_pde_data
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hα : α ≤ 1)
    (R : ∀ e : CostaSmallParameter (costaUniformSequenceCutoff hHM),
      CostaUniformSequenceSource hHM α e → ℝ)
    (e : ℕ → CostaSmallParameter (costaUniformSequenceCutoff hHM))
    (u : ∀ n, CostaUniformSequenceSource hHM α (e n))
    (q : ∀ n, CostaPhysicalHoleCarrier (e n : ℝ))
    (thetaLimit : ℝ) (htheta : 0 < thetaLimit)
    (hweight : Tendsto (fun n => costaPhysicalHoleWeight hHM
      (e n : ℝ) (q n)) atTop (𝓝 thetaLimit))
    (a : ℝ) (ha : 0 < a)
    (hsource : ∀ᶠ n in atTop,
      a ≤ ‖(u n).val.val.1 (q n)‖)
    (hJacobiBound : ∀ n,
      ‖costaWeightedHoleJacobi hHM (e n : ℝ) (e n).property.1
        ((costaUniformSequenceParameter_lt_boundaryRadius hHM (e n)).trans_le
          (costaWeightedHoleBoundaryRadius_le_value hHM)) α hα (u n).val‖ ≤
        R (e n) (u n))
    (hresidual : Tendsto
      (fun n => R (e n) (u n))
      atTop (𝓝 0)) :
    ∃ valueLower : ℝ, 0 < valueLower ∧
      (∀ᶠ n in atTop, valueLower ≤ ‖costaWeightedSourceValueContinuousOperator
        hHM (e n : ℝ) (e n).property.1 α (u n).val (q n)‖) ∧
      Tendsto (fun n => costaWeightedHoleJacobiContinuousOperator hHM
        (e n : ℝ) (e n).property.1 α (u n).val (q n)) atTop (𝓝 0) := by
  let ε : ℕ → ℝ := fun n => (e n : ℝ)
  let hε : ∀ n, 0 < ε n := fun n => (e n).property.1
  let source : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α :=
    fun n => (u n).val
  let hερ : ∀ n, ε n < costaWeightedSourceValueHolderRadius hHM := fun n =>
    (costaUniformSequenceParameter_lt_boundaryRadius hHM (e n)).trans_le
      (costaWeightedHoleBoundaryRadius_le_value hHM)
  let jacobiTarget : ∀ n, CostaPhysicalHoleHolderTarget hHM (ε n) α := fun n =>
    costaWeightedHoleJacobi hHM (ε n) (hε n) (hερ n) α hα (source n)
  have hjacobiBound (n : ℕ) :
      ‖jacobiTarget n‖ ≤ R (e n) (u n) := by
    simpa [jacobiTarget, ε, hε, source, hερ] using hJacobiBound n
  have hjacobiNorm : Tendsto (fun n => ‖jacobiTarget n‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => norm_nonneg (jacobiTarget n)) hjacobiBound
    exact hresidual
  have hsource' : ∀ᶠ n in atTop, a ≤ ‖(source n).val.1 (q n)‖ := by
    filter_upwards [hsource] with n hn
    simpa [source] using hn
  have hread (n : ℕ) : costaPhysicalHoleHolderTargetToContinuous hHM
      (ε n) (hε n) α (jacobiTarget n) =
        costaWeightedHoleJacobiContinuousOperator hHM (ε n) (hε n) α (source n) :=
    costaWeightedHoleJacobi_read hHM (ε n) (hε n) (hερ n) α hα (source n)
  simpa [ε, hε, source] using
    (costa_positive_weight_article_readings_have_nonzero_value_and_vanishing_jacobi
      hHM α ε hε source q thetaLimit htheta hweight a ha hsource'
      jacobiTarget hjacobiNorm hread)

/-- The selected points in the positive-weight branch have one common
subsequence that both converges to an actual point away from the saddle and
carries nonzero field values with vanishing Jacobi residual. Interior
membership is retained for the limit point in the true moving domains. -/
theorem costa_positive_weight_article_sequence_has_away_pointwise_pde_data
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hα : α ≤ 1)
    (R : ∀ e : CostaSmallParameter (costaUniformSequenceCutoff hHM),
      CostaUniformSequenceSource hHM α e → ℝ)
    (e : ℕ → CostaSmallParameter (costaUniformSequenceCutoff hHM))
    (u : ∀ n, CostaUniformSequenceSource hHM α (e n))
    (hεlim : Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0))
    (q : ∀ n, CostaPhysicalHoleCarrier (e n : ℝ))
    (thetaLimit : ℝ) (htheta : 0 < thetaLimit)
    (hweight : Tendsto (fun n => costaPhysicalHoleWeight hHM
      (e n : ℝ) (q n)) atTop (𝓝 thetaLimit))
    (a : ℝ) (ha : 0 < a)
    (hsource : ∀ᶠ n in atTop,
      a ≤ ‖(u n).val.val.1 (q n)‖)
    (hJacobiBound : ∀ n,
      ‖costaWeightedHoleJacobi hHM (e n : ℝ) (e n).property.1
        ((costaUniformSequenceParameter_lt_boundaryRadius hHM (e n)).trans_le
          (costaWeightedHoleBoundaryRadius_le_value hHM)) α hα (u n).val‖ ≤
        R (e n) (u n))
    (hresidual : Tendsto
      (fun n => R (e n) (u n))
      atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun n => (e (ψ n) : ℝ)) atTop (𝓝 0) ∧
      ∃ qLimit : CostaParameterTorus,
        Tendsto (fun n => (q (ψ n)).val) atTop (𝓝 qLimit) ∧
        qLimit ≠ costaTorusProjection omega ∧
        0 < costaInvariantTorusSaddleScale qLimit ∧
        (∀ᶠ n in atTop,
          qLimit ∈ interior (costaPhysicalHoleDomain (e (ψ n) : ℝ))) ∧
        ∃ valueLower : ℝ, 0 < valueLower ∧
          (∀ᶠ n in atTop, valueLower ≤ ‖costaWeightedSourceValueContinuousOperator
            hHM (e (ψ n) : ℝ) (e (ψ n)).property.1 α (u (ψ n)).val (q (ψ n))‖) ∧
          Tendsto (fun n => costaWeightedHoleJacobiContinuousOperator hHM
            (e (ψ n) : ℝ) (e (ψ n)).property.1 α (u (ψ n)).val (q (ψ n)))
            atTop (𝓝 0) := by
  obtain ⟨ψ, hψ, hεψ, hεposψ, qLimit, hqψ, hqNe, hscale, hinterior⟩ :=
    costa_positive_weight_sequence_has_away_interior_limit hHM
      (fun n => (e n : ℝ)) (fun n => (e n).property.1) hεlim q
      thetaLimit htheta hweight
  let eψ : ℕ → CostaSmallParameter (costaUniformSequenceCutoff hHM) :=
    fun n => e (ψ n)
  let uψ : ∀ n, CostaUniformSequenceSource hHM α (eψ n) := fun n => u (ψ n)
  let qψ : ∀ n, CostaPhysicalHoleCarrier (eψ n : ℝ) := fun n => q (ψ n)
  have hweightψ : Tendsto (fun n => costaPhysicalHoleWeight hHM
      (eψ n : ℝ) (qψ n)) atTop (𝓝 thetaLimit) := by
    simpa [eψ, qψ, Function.comp_def] using hweight.comp hψ.tendsto_atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hsource
  have hsourceψ : ∀ᶠ n in atTop,
      a ≤ ‖(uψ n).val.val.1 (qψ n)‖ := by
    filter_upwards [hψ.tendsto_atTop.eventually
      (Filter.eventually_ge_atTop N)] with n hn
    exact hN (ψ n) hn
  have hresidualψ : Tendsto
      (fun n => R (eψ n) (uψ n))
      atTop (𝓝 0) := by
    simpa [eψ, uψ, Function.comp_def] using hresidual.comp hψ.tendsto_atTop
  have hJacobiBoundψ (n : ℕ) :
      ‖costaWeightedHoleJacobi hHM (eψ n : ℝ) (eψ n).property.1
        ((costaUniformSequenceParameter_lt_boundaryRadius hHM (eψ n)).trans_le
          (costaWeightedHoleBoundaryRadius_le_value hHM)) α hα (uψ n).val‖ ≤
        R (eψ n) (uψ n) := by
    simpa only [eψ, uψ] using hJacobiBound (ψ n)
  have hpde := costa_positive_weight_article_sequence_has_pointwise_pde_data
    hHM α hα R eψ uψ qψ thetaLimit htheta hweightψ a ha hsourceψ
    hJacobiBoundψ hresidualψ
  exact ⟨ψ, hψ, hεψ, qLimit, hqψ, hqNe, hscale, hinterior, hpde⟩

/-! The normalized article carrier also has the finite-dimensional
pointwise-jet extraction available directly, for use after the geometric and
PDE subsequence has been selected. -/

end SteklovLean.Costa
