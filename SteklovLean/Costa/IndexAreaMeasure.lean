module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Costa.EuclideanParametrization
public import SteklovLean.Costa.IndexAreaDistortion
public import SteklovLean.Costa.IndexMeasureApproximation

@[expose] public section

/-! Nonlinear area formula for an embedded immersion, using local
linear distortion estimates and countable measure gluing. -/
noncomputable section
namespace SteklovLean.Costa
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal


/-- If an area factor is nearly constant on a measurable patch, the
density measure is bounded by the corresponding constant multiples. -/
theorem indexDensity_bounds {A : Type*} [MeasurableSpace A]
    (μ : Measure A) (j : A → ℝ≥0∞)
    (s : Set A) (hs : MeasurableSet s) (l u : ℝ≥0∞) (hl : ∀ x ∈ s, l ≤ j x)
    (hu : ∀ x ∈ s, j x ≤ u) :
    l • μ.restrict s ≤ (μ.withDensity j).restrict s ∧
      (μ.withDensity j).restrict s ≤ u • μ.restrict s := by
  rw [restrict_withDensity hs, ← withDensity_const, ← withDensity_const]
  exact ⟨withDensity_mono (ae_restrict_of_forall_mem hs hl),
    withDensity_mono (ae_restrict_of_forall_mem hs hu)⟩

/-- Compare a measure locally close to a constant multiple of a
reference measure with a continuous positive density. The local
comparison is required on all subsets of a neighborhood. -/
theorem indexAreaMeasure_eq_density {A : Type*} [TopologicalSpace A]
    [SecondCountableTopology A] [MeasurableSpace A] [OpensMeasurableSpace A]
    (μ ν : Measure A) (j : A → ℝ) (hj : Continuous j) (hjpos : ∀ x, 0 < j x)
    (h : ∀ (c : ℝ), 0 < c → c < 1 → ∀ x, ∃ U : Set A, IsOpen U ∧ x ∈ U ∧
      ∀ s ⊆ U, ENNReal.ofReal (c*j x) * μ s ≤ ν s ∧
        ν s ≤ ENNReal.ofReal (j x / c) * μ s) :
    ν = μ.withDensity (fun x ↦ ENNReal.ofReal (j x)) := by
  classical
  have hjm : Measurable (fun x ↦ ENNReal.ofReal (j x)) := hj.measurable.ennreal_ofReal
  -- Work with a slightly smaller factor in the local estimates.
  have aux (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
      ∀ x, ∃ U : Set A, IsOpen U ∧ x ∈ U ∧
        (ENNReal.ofReal c • ν).restrict U ≤ (μ.withDensity (fun x ↦ ENNReal.ofReal (j x))).restrict U ∧
        (ENNReal.ofReal c • (μ.withDensity (fun x ↦ ENNReal.ofReal (j x)))).restrict U ≤ ν.restrict U := by
    intro x
    obtain ⟨d, hd, hd1⟩ := exists_between (show Real.sqrt c < 1 from (Real.sqrt_lt' (by norm_num)).mpr (by simpa using hc1))
    have hd0 : 0 < d := (Real.sqrt_pos.2 hc).trans hd
    have hcd : c < d^2 := by nlinarith [Real.sq_sqrt hc.le, Real.sqrt_nonneg c]
    obtain ⟨V, hVo, hxV, hV⟩ := h d hd0 hd1 x
    have he : ∀ᶠ y in 𝓝 x, d * j x < j y ∧ j y < j x / d := by
      have h1 : d * j x < j x := by nlinarith [hjpos x]
      have h2 : j x < j x / d := (lt_div_iff₀ hd0).mpr (by nlinarith [hjpos x])
      exact ((continuousAt_const.eventually_lt hj.continuousAt h1).and
        (hj.continuousAt.eventually_lt continuousAt_const h2))
    obtain ⟨W, hWV, hWo, hxW⟩ := mem_nhds_iff.mp he
    refine ⟨V ∩ W, hVo.inter hWo, ⟨hxV, hxW⟩, ?_, ?_⟩
    all_goals
      apply Measure.le_iff.mpr
      intro s hs
      rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
      have hsub : s ∩ (V ∩ W) ⊆ V := fun _ hy ↦ hy.2.1
      have hsub' : s ∩ (V ∩ W) ⊆ W := fun _ hy ↦ hy.2.2
      have hmeas := hs.inter (hVo.measurableSet.inter hWo.measurableSet)
      have hloc := hV _ hsub
      have hb := indexDensity_bounds μ (fun y ↦ ENNReal.ofReal (j y))
        (s ∩ (V ∩ W)) hmeas (ENNReal.ofReal (d*j x)) (ENNReal.ofReal (j x / d))
        (fun y hy ↦ ENNReal.ofReal_le_ofReal (hWV (hsub' hy)).1.le)
        (fun y hy ↦ ENNReal.ofReal_le_ofReal (hWV (hsub' hy)).2.le)
      have hb1 := Measure.le_iff'.mp hb.1 Set.univ
      have hb2 := Measure.le_iff'.mp hb.2 Set.univ
      simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ] at hb1 hb2
    · rw [Measure.smul_apply, smul_eq_mul]
      have hnum : ENNReal.ofReal c * ENNReal.ofReal (j x / d) ≤ ENNReal.ofReal (d * j x) := by
        rw [← ENNReal.ofReal_mul hc.le]
        apply ENNReal.ofReal_le_ofReal
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hd0).mpr
        nlinarith [hjpos x]
      calc
        _ ≤ ENNReal.ofReal c * (ENNReal.ofReal (j x / d) * μ (s ∩ (V ∩ W))) :=
          mul_le_mul_right hloc.2 _
        _ = (ENNReal.ofReal c * ENNReal.ofReal (j x / d)) * _ := by ac_rfl
        _ ≤ ENNReal.ofReal (d*j x) * _ := mul_le_mul_left hnum _
        _ ≤ _ := hb1
    · rw [Measure.smul_apply, smul_eq_mul]
      have hnum : ENNReal.ofReal c * ENNReal.ofReal (j x / d) ≤ ENNReal.ofReal (d * j x) := by
        rw [← ENNReal.ofReal_mul hc.le]
        apply ENNReal.ofReal_le_ofReal
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hd0).mpr
        nlinarith [hjpos x]
      calc
        _ ≤ ENNReal.ofReal c * (ENNReal.ofReal (j x / d) * μ (s ∩ (V ∩ W))) :=
          mul_le_mul_right hb2 _
        _ = (ENNReal.ofReal c * ENNReal.ofReal (j x / d)) * _ := by ac_rfl
        _ ≤ ENNReal.ofReal (d*j x) * _ := mul_le_mul_left hnum _
        _ ≤ _ := hloc.1
  apply le_antisymm
  · apply indexMeasure_le_of_local_approx
    intro c hc
    by_cases h0 : c = 0
    · subst c
      intro x
      refine ⟨univ, isOpen_univ, mem_univ _, ?_⟩
      simp
      exact bot_le
    · have ht : c ≠ ⊤ := ne_top_of_lt (hc.trans_le le_top)
      have hp : 0 < c.toReal := ENNReal.toReal_pos h0 ht
      have hp1 : c.toReal < 1 := by
        simpa using (ENNReal.toReal_lt_toReal ht (by simp)).mpr hc
      intro x
      obtain ⟨U, hU, hx, h1, h2⟩ := aux c.toReal hp hp1 x
      exact ⟨U, hU, hx, by simpa only [ENNReal.ofReal_toReal ht] using h1⟩
  · apply indexMeasure_le_of_local_approx
    intro c hc
    by_cases h0 : c = 0
    · subst c
      intro x
      refine ⟨univ, isOpen_univ, mem_univ _, ?_⟩
      simp
      exact bot_le
    · have ht : c ≠ ⊤ := ne_top_of_lt (hc.trans_le le_top)
      have hp : 0 < c.toReal := ENNReal.toReal_pos h0 ht
      have hp1 : c.toReal < 1 := by
        simpa using (ENNReal.toReal_lt_toReal ht (by simp)).mpr hc
      intro x
      obtain ⟨U, hU, hx, h1, h2⟩ := aux c.toReal hp hp1 x
      exact ⟨U, hU, hx, by simpa only [ENNReal.ofReal_toReal ht] using h2⟩

/-- Conversion of relative length distortion to area distortion. -/
theorem indexArea_scalar_bounds (c J : ℝ) (hc : 0 < c) (hc1 : c < 1) (hJ : 0 < J)
    (m δ : ℝ≥0) (hm : 0 < m) (hδm : δ < m) (hratio : (δ : ℝ) / m = 1 - Real.sqrt c) :
    ENNReal.ofReal (c * J) ≤ ((1 - δ / m : ℝ≥0) : ℝ≥0∞)^(2 : ℝ) * ENNReal.ofReal J ∧
    ((1 + δ / m : ℝ≥0) : ℝ≥0∞)^(2 : ℝ) * ENNReal.ofReal J ≤ ENNReal.ofReal (J / c) := by
  have hc' : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hc'' : Real.sqrt c < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by simpa using hc1)
  have hsq : (Real.sqrt c)^2 = c := Real.sq_sqrt hc.le
  have hlo : ENNReal.ofReal (c * J) ≤
      ((1 - δ / m : ℝ≥0) : ℝ≥0∞)^(2 : ℝ) * ENNReal.ofReal (J) := by
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow
      (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [NNReal.coe_sub (div_le_one hm |>.mpr hδm.le), NNReal.coe_one, NNReal.coe_div, hratio]
    nlinarith [hJ]
  have hhi : ((1 + δ / m : ℝ≥0) : ℝ≥0∞)^(2 : ℝ) * ENNReal.ofReal (J) ≤
      ENNReal.ofReal (J / c) := by
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow
      (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [NNReal.coe_add, NNReal.coe_one, NNReal.coe_div, hratio]
    -- (2 - sqrt c)^2 ≤ 1/c on (0,1).
    apply (le_div_iff₀ hc).mpr
    have he : (2 - Real.sqrt c)^2 * c ≤ 1 := by
      have h1 : 0 ≤ 1 - (2 - Real.sqrt c) * Real.sqrt c := by
        nlinarith [sq_nonneg (1 - Real.sqrt c)]
      have h2 : 0 ≤ (2 - Real.sqrt c) * Real.sqrt c := mul_nonneg (by linarith) hc'.le
      nlinarith [sq_nonneg (1 - (2 - Real.sqrt c) * Real.sqrt c)]
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (hJ).le]
  exact ⟨hlo, hhi⟩


/-- Area formula on a measurable coordinate domain. The derivative and
normal determinant are evaluated in the ambient plane. -/
theorem indexAreaMeasure_of_measurable_embedding (D : Set ℂ) (hD : MeasurableSet D)
    (F : ℂ → CostaAmbient) (hF : ∀ x ∈ D, ContDiffAt ℝ 1 F x)
    (hE : MeasurableEmbedding (fun x : D ↦ F x))
    (j : D → ℝ) (hj : Continuous j) (hjpos : ∀ x, 0 < j x)
    (hn : ∀ x : D, ((fderiv ℝ F x).toLinearMap.normDet : ℝ) = j x)
    (hmin : ∀ x : D, ∃ m : ℝ≥0, 0 < m ∧ ∀ v : ℂ, (m : ℝ) * ‖v‖ ≤ ‖fderiv ℝ F x v‖) :
    Measure.comap (fun x : D ↦ F x) (Measure.euclideanHausdorffMeasure 2) =
      (Measure.comap (Subtype.val : D → ℂ) (Measure.euclideanHausdorffMeasure 2)).withDensity
        (fun x ↦ ENNReal.ofReal (j x)) := by
  apply indexAreaMeasure_eq_density _ _ j hj hjpos
  intro c hc hc1 x
  obtain ⟨m, hm, hL⟩ := hmin x
  have hc' : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hc'' : Real.sqrt c < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by simpa using hc1)
  let δ : ℝ≥0 := ⟨(1 - Real.sqrt c) * (m : ℝ), by positivity⟩
  have hδ : 0 < δ := by
    change 0 < (1 - Real.sqrt c) * (m : ℝ)
    positivity
  have hδm : δ < m := by
    change (1 - Real.sqrt c) * (m : ℝ) < m
    have hm' : 0 < (m : ℝ) := hm
    nlinarith
  have hratio : (δ : ℝ) / m = 1 - Real.sqrt c := by
    change ((1 - Real.sqrt c) * (m : ℝ)) / m = _
    exact mul_div_cancel_right₀ _ (by exact_mod_cast hm.ne')
  obtain ⟨r, hr, hh⟩ := indexEuclideanHausdorff_image_local F x.val (hF _ x.property)
    m δ hδ hδm hL
  have he : ∀ᶠ y in 𝓝 x, j x * Real.sqrt c < j y ∧ j y < j x / Real.sqrt c := by
    have h1 : j x * Real.sqrt c < j x := by nlinarith [hjpos x]
    have h2 : j x < j x / Real.sqrt c := (lt_div_iff₀ hc').mpr (by nlinarith [hjpos x])
    exact ((continuousAt_const.eventually_lt hj.continuousAt h1).and
      (hj.continuousAt.eventually_lt continuousAt_const h2))
  obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.mp he
  refine ⟨(Subtype.val ⁻¹' Metric.ball x.val r) ∩ U,
    (Metric.isOpen_ball.preimage continuous_subtype_val).inter hUo,
    ⟨Metric.mem_ball_self hr, hxU⟩, ?_⟩
  intro s hs
  have ha := hh (Subtype.val '' s) (by
    rintro y ⟨z, hz, rfl⟩
    exact (hs hz).1) 2
  norm_num only [Nat.cast_ofNat] at ha
  have ht : (Measure.euclideanHausdorffMeasure 2) ((fderiv ℝ F x.val) '' (Subtype.val '' s)) =
      ENNReal.ofReal (j x) * (Measure.euclideanHausdorffMeasure 2) (Subtype.val '' s) := by
    have hh' := (fderiv ℝ F x.val).toLinearMap.euclideanHausdorffMeasure_image (Subtype.val '' s)
    rw [Complex.finrank_real_complex, hn x] at hh'
    exact hh'
  rw [ht, Set.image_image] at ha
  rw [hE.comap_apply, (MeasurableEmbedding.subtype_coe hD).comap_apply]
  obtain ⟨hlo, hhi⟩ := indexArea_scalar_bounds c (j x) hc hc1 (hjpos x) m δ hm hδm hratio
  constructor
  · exact (mul_le_mul_left hlo _).trans (by simpa only [mul_assoc] using ha.1)
  · exact (by simpa only [mul_assoc] using ha.2 : _ ≤ _).trans (mul_le_mul_left hhi _)


end SteklovLean.Costa
