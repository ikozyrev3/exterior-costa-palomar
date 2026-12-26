module

public import SteklovLean.Costa.MeridianNonlinearNonvanishing
public import SteklovLean.Costa.MeridianNormalizedIntrinsicResidual

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Manifold Metric Filter Topology
open scoped Manifold ContDiff NNReal RealInnerProductSpace
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false
attribute [local instance] weightedRobinSourceNormedAddCommGroup
  weightedRobinSourceNormedSpace weightedHoleTargetNormedAddCommGroup
  weightedHoleTargetNormedSpace

/-- A small equivariant nonlinear solution sequence with hole radius negligible
relative to its norm gives unit sources with vanishing intrinsic Jacobi--Robin
residual and uniformly nonvanishing interior values. -/
theorem costaMeridian_normalized_nonlinear_sequence_residual
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (e : ℕ → CostaSmallParameter (costaUniformSequenceCutoff H))
    (u : ∀ n, CostaUniformSequenceSource H α (e n))
    (hu0 : ∀ n, 0 < ‖u n‖)
    (he : Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0))
    (hu : Tendsto (fun n => ‖u n‖) atTop (𝓝 0))
    (hratio : Tendsto (fun n => (e n : ℝ)/‖u n‖) atTop (𝓝 0))
    (hsolution : ∀ n, ∀ hatlas : (e n : ℝ) < costaExteriorAtlasRadius H,
      letI := costaExteriorChartedSpace H (e n).val (e n).property.1 hatlas
      letI := costaExteriorChartedSpace_isManifold H (e n).val (e n).property.1 hatlas
      (∀ x : costaCarrierRegularSet (e n).val,
        costaWeightedHoleJacobiContinuousOperator H (e n).val (e n).property.1 α (u n).val x.val +
          costaRegularCarrierResidual D H (e n).val (e n).property.1 α (u n).val x = 0) ∧
      (∀ p : costaRegularExteriorSet (e n).val, SurfaceModel.IsBoundaryPoint p →
        costaChallengeTransportedEquation D
          (fun q : costaRegularExteriorSet (e n).val => D.position q.val)
          (fun q : costaRegularExteriorSet (e n).val => D.normal q.val)
          (fun q : costaRegularExteriorSet (e n).val =>
            costaChallengeWeightedValue H (e n).val (e n).property.1 α (u n).val q.val)
          (fun q : costaRegularExteriorSet (e n).val => D.theta q.val) p)) :
    (∀ n, ‖(‖u n‖⁻¹ • u n)‖ = 1) ∧
    Tendsto (fun n => costaUniformIntrinsicArticleResidual H α hα1.le (e n)
      (‖u n‖⁻¹ • u n)) atTop (𝓝 0) := by
  obtain ⟨η,hη,δ,hδ,M,hM,K,hK,B,hB,hres⟩ :=
    costaMeridian_normalized_solution_intrinsic_residual_bound H D ha α hα1.le
  have hsmallE : ∀ᶠ n in atTop, (e n : ℝ) < δ := he.eventually (Iio_mem_nhds hδ)
  have hatlas : ∀ᶠ n in atTop, (e n : ℝ) < costaExteriorAtlasRadius H :=
    he.eventually (Iio_mem_nhds (costaExteriorAtlasRadius_pos H))
  have hsmallU : ∀ᶠ n in atTop, ‖u n‖ ≤ η :=
    (hu.eventually (Iio_mem_nhds hη)).mono fun _ h => h.le
  have hupper : ∀ᶠ n in atTop,
      costaUniformIntrinsicArticleResidual H α hα1.le (e n) (‖u n‖⁻¹ • u n) ≤
        M*‖u n‖ + K*((e n : ℝ)/‖u n‖) + B*(e n : ℝ)^2 := by
    filter_upwards [hsmallE,hatlas,hsmallU] with n hn ha' hu'
    have hs := hsolution n ha'
    exact hres (e n) hn ha' (u n) (hu0 n) hu' hs.1 hs.2
  have h1 : Tendsto (fun n => M*‖u n‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds.mul hu)
  have h2 : Tendsto (fun n => K*((e n : ℝ)/‖u n‖)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds.mul hratio)
  have h3 : Tendsto (fun n => B*(e n : ℝ)^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero] using
      (tendsto_const_nhds.mul (he.pow 2))
  have hmajorant : Tendsto (fun n => M*‖u n‖ + K*((e n : ℝ)/‖u n‖) + B*(e n : ℝ)^2)
      atTop (𝓝 0) := by
    simpa only [zero_add] using (h1.add h2).add h3
  constructor
  · intro n
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hu0 n)), inv_mul_cancel₀ (ne_of_gt (hu0 n))]
  · exact squeeze_zero' (Eventually.of_forall fun n =>
      costaUniformIntrinsicArticleResidual_nonneg H α hα1.le (e n) _) hupper hmajorant

theorem costaMeridian_normalized_nonlinear_sequence_nonvanishing
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (I : GilbargTrudinger1983InteriorSchauder)
    (e : ℕ → CostaSmallParameter (costaUniformSequenceCutoff H))
    (u : ∀ n, CostaUniformSequenceSource H α (e n))
    (hu0 : ∀ n, 0 < ‖u n‖)
    (he : Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0))
    (hu : Tendsto (fun n => ‖u n‖) atTop (𝓝 0))
    (hratio : Tendsto (fun n => (e n : ℝ)/‖u n‖) atTop (𝓝 0))
    (hsolution : ∀ n, ∀ hatlas : (e n : ℝ) < costaExteriorAtlasRadius H,
      letI := costaExteriorChartedSpace H (e n).val (e n).property.1 hatlas
      letI := costaExteriorChartedSpace_isManifold H (e n).val (e n).property.1 hatlas
      (∀ x : costaCarrierRegularSet (e n).val,
        costaWeightedHoleJacobiContinuousOperator H (e n).val (e n).property.1 α (u n).val x.val +
          costaRegularCarrierResidual D H (e n).val (e n).property.1 α (u n).val x = 0) ∧
      (∀ p : costaRegularExteriorSet (e n).val, SurfaceModel.IsBoundaryPoint p →
        costaChallengeTransportedEquation D
          (fun q : costaRegularExteriorSet (e n).val => D.position q.val)
          (fun q : costaRegularExteriorSet (e n).val => D.normal q.val)
          (fun q : costaRegularExteriorSet (e n).val =>
            costaChallengeWeightedValue H (e n).val (e n).property.1 α (u n).val q.val)
          (fun q : costaRegularExteriorSet (e n).val => D.theta q.val) p)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ∃ z : costaPhysicalHoleInteriorLift (e n).val,
        c ≤ ‖((‖u n‖⁻¹ • u n).val.val.1)
          (costaPhysicalHoleInteriorReading (e n).val z)‖ := by
  obtain ⟨η',hη',δ',hδ',B',hB',hselect⟩ :=
    costaMeridian_large_solution_has_normalized_interior_nonvanishing H D ha α hα hα1 O I
  have hsmallE' : ∀ᶠ n in atTop, (e n : ℝ) < δ' := he.eventually (Iio_mem_nhds hδ')
  have hatlas : ∀ᶠ n in atTop, (e n : ℝ) < costaExteriorAtlasRadius H :=
    he.eventually (Iio_mem_nhds (costaExteriorAtlasRadius_pos H))
  have hsmallU' : ∀ᶠ n in atTop, ‖u n‖ < η' := hu.eventually (Iio_mem_nhds hη')
  have hsmallRatio : ∀ᶠ n in atTop, (e n : ℝ)/‖u n‖ < 1/(2*B') :=
    hratio.eventually (Iio_mem_nhds (by positivity))
  refine ⟨1/(4*B'),by positivity,?_⟩
  filter_upwards [hsmallE',hatlas,hsmallU',hsmallRatio] with n hn ha' hu' hratio'
  let hop := (costaUniformSequenceParameter_lt_boundaryRadius H (e n)).trans_le
    (costaWeightedHoleBoundaryRadius_le_Robin H)
  let hnormal := hop.trans_le (costaWeightedRobinOperatorRadius_le H)
  let htarget := (costaUniformSequenceParameter_lt_boundaryRadius H (e n)).trans_le
    (costaWeightedHoleBoundaryRadius_le_value H)
  have hscale := costaUniformSequenceParameter_lt_articleScaleRadius H (e n)
  have hlarge : 2*B'*(e n : ℝ) ≤ ‖u n‖ := by
    have hr' : 2*B'*((e n : ℝ)/‖u n‖) < 1 := by
      have hh := (lt_div_iff₀ (by positivity : 0 < 2*B')).mp hratio'
      nlinarith only [hh]
    have hm := mul_lt_mul_of_pos_right hr' (hu0 n)
    have heq : (2*B'*((e n : ℝ)/‖u n‖))*‖u n‖ = 2*B'*(e n : ℝ) := by
      calc
        _ = 2*B'*(((e n : ℝ)/‖u n‖)*‖u n‖) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ (ne_of_gt (hu0 n))]
    rw [heq] at hm
    simpa only [one_mul] using hm.le
  have hs := hsolution n ha'
  obtain ⟨z,hz⟩ := hselect (e n).val (e n).property.1 hn ha' (e n).property.2
    hnormal hscale htarget (u n).val hu' hs.1 hs.2 hlarge
  have hnorm : ‖(u n).val‖ = ‖u n‖ := rfl
  rw [hnorm] at hz
  exact ⟨z, by simpa only [Submodule.coe_smul] using hz⟩

theorem costaMeridian_normalized_nonlinear_sequence_compactness_data
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (I : GilbargTrudinger1983InteriorSchauder)
    (e : ℕ → CostaSmallParameter (costaUniformSequenceCutoff H))
    (u : ∀ n, CostaUniformSequenceSource H α (e n))
    (hu0 : ∀ n, 0 < ‖u n‖)
    (he : Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0))
    (hu : Tendsto (fun n => ‖u n‖) atTop (𝓝 0))
    (hratio : Tendsto (fun n => (e n : ℝ)/‖u n‖) atTop (𝓝 0))
    (hsolution : ∀ n, ∀ hatlas : (e n : ℝ) < costaExteriorAtlasRadius H,
      letI := costaExteriorChartedSpace H (e n).val (e n).property.1 hatlas
      letI := costaExteriorChartedSpace_isManifold H (e n).val (e n).property.1 hatlas
      (∀ x : costaCarrierRegularSet (e n).val,
        costaWeightedHoleJacobiContinuousOperator H (e n).val (e n).property.1 α (u n).val x.val +
          costaRegularCarrierResidual D H (e n).val (e n).property.1 α (u n).val x = 0) ∧
      (∀ p : costaRegularExteriorSet (e n).val, SurfaceModel.IsBoundaryPoint p →
        costaChallengeTransportedEquation D
          (fun q : costaRegularExteriorSet (e n).val => D.position q.val)
          (fun q : costaRegularExteriorSet (e n).val => D.normal q.val)
          (fun q : costaRegularExteriorSet (e n).val =>
            costaChallengeWeightedValue H (e n).val (e n).property.1 α (u n).val q.val)
          (fun q : costaRegularExteriorSet (e n).val => D.theta q.val) p)) :
    (∀ n, ‖(‖u n‖⁻¹ • u n)‖ = 1) ∧
    Tendsto (fun n => costaUniformIntrinsicArticleResidual H α hα1.le (e n)
      (‖u n‖⁻¹ • u n)) atTop (𝓝 0) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ∃ z : costaPhysicalHoleInteriorLift (e n).val,
        c ≤ ‖((‖u n‖⁻¹ • u n).val.val.1)
          (costaPhysicalHoleInteriorReading (e n).val z)‖ := by
  obtain ⟨hunit,hres⟩ := costaMeridian_normalized_nonlinear_sequence_residual
    H D ha α hα hα1 e u hu0 he hu hratio hsolution
  obtain ⟨c,hc,hvalue⟩ := costaMeridian_normalized_nonlinear_sequence_nonvanishing
    H D ha α hα hα1 O I e u hu0 he hu hratio hsolution
  exact ⟨hunit,hres,c,hc,hvalue⟩

end SteklovLean.Costa
