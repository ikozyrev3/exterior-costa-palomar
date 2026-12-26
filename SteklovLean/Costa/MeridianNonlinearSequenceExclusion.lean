module

public import SteklovLean.Costa.IntrinsicSequenceContradiction
public import SteklovLean.Costa.MeridianNonlinearContradictionSequence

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

/-- Nondegeneracy excludes an equivariant small nonlinear solution sequence
whose hole radius is negligible relative to its source norm. -/
theorem costaMeridian_no_normalized_nonlinear_bad_sequence
    (hN : CostaNoEquivariantKernel) (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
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
    False := by
  obtain ⟨hunit,hres,c,hc,hvalue⟩ :=
    costaMeridian_normalized_nonlinear_sequence_compactness_data H D ha α hα hα1 O I
      e u hu0 he hu hratio hsolution
  exact costa_intrinsic_nonvanishing_unit_sequence_contradicts_nayatani hN H α hα1.le
    (by exact_mod_cast hα) e (fun n => ‖u n‖⁻¹ • u n) hunit he hres c hc hvalue

end SteklovLean.Costa
