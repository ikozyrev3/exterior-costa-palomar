module

public import SteklovLean.Costa.MeridianNonlinearSequenceExclusion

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

/-- The actual interior equation and transported boundary condition for an
article-equivariant weighted source at the given physical hole. -/
def CostaMeridianEquivariantSolution
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground) (α : ℝ≥0)
    (e : CostaSmallParameter (costaUniformSequenceCutoff H))
    (u : CostaUniformSequenceSource H α e) : Prop :=
  ∀ hatlas : e.val < costaExteriorAtlasRadius H,
    letI := costaExteriorChartedSpace H e.val e.property.1 hatlas
    letI := costaExteriorChartedSpace_isManifold H e.val e.property.1 hatlas
    (∀ x : costaCarrierRegularSet e.val,
      costaWeightedHoleJacobiContinuousOperator H e.val e.property.1 α u.val x.val +
        costaRegularCarrierResidual D H e.val e.property.1 α u.val x = 0) ∧
    (∀ p : costaRegularExteriorSet e.val, SurfaceModel.IsBoundaryPoint p →
      costaChallengeTransportedEquation D
        (fun q : costaRegularExteriorSet e.val => D.position q.val)
        (fun q : costaRegularExteriorSet e.val => D.normal q.val)
        (fun q : costaRegularExteriorSet e.val =>
          costaChallengeWeightedValue H e.val e.property.1 α u.val q.val)
        (fun q : costaRegularExteriorSet e.val => D.theta q.val) p)

/-- Uniform O(ε) bound in the actual full weighted source norm for all
sufficiently small equivariant nonlinear solutions, under the premises of embeddedness,
the absence of an equivariant kernel, and the boundary and interior Schauder estimates. -/
theorem costaMeridian_nonlinear_solution_uniform_bound
    (hN : CostaNoEquivariantKernel) (H : HoffmanMeeks1985CostaEmbeddedness)
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (I : GilbargTrudinger1983InteriorSchauder) :
    ∃ η > 0, ∃ δ > 0, ∃ C > 0,
      ∀ e : CostaSmallParameter (costaUniformSequenceCutoff H), (e : ℝ) < δ →
      ∀ u : CostaUniformSequenceSource H α e, ‖u‖ < η →
      CostaMeridianEquivariantSolution H D α e u → ‖u‖ ≤ C*(e : ℝ) := by
  by_contra hno
  have hbad (n : ℕ) : ∃ e : CostaSmallParameter (costaUniformSequenceCutoff H),
      (e : ℝ) < 1/((n:ℝ)+1) ∧ ∃ u : CostaUniformSequenceSource H α e,
        ‖u‖ < 1/((n:ℝ)+1) ∧ CostaMeridianEquivariantSolution H D α e u ∧
        ((n:ℝ)+1)*(e:ℝ) < ‖u‖ := by
    by_contra hb
    apply hno
    refine ⟨1/((n:ℝ)+1),by positivity,1/((n:ℝ)+1),by positivity,
      (n:ℝ)+1,by positivity,?_⟩
    intro e he u hu hsol
    by_contra hfail
    exact hb ⟨e,he,u,hu,hsol,lt_of_not_ge hfail⟩
  choose e he using hbad
  choose u hu using fun n => (he n).2
  have he0 (n : ℕ) : 0 < (e n : ℝ) := (e n).property.1
  have hu0 (n : ℕ) : 0 < ‖u n‖ :=
    lt_trans (mul_pos (by positivity : 0 < (n:ℝ)+1) (he0 n)) (hu n).2.2
  have hscale : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have heLim : Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun n => (he0 n).le) (fun n => (he n).1.le) hscale
  have huLim : Tendsto (fun n => ‖u n‖) atTop (𝓝 0) :=
    squeeze_zero (fun n => norm_nonneg _) (fun n => (hu n).1.le) hscale
  have hratioBound (n : ℕ) : (e n : ℝ)/‖u n‖ ≤ 1/((n:ℝ)+1) := by
    apply (div_le_iff₀ (hu0 n)).2
    have hn : 0 < (n:ℝ)+1 := by positivity
    have hh : (e n : ℝ) ≤ ‖u n‖/((n:ℝ)+1) := by
      apply (le_div_iff₀ hn).2
      nlinarith only [(hu n).2.2]
    simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul] using hh
  have hratioLim : Tendsto (fun n => (e n : ℝ)/‖u n‖) atTop (𝓝 0) :=
    squeeze_zero (fun n => div_nonneg (he0 n).le (norm_nonneg _)) hratioBound hscale
  apply costaMeridian_no_normalized_nonlinear_bad_sequence hN H D ha α hα hα1 O I
    e u hu0 heLim huLim hratioLim
  intro n hatlas
  exact (hu n).2.1 hatlas

/-- The same uniform estimate stated with the actual equations and a cutoff
inside the exterior atlas radius. -/
theorem costaMeridian_actual_nonlinear_solution_uniform_bound
    (hN : CostaNoEquivariantKernel) (H : HoffmanMeeks1985CostaEmbeddedness)
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (I : GilbargTrudinger1983InteriorSchauder) :
    ∃ η > 0, ∃ δ > 0, δ ≤ costaExteriorAtlasRadius H ∧ ∃ C > 0,
      ∀ e : CostaSmallParameter (costaUniformSequenceCutoff H),
      ∀ he : (e : ℝ) < δ,
      ∀ hatlas : e.val < costaExteriorAtlasRadius H,
      letI := costaExteriorChartedSpace H e.val e.property.1 hatlas
      letI := costaExteriorChartedSpace_isManifold H e.val e.property.1 hatlas
      ∀ u : CostaUniformSequenceSource H α e, ‖u‖ < η →
      (∀ x : costaCarrierRegularSet e.val,
        costaWeightedHoleJacobiContinuousOperator H e.val e.property.1 α u.val x.val +
          costaRegularCarrierResidual D H e.val e.property.1 α u.val x = 0) →
      (∀ p : costaRegularExteriorSet e.val, SurfaceModel.IsBoundaryPoint p →
        costaChallengeTransportedEquation D
          (fun q : costaRegularExteriorSet e.val => D.position q.val)
          (fun q : costaRegularExteriorSet e.val => D.normal q.val)
          (fun q : costaRegularExteriorSet e.val =>
            costaChallengeWeightedValue H e.val e.property.1 α u.val q.val)
          (fun q : costaRegularExteriorSet e.val => D.theta q.val) p) →
      ‖u‖ ≤ C*(e : ℝ) := by
  obtain ⟨η,hη,δ,hδ,C,hC,hestimate⟩ :=
    costaMeridian_nonlinear_solution_uniform_bound hN H D ha α hα hα1 O I
  refine ⟨η,hη,min δ (costaExteriorAtlasRadius H),
    lt_min hδ (costaExteriorAtlasRadius_pos H),min_le_right _ _,C,hC,?_⟩
  intro e he hatlas
  letI := costaExteriorChartedSpace H e.val e.property.1 hatlas
  letI := costaExteriorChartedSpace_isManifold H e.val e.property.1 hatlas
  intro u hu hres hbc
  apply hestimate e (lt_of_lt_of_le he (min_le_left _ _)) u hu
  intro hatlas'
  exact ⟨hres,hbc⟩

end SteklovLean.Costa
