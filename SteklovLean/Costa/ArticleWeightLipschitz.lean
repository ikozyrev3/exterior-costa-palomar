module

public import SteklovLean.Costa.WeightedBoundaryHolderReadings

@[expose] public section

/-! The actual Costa article weight is globally Lipschitz on the flat
parameter torus, with a constant independent of the physical-hole radius. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1600000
namespace SteklovLean.Costa
open Filter Metric Set Manifold
open scoped Topology ContDiff Manifold NNReal
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
attribute [local instance] boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace

lemma costaTorusPositionNorm_locally_lipschitz
    (q : CostaParameterTorus) (hq : q ∈ costaRegularTorusDomain) :
    ∃ U : Set CostaParameterTorus, IsOpen U ∧ q ∈ U ∧
      ∃ K : ℝ≥0, LipschitzOnWith K costaTorusPositionNorm U := by
  let G : CostaParameterTorus → CostaAmbient :=
    fun x => costaAmbientCoordinates (costaTorusParametrization x)
  have hGtop : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, CostaAmbient) ∞ G q := by
    exact costaAmbientCoordinates.toContinuousLinearMap.contDiff.comp_contMDiffAt
      (contMDiffAt_costaTorusParametrization hq)
  have hG : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, CostaAmbient) 1 G q :=
    hGtop.of_le (by norm_num)
  obtain ⟨U, hU, hqU, K, hK⟩ := costaTorus_contMDiffAt_locally_lipschitz G q hG
  refine ⟨U, hU, hqU, K, ?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  change dist ‖G x‖ ‖G y‖ ≤ (K : ℝ) * dist x y
  calc
    dist ‖G x‖ ‖G y‖ ≤ dist (G x) (G y) := dist_norm_norm_le _ _
    _ ≤ (K : ℝ) * dist x y := hK.dist_le_mul x hx y hy

lemma costaArticleSaddleWeight_locally_lipschitz
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (q : CostaParameterTorus) :
    ∃ U : Set CostaParameterTorus, IsOpen U ∧ q ∈ U ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (costaArticleSaddleWeight hHM) U := by
  by_cases hq : q = costaTorusProjection omega
  · subst q
    have hreg : costaTorusProjection omega ∈ costaRegularTorusDomain :=
      (mem_costaRegularTorusDomain omega).mpr omega_mem_costaRegularParameters
    obtain ⟨U, hU, hqU, K, hK⟩ :=
      costaTorusPositionNorm_locally_lipschitz (costaTorusProjection omega) hreg
    have hgerm := costaArticleSaddleWeight_eq_position_germ hHM
    have heq : {x : CostaParameterTorus |
        costaArticleSaddleWeight hHM x = costaTorusPositionNorm x} ∈
          𝓝 (costaTorusProjection omega) := hgerm
    have hnhds : U ∩ {x : CostaParameterTorus |
        costaArticleSaddleWeight hHM x = costaTorusPositionNorm x} ∈
          𝓝 (costaTorusProjection omega) :=
      inter_mem (hU.mem_nhds hqU) heq
    obtain ⟨V, hVsub, hVopen, hqV⟩ := _root_.mem_nhds_iff.mp hnhds
    refine ⟨V, hVopen, hqV, K, ?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hx' := (hVsub hx).1
    have hy' := (hVsub hy).1
    have hxEq := (hVsub hx).2
    have hyEq := (hVsub hy).2
    rw [hxEq, hyEq]
    exact hK.dist_le_mul x hx' y hy'
  · have hq' : q ≠ costaTorusProjection omega := hq
    have hq1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1
        (costaArticleSaddleWeight hHM) q :=
      (costaArticleSaddleWeight_contMDiffAt hHM q hq').of_le (by norm_num)
    obtain ⟨U, hU, hqU, K, hK⟩ :=
      costaTorus_contMDiffAt_locally_lipschitz (costaArticleSaddleWeight hHM) q hq1
    exact ⟨U, hU, hqU, K, hK⟩

/-- The actual cutoff weight is Lipschitz across the saddle: there it agrees
with the norm of the actual position map, and away from the saddle it is
smooth. The constant is attached to the fixed article weight, not epsilon. -/
lemma costaArticleSaddleWeight_lipschitzWith
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    LipschitzWith (nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM))
      (costaArticleSaddleWeight hHM) := by
  let f := costaArticleSaddleWeightCMap hHM
  have hmem : MemHolder 1 f := by
    apply compact_memHolder_of_locally_holder 1 f
    intro q
    obtain ⟨U, hU, hqU, K, hK⟩ := costaArticleSaddleWeight_locally_lipschitz hHM q
    refine ⟨U, hU, hqU, K, ?_⟩
    change HolderOnWith K 1 (costaArticleSaddleWeight hHM) U
    exact hK.holderOnWith
  have hLip : LipschitzWith (nnHolderNorm 1 f) f :=
    holderWith_one.mp hmem.holderWith
  simpa [f, costaArticleSaddleWeightCMap] using hLip

/-- Restricting the article weight to any physical-hole carrier preserves the
same epsilon-independent Lipschitz constant. -/
lemma costaPhysicalHoleWeight_lipschitzWith
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) :
    LipschitzWith (nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM))
      (fun q : CostaPhysicalHoleCarrier ε => costaPhysicalHoleWeight hHM ε q) := by
  have htorus := costaArticleSaddleWeight_lipschitzWith hHM
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (costaArticleSaddleWeight hHM x.val)
      (costaArticleSaddleWeight hHM y.val) ≤
        (nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM) : ℝ) * dist x y
  simpa only [Subtype.dist_eq] using htorus.dist_le_mul x.val y.val


end SteklovLean.Costa
