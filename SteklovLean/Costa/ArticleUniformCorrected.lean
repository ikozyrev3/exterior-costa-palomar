module

public import SteklovLean.Costa.ActualGTCorrectedStep1
public import SteklovLean.Costa.IntrinsicSequenceContradiction

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter Topology
open scoped NNReal
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 500000
attribute [local instance] weightedRobinSourceNormedAddCommGroup
  weightedRobinSourceNormedSpace weightedHoleTargetNormedAddCommGroup
  weightedHoleTargetNormedSpace

/-- The intrinsic article uniform estimate under four premises: the first-order
oblique and the interior Schauder estimates, embeddedness, and the absence of an equivariant kernel. All four are
theorems of this repository. -/
theorem costa_prop_uniform_intrinsic_corrected
    (N : CostaNoEquivariantKernel)
    (I : GilbargTrudinger1983InteriorSchauder)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ e : CostaSmallParameter (costaUniformSequenceCutoff H),
        (e : ℝ) < δ → ∀ u : CostaUniformSequenceSource H α e,
          costaPhysicalHoleWeightedArticleSize H e.val e.property.1 α u.val ≤
            C * costaUniformIntrinsicArticleResidual H α hα1.le e u := by
  by_contra hno
  obtain ⟨C,hC,e,u,hunit,he,hres,hstep⟩ :=
    costa_no_uniform_intrinsic_estimate_has_step1_sequence_corrected I O H α hα hα1 hno
  let R : ∀ e : CostaSmallParameter (costaUniformSequenceCutoff H),
      CostaUniformSequenceSource H α e → ℝ :=
    fun e u => costaUniformIntrinsicArticleResidual H α hα1.le e u
  obtain ⟨c,hc,n₀,hvalue⟩ := costa_actual_contradiction_sequence_weighted_value_nonvanishing
    H α hα1.le R e u hunit hres C hC hstep
  have hreading : ∀ᶠ n in atTop, ∃ z : costaPhysicalHoleInteriorLift (e n).val,
      c/2 ≤ ‖(u n).val.val.1 (costaPhysicalHoleInteriorReading (e n).val z)‖ := by
    filter_upwards [Filter.eventually_ge_atTop n₀] with n hn
    obtain ⟨q,hq⟩ := hvalue n hn
    have hnormal : (e n).val < costaBoundaryNormalRadius H :=
      (costaUniformSequenceParameter_lt_boundaryRadius H (e n)).trans_le
        ((costaWeightedHoleBoundaryRadius_le_Robin H).trans
          (costaWeightedRobinOperatorRadius_le H))
    exact costa_actual_source_nonvanishing_has_interior_reading H (e n).val (e n).property.1
      hnormal α (u n).val c hc q hq
  exact costa_intrinsic_nonvanishing_unit_sequence_contradicts_nayatani N H α hα1.le
    (by exact_mod_cast hα) e u hunit he hres (c/2) (by positivity) hreading

theorem costa_prop_uniform_article_norm_estimate_corrected
    (hN : CostaNoEquivariantKernel)
    (hGTInterior : GilbargTrudinger1983InteriorSchauder)
    (hGTBoundary : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (hαpos : 0 < (α : ℝ)) (hα : α ≤ 1) (hαlt1 : α < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ e : CostaSmallParameter (costaUniformSequenceCutoff hHM),
        (e : ℝ) < δ →
        ∀ u : CostaUniformSequenceSource hHM α e,
          costaPhysicalHoleWeightedArticleSize hHM e.val e.property.1 α u.val ≤
            C * (costaPhysicalHoleHolderTargetSumSize hHM e.val α
              (costaWeightedHoleJacobi hHM e.val e.property.1
                ((costaUniformSequenceParameter_lt_boundaryRadius hHM e).trans_le
                  (costaWeightedHoleBoundaryRadius_le_value hHM)) α hα u.val) +
              costaActualGTArticleRobinZData hHM e.val e.property.1
                ((costaUniformSequenceParameter_lt_boundaryRadius hHM e).trans_le
                  (costaWeightedHoleBoundaryRadius_le_Robin hHM)) α hα u.val) := by
  obtain ⟨δ, C, hδ, hC, hbound⟩ :=
    costa_prop_uniform_intrinsic_corrected
      hN hGTInterior hGTBoundary hHM α (by exact_mod_cast hαpos) hαlt1
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro e hsmall u
  let hεvalue := (costaUniformSequenceParameter_lt_boundaryRadius hHM e).trans_le
    (costaWeightedHoleBoundaryRadius_le_value hHM)
  let hεop := (costaUniformSequenceParameter_lt_boundaryRadius hHM e).trans_le
    (costaWeightedHoleBoundaryRadius_le_Robin hHM)
  let J := costaWeightedHoleJacobi hHM e.val e.property.1 hεvalue α hα u.val
  let Z := costaActualGTArticleRobinZData hHM e.val e.property.1 hεop α hα u.val
  have hbase := hbound e hsmall u
  change costaPhysicalHoleWeightedArticleSize hHM e.val e.property.1 α u.val ≤
    C * (‖J‖ + Z) at hbase
  have hY : ‖J‖ ≤ costaPhysicalHoleHolderTargetSumSize hHM e.val α J :=
    (costaPhysicalHoleHolderTargetSumSize_comparison hHM e.val α J).1
  calc
    costaPhysicalHoleWeightedArticleSize hHM e.val e.property.1 α u.val ≤
        C * (‖J‖ + Z) := hbase
    _ ≤ C * (costaPhysicalHoleHolderTargetSumSize hHM e.val α J + Z) :=
      mul_le_mul_of_nonneg_left (add_le_add hY le_rfl) hC.le


end SteklovLean.Costa
