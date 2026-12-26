module

public import SteklovLean.Costa.EndExhaustion

@[expose] public section

/-! Canonical source recovery on the three ends and injectivity outside a compact core. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Set Filter Topology
open scoped Topology

def costaTorusHorizontalPosition (q : CostaParameterTorus) : ℂ :=
  (costaTorusPosition q 0 : ℂ) + I * (costaTorusPosition q 1 : ℂ)

lemma costaTorusHorizontalPosition_coe {z : ℂ} (hz : z ∈ costaRegularParameters) :
    costaTorusHorizontalPosition (z : CostaParameterTorus) = costaHorizontalPosition z := by
  rw [costaTorusHorizontalPosition, costaTorusPosition_coe hz]
  rfl

def costaEndHeightFamily (i : Fin 3) : CostaEndPlane → ℝ :=
  ![costaPlanarEndHeight, costaLowerEndHeight, costaUpperEndHeight] i

def costaEndParameterFamily (i : Fin 3) : ℂ → ℂ :=
  ![costaPlanarGraphParameter, (fun u => 1 / 2 + costaHalfGraphDisplacement u), costaUpperGraphParameter] i

/-- An actual point is recovered from its horizontal coordinate on one actual end. -/
def costaEndSourceProperty (R : ℝ) (q : CostaParameterTorus) : Prop :=
  R ≤ ‖costaTorusHorizontalPosition q‖ ∧ ∃ i : Fin 3,
    q = ((costaEndParameterFamily i (costaTorusHorizontalPosition q) : ℂ) : CostaParameterTorus) ∧
    costaTorusPosition q = costaEndGraphPoint (costaEndHeightFamily i)
      (costaEndPlaneCoordinate.symm (costaTorusHorizontalPosition q))

lemma costa_cover_eventually_sourceProperty (a : ℂ) (i : Fin 3) (R : ℝ)
    (hn : Tendsto (fun w : ℂ => ‖costaHorizontalPosition (a + w)‖) (𝓝[≠] 0) atTop)
    (hrec : ∀ᶠ w in 𝓝[≠] (0 : ℂ), costaEndParameterFamily i (costaHorizontalPosition (a + w)) = a + w)
    (hh : ∀ᶠ w in 𝓝[≠] (0 : ℂ), costaEndHeightFamily i
      (costaEndPlaneCoordinate.symm (costaHorizontalPosition (a + w))) = costaVerticalLogPotential (a + w)) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), a + w ∈ costaRegularParameters →
      costaEndSourceProperty R ((a + w : ℂ) : CostaParameterTorus) := by
  filter_upwards [tendsto_atTop.1 hn R, hrec, hh] with w hn hrec hh hreg
  unfold costaEndSourceProperty
  rw [costaTorusHorizontalPosition_coe hreg, costaTorusPosition_coe hreg]
  exact ⟨hn, i, by rw [hrec], costaEuclideanCover_eq_endGraph hh⟩

lemma costaEndSourceProperty_eventually (R : ℝ) {q : CostaParameterTorus}
    (hq : q ∉ costaRegularTorusDomain) :
    ∀ᶠ r in 𝓝[costaRegularTorusDomain] q, costaEndSourceProperty R r := by
  by_cases h0 : q = 0
  · subst q
    apply costa_torus_eventually_of_cover 0 (by simp [costaRegularTorusDomain])
    apply costa_cover_eventually_sourceProperty 0 0 R
    · simpa only [zero_add] using tendsto_norm_costaHorizontalPosition_planar
    · simpa [costaEndParameterFamily] using costaPlanarGraphParameter_horizontal_eventually_left_inverse
    · simpa [costaEndHeightFamily, costaPlanarEndHeight] using
        costaPlanarGraphHeight_eventually_left_readout
  by_cases hhalf : q = ((1 / 2 : ℂ) : CostaParameterTorus)
  · subst q
    apply costa_torus_eventually_of_cover (1 / 2) (by simp [costaRegularTorusDomain])
    apply costa_cover_eventually_sourceProperty (1 / 2) 1 R tendsto_norm_costaHorizontalPosition_half
    · filter_upwards [costaHalfGraphDisplacement_eventually_left_inverse] with w hw
      change 1 / 2 + costaHalfGraphDisplacement (costaHorizontalPosition (1 / 2 + w)) = 1 / 2 + w
      rw [hw]
    · simpa [costaEndHeightFamily, costaLowerEndHeight] using costaHalfGraphHeight_eventually_left_readout
  by_cases hIhalf : q = ((I / 2 : ℂ) : CostaParameterTorus)
  · subst q
    apply costa_torus_eventually_of_cover (I / 2) (by simp [costaRegularTorusDomain])
    apply costa_cover_eventually_sourceProperty (I / 2) 2 R tendsto_norm_costaHorizontalPosition_I_half
    · exact costaUpperGraphParameter_eventually_left_inverse
    · simpa [costaEndHeightFamily, costaUpperEndHeight] using costaUpperGraphHeight_eventually_left_readout
  exact (hq ⟨h0, hhalf, hIhalf⟩).elim

lemma exists_costa_compact_core_source_recovery (R : ℝ) :
    ∃ K : Set costaRegularTorusOpen, IsCompact K ∧ ∀ q : costaRegularTorusOpen, q ∉ K →
      costaEndSourceProperty R q := by
  convert! exists_compact_core_of_boundary_eventually
    (fun _ hq => costaEndSourceProperty_eventually R hq) using 1


end SteklovLean.Costa
