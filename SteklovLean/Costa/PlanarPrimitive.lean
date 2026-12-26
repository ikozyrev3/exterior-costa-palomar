module

public import SteklovLean.Costa.PlanarPole
public import SteklovLean.Costa.WeierstrassPrimitive

@[expose] public section

/-! Removing the actual primitive's zero-lattice summand at the planar puncture. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Set Filter
open scoped Topology

/-- The convergent primitive series with its unique pole term at zero removed. -/
def wpPlanarPrimitiveSummand (l : squareLattice) (z : ℂ) : ℂ :=
  if (l : ℂ) = 0 then 0 else wpPrimitiveSummand l z

def wpPlanarPrimitive (z : ℂ) : ℂ := ∑' l : squareLattice, wpPlanarPrimitiveSummand l z

lemma hasSumLocallyUniformly_wpPlanarPrimitive :
    HasSumLocallyUniformly wpPlanarPrimitiveSummand wpPlanarPrimitive := by
  refine squarePeriods.hasSumLocallyUniformly_aux wpPlanarPrimitiveSummand
    (fun r l => 2 * r ^ 2 * ‖(l : ℂ)‖ ^ (-3 : ℝ))
    (fun _ _ => (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) ?_
  intro r hr
  refine eventually_atTop.mpr ⟨2 * r, ?_⟩
  rintro _ h z hz l rfl
  unfold wpPlanarPrimitiveSummand
  split_ifs
  · simp only [norm_zero]
    positivity
  · exact wpPrimitiveSummand_bound r hr z hz l h

lemma hasDerivAt_wpPlanarPrimitiveSummand (l : squareLattice) {z : ℂ}
    (hz : z ∈ ((squarePeriods.lattice : Set ℂ) \ {0})ᶜ) :
    HasDerivAt (wpPlanarPrimitiveSummand l)
      (if (l : ℂ) = 0 then 0 else 1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2) z := by
  by_cases hl : (l : ℂ) = 0
  · convert! hasDerivAt_const z (0 : ℂ) using 1
    · funext w; simp [wpPlanarPrimitiveSummand, hl]
    · simp [hl]
  · have hn : z - l ≠ 0 := by
      intro he
      have he' : z = l := sub_eq_zero.mp he
      exact hz ⟨he' ▸ l.property, by simpa [he'] using hl⟩
    have h := ((((hasDerivAt_id z).sub_const (l : ℂ)).inv hn).neg.sub
      ((hasDerivAt_id z).div_const ((l : ℂ) ^ 2))).sub_const (1 / (l : ℂ))
    convert! h using 1
    · funext w; simp [wpPlanarPrimitiveSummand, hl, wpPrimitiveSummand, div_eq_mul_inv]
    · simp only [ite_eq_right hl, id_eq]
      ring

lemma hasDerivAt_wpPlanarPrimitive {z : ℂ} (hz : z ∈ ((squarePeriods.lattice : Set ℂ) \ {0})ᶜ) :
    HasDerivAt wpPlanarPrimitive (costaWpRegularPart z) z := by
  apply hasDerivAt_of_tendstoLocallyUniformlyOn squarePeriods.isOpen_compl_lattice_sdiff
    (squarePeriods.hasSumLocallyUniformly_weierstrassPExcept 0).tendstoLocallyUniformlyOn
  · exact Eventually.of_forall fun s w hw =>
      HasDerivAt.fun_sum fun l _ => hasDerivAt_wpPlanarPrimitiveSummand l hw
  · intro w _
    exact hasSumLocallyUniformly_wpPlanarPrimitive.hasSum
  · exact hz

lemma analyticAt_wpPlanarPrimitive : AnalyticAt ℂ wpPlanarPrimitive 0 := by
  have hd : DifferentiableOn ℂ wpPlanarPrimitive ((squarePeriods.lattice : Set ℂ) \ {0})ᶜ :=
    fun _ hz => (hasDerivAt_wpPlanarPrimitive hz).differentiableAt.differentiableWithinAt
  exact hd.analyticOnNhd squarePeriods.isOpen_compl_lattice_sdiff 0 (by simp)

lemma wpPlanarPrimitive_zero : wpPlanarPrimitive 0 = 0 := by
  unfold wpPlanarPrimitive
  calc
    _ = ∑' _ : squareLattice, (0 : ℂ) := by
      apply tsum_congr
      intro l
      by_cases hl : (l : ℂ) = 0 <;> simp [wpPlanarPrimitiveSummand, wpPrimitiveSummand, hl]
    _ = 0 := tsum_zero

lemma wpPrimitive_planar_expansion (z : ℂ) : wpPrimitive z = -1 / z + wpPlanarPrimitive z := by
  have hs := (hasSumLocallyUniformly_wpPrimitive.hasSum (x := z)).summable
  have h := hs.tsum_eq_add_tsum_ite (0 : squareLattice)
  change wpPrimitive z = _ at h
  rw [h]
  congr 1
  · simp [wpPrimitiveSummand]
  · apply tsum_congr
    intro l
    by_cases hl : l = 0
    · subst l; simp [wpPlanarPrimitiveSummand]
    · have hl' : (l : ℂ) ≠ 0 := fun he => hl (Subtype.ext he)
      simp [wpPlanarPrimitiveSummand, hl, hl']


end SteklovLean.Costa
