module

public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.LinearAlgebra.CrossProduct
public import SteklovLean.Costa.SaddleWeierstrass

@[expose] public section

/-! An actual global primitive of wp on the complement of the square lattice. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Set Filter MeasureTheory
open scoped Topology Interval

def wpPrimitiveSummand (l : squareLattice) (z : ℂ) : ℂ :=
  -1 / (z - l) - z / (l : ℂ) ^ 2 - 1 / (l : ℂ)

def wpPrimitive (z : ℂ) : ℂ := ∑' l : squareLattice, wpPrimitiveSummand l z

lemma wpPrimitiveSummand_bound (r : ℝ) (hr : 0 < r) (z : ℂ) (hz : ‖z‖ < r)
    (l : squareLattice) (hl : 2 * r ≤ ‖(l : ℂ)‖) :
    ‖wpPrimitiveSummand l z‖ ≤ 2 * r ^ 2 * ‖(l : ℂ)‖ ^ (-3 : ℝ) := by
  have hpos : 0 < ‖(l : ℂ)‖ := by linarith
  have hlne : (l : ℂ) ≠ 0 := norm_pos_iff.mp hpos
  have hzne : z - l ≠ 0 := by
    intro he
    have : z = l := sub_eq_zero.mp he
    rw [this] at hz
    linarith
  have he : wpPrimitiveSummand l z = -z ^ 2 / ((l : ℂ) ^ 2 * (z - l)) := by
    unfold wpPrimitiveSummand
    field_simp
    ring
  calc
    _ = ‖z‖ ^ 2 / (‖(l : ℂ)‖ ^ 2 * ‖z - l‖) := by rw [he]; simp
    _ ≤ r ^ 2 / (‖(l : ℂ)‖ ^ 2 * (‖(l : ℂ)‖ / 2)) := by
      gcongr
      rw [norm_sub_rev]
      exact (show ‖(l : ℂ)‖ / 2 ≤ ‖(l : ℂ)‖ - ‖z‖ by linarith).trans (norm_sub_norm_le _ _)
    _ = 2 * r ^ 2 / ‖(l : ℂ)‖ ^ 3 := by field
    _ = _ := by norm_cast

lemma hasSumLocallyUniformly_wpPrimitive :
    HasSumLocallyUniformly wpPrimitiveSummand wpPrimitive := by
  refine squarePeriods.hasSumLocallyUniformly_aux wpPrimitiveSummand
    (fun r l ↦ 2 * r ^ 2 * ‖(l : ℂ)‖ ^ (-3 : ℝ))
    (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) ?_
  intro r hr
  refine eventually_atTop.mpr ⟨2 * r, ?_⟩
  rintro _ h z hz l rfl
  exact wpPrimitiveSummand_bound r hr z hz l h

lemma hasDerivAt_wpPrimitiveSummand {z : ℂ} (hz : z ∉ squareLattice) (l : squareLattice) :
    HasDerivAt (wpPrimitiveSummand l) (1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2) z := by
  have hn : z - l ≠ 0 := by
    intro he
    exact hz (sub_eq_zero.mp he ▸ l.property)
  have h := ((((hasDerivAt_id z).sub_const (l : ℂ)).inv hn).neg.sub
    ((hasDerivAt_id z).div_const ((l : ℂ) ^ 2))).sub_const (1 / (l : ℂ))
  convert! h using 1
  · funext w; simp [wpPrimitiveSummand, div_eq_mul_inv]
  · simp only [id_eq]
    ring

lemma hasDerivAt_wpPrimitive {z : ℂ} (hz : z ∉ squareLattice) :
    HasDerivAt wpPrimitive (wp z) z := by
  apply hasDerivAt_of_tendstoLocallyUniformlyOn squarePeriods.isClosed_lattice.isOpen_compl
    squarePeriods.hasSumLocallyUniformly_weierstrassP.tendstoLocallyUniformlyOn
  · exact Eventually.of_forall fun s w hw ↦
      HasDerivAt.fun_sum fun l _ ↦ hasDerivAt_wpPrimitiveSummand hw l
  · intro w _
    exact hasSumLocallyUniformly_wpPrimitive.hasSum
  · exact hz

lemma wpPrimitive_path_integral {a b : ℝ} {γ γ' : ℝ → ℂ}
    (hγ : ∀ t ∈ uIcc a b, HasDerivAt γ (γ' t) t)
    (hv : ContinuousOn γ' (uIcc a b))
    (hn : ∀ t ∈ uIcc a b, γ t ∉ squareLattice) :
    (∫ t in a..b, wp (γ t) * γ' t) = wpPrimitive (γ b) - wpPrimitive (γ a) := by
  have hd (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun s ↦ wpPrimitive (γ s)) (wp (γ t) * γ' t) t :=
    (hasDerivAt_wpPrimitive (hn t ht)).complexToReal_fderiv.comp_hasDerivAt t (hγ t ht)
  have hc : ContinuousOn (fun t ↦ wp (γ t)) (uIcc a b) := by
    intro t ht
    exact ((squarePeriods.analyticOnNhd_weierstrassP _ (hn t ht)).continuousAt.comp
      (hγ t ht).continuousAt).continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.mul hv).intervalIntegrable

lemma not_mem_squareLattice_add {z : ℂ} (hz : z ∉ squareLattice) (l : squareLattice) :
    z + l ∉ squareLattice := by
  intro h
  exact hz (by simpa using squareLattice.sub_mem h l.property)

def wpQuasiPeriod (l : squareLattice) : ℂ := wpPrimitive (omega + l) - wpPrimitive omega

lemma wpPrimitive_add_period {z : ℂ} (hz : z ∉ squareLattice) (l : squareLattice) :
    wpPrimitive (z + l) = wpPrimitive z + wpQuasiPeriod l := by
  have hd (w : ℂ) (hw : w ∉ squareLattice) :
      HasDerivAt (fun z : ℂ ↦ wpPrimitive (z + l)) (wp w) w := by
    have h := (hasDerivAt_wpPrimitive (not_mem_squareLattice_add hw l)).comp w
      ((hasDerivAt_id w).add_const (l : ℂ))
    convert! h using 1
    simp only [wp_periodic, mul_one]
  have he := squarePeriods.isClosed_lattice.isOpen_compl.eqOn_of_deriv_eq
    (𝕜 := ℂ) (f := fun z ↦ wpPrimitive (z + l))
    (g := fun z ↦ wpPrimitive z + wpQuasiPeriod l)
    (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
      (countable_of_Lindelof_of_discrete (X := squareLattice))).2
    (fun w hw ↦ (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ ((hasDerivAt_wpPrimitive hw).add_const _).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hd w hw).deriv.trans ((hasDerivAt_wpPrimitive hw).add_const _).deriv.symm)
    (x := omega) omega_not_mem_squareLattice
    (by dsimp [wpQuasiPeriod]; ring)
  exact he hz

lemma wpQuasiPeriod_zero : wpQuasiPeriod 0 = 0 := by
  simp [wpQuasiPeriod]

lemma wpQuasiPeriod_add (l m : squareLattice) :
    wpQuasiPeriod (l + m) = wpQuasiPeriod l + wpQuasiPeriod m := by
  unfold wpQuasiPeriod at ⊢
  rw [Submodule.coe_add, ← add_assoc,
    wpPrimitive_add_period (not_mem_squareLattice_add omega_not_mem_squareLattice l) m]
  unfold wpQuasiPeriod
  ring

/-- The actual primitive increments form an additive map on the lattice. -/
def wpQuasiPeriodHom : squareLattice →+ ℂ where
  toFun := wpQuasiPeriod
  map_zero' := wpQuasiPeriod_zero
  map_add' := wpQuasiPeriod_add

lemma wp_path_integral_eq_quasiPeriod {a b : ℝ} {γ γ' : ℝ → ℂ}
    (hγ : ∀ t ∈ uIcc a b, HasDerivAt γ (γ' t) t)
    (hv : ContinuousOn γ' (uIcc a b))
    (hn : ∀ t ∈ uIcc a b, γ t ∉ squareLattice)
    (l : squareLattice) (hend : γ b = γ a + l) :
    (∫ t in a..b, wp (γ t) * γ' t) = wpQuasiPeriod l := by
  rw [wpPrimitive_path_integral hγ hv hn, hend,
    wpPrimitive_add_period (hn a (left_mem_uIcc)) l]
  ring

end SteklovLean.Costa
