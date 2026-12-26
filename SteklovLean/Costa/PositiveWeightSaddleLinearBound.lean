module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import SteklovLean.Costa.PositiveWeightCountableJacobiLimit

@[expose] public section

/-! The positive-weight Jacobi limit inherits the first-order vanishing rate
of the actual Costa position scale at the saddle. -/
noncomputable section
set_option maxHeartbeats 6000000
namespace SteklovLean.Costa
open Filter
open scoped NNReal Topology


/-- Every regular-locus gradient of the patched limit retains the unit bound
coming from the actual weighted source norm. The estimate is passed through
the same countable-chart diagonal used to define the global field. -/
theorem costa_actual_saddle_away_diagonal_global_gradient_norm_le_one
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u)
    (z : ℂ) (hz : z ∈ costaSaddleAwayLiftDomain) :
    ‖costaActualSaddleAwayLimitGradient D z‖ ≤ 1 := by
  obtain ⟨i, hi⟩ := D.cover z hz
  let zi : CostaActualLocalLiftBall (D.center i) (D.radius i) :=
    ⟨z, Metric.ball_subset_closedBall hi⟩
  have hthreshold : ∀ᶠ n in atTop, D.threshold i ≤ D.subsequence n :=
    D.subsequence_strictMono.tendsto_atTop.eventually
      (eventually_ge_atTop (D.threshold i))
  have hgradientBound : ∀ᶠ n in atTop,
      ‖(D.fields i (D.subsequence n) zi).2.1‖ ≤ 1 := by
    filter_upwards [hthreshold] with n hn
    rw [D.fields_actual i (D.subsequence n) hn]
    let q : CostaPhysicalHoleCarrier (ε (D.subsequence n)) :=
      costaPhysicalHoleInteriorReading (ε (D.subsequence n))
        ⟨z, D.inside i (D.subsequence n) hn zi⟩
    change ‖(u (D.subsequence n)).val.2.1 q‖ ≤ 1
    have hgraph := (weightedOpenC2Graph_norm_iff α
      (costaPhysicalHoleWeight hHM (ε (D.subsequence n)))
      (costaPhysicalHoleWeight_pos hHM (ε (D.subsequence n))
        (hε (D.subsequence n)))
      (costaPhysicalHoleInteriorLift (ε (D.subsequence n)))
      (costaPhysicalHoleInteriorReading (ε (D.subsequence n)))
      (u (D.subsequence n)) 1 (by norm_num)).1 (hu (D.subsequence n))
    exact hgraph.2.1 q
  have hpoint : Tendsto (fun n => D.fields i (D.subsequence n) zi)
      atTop (𝓝 (D.limit i zi)) := by
    simpa [Function.comp_def] using
      ((continuous_eval_const zi).continuousAt.tendsto.comp (D.fields_tendsto i))
  have hgradientPoint : Tendsto
      (fun n => (D.fields i (D.subsequence n) zi).2.1)
      atTop (𝓝 ((D.limit i zi).2.1)) := by
    have hproj : Continuous (fun j : CostaWeightScaleJet => j.2.1) :=
      continuous_fst.comp continuous_snd
    exact hproj.continuousAt.tendsto.comp hpoint
  have hnorm := continuous_norm.continuousAt.tendsto.comp hgradientPoint
  have hlimitBound : ‖(D.limit i zi).2.1‖ ≤ 1 := by
    have hmem : ‖(D.limit i zi).2.1‖ ∈ Set.Iic 1 :=
      isClosed_Iic.mem_of_tendsto hnorm (hgradientBound.mono fun _ h => h)
    exact hmem
  have hjet := costaActualSaddleAwayLimitJet_eq_chart D i z hi
  have hglobal : costaActualSaddleAwayLimitGradient D z = (D.limit i zi).2.1 := by
    simpa [costaActualSaddleAwayLimitGradient, zi] using
      congrArg (fun j : CostaWeightScaleJet => j.2.1) hjet
  rw [hglobal]
  exact hlimitBound


lemma costa_positive_ray_point_mem_saddle_away
    {t : ℝ} (ht : 0 < t) (htone : t < 1) (y : ℂ) (hy : ‖y‖ = 1) :
    omega + t • y ∈ costaSaddleAwayLiftDomain := by
  change costaTorusProjection (omega + t • y) ≠ costaTorusProjection omega
  intro he
  have hlat₀ : (omega + t • y) - omega ∈ squareLattice :=
    QuotientAddGroup.eq_iff_sub_mem.mp he
  have hlat : t • y ∈ squareLattice := by
    simpa using hlat₀
  let l : squareLattice := ⟨t • y, hlat⟩
  have hlne : l ≠ 0 := by
    intro hzero
    have hzero' : t • y = 0 := congrArg Subtype.val hzero
    have hnorm := congrArg norm hzero'
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, hy, norm_zero] at hnorm
    linarith
  have hlarge : 1 ≤ ‖(l : ℂ)‖ := costaSquareLattice_norm_ge_one l hlne
  have hexact : ‖(l : ℂ)‖ = t := by
    simp [l, Real.norm_eq_abs, abs_of_pos ht, hy]
  linarith


/-- Integration of the proved regular-locus gradient bound along a genuine
radial segment shows the value vanishes at least as fast as parameter radius.
The segment stays off every saddle lift by the square-lattice separation
estimate; continuity supplies the endpoint at the removed saddle. -/
theorem costa_actual_saddle_away_diagonal_global_value_le_radius_on_saddle_ray
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u)
    (y : ℂ) (hy : ‖y‖ = 1) {r : ℝ} (hr : 0 < r) (hrone : r < 1) :
    ‖costaActualSaddleAwayLimitValue D (omega + r • y)‖ ≤ r := by
  let γ : ℝ → ℂ := fun t => omega + t • y
  let g : ℝ → ℝ := fun t => costaActualSaddleAwayLimitValue D (γ t)
  have hzero : g 0 = 0 := by
    simpa [g, γ] using costa_actual_saddle_away_diagonal_global_value_eq_zero_at_saddle
      hHM α ε hε u hu D omega rfl
  have hcontinuous : ContinuousAt g 0 := by
    have hf := costa_actual_saddle_away_diagonal_global_value_continuous
      hHM α ε hε u hu D
    have hγ : Continuous γ := by
      dsimp [γ]
      fun_prop
    have hcomp : Continuous (fun t : ℝ => costaActualSaddleAwayLimitValue D (γ t)) :=
      hf.comp hγ
    simpa [g] using hcomp.continuousAt
  by_contra hnot
  have hgap : 0 < ‖g r‖ - r := by
    have : r < ‖g r‖ := lt_of_not_ge hnot
    linarith
  have hsmall0 : ∀ᶠ t in 𝓝 (0 : ℝ), g t ∈ Metric.ball 0 ((‖g r‖ - r) / 2) := by
    filter_upwards [hcontinuous.eventually
      (Metric.ball_mem_nhds (g 0) (half_pos hgap))] with t ht
    simpa [Metric.mem_ball, Real.dist_eq, hzero] using ht
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ∈ Metric.ball 0 ((‖g r‖ - r) / 2) :=
    hsmall0.filter_mono nhdsWithin_le_nhds
  have hless0 : ∀ᶠ t : ℝ in 𝓝 0, t < r := Iio_mem_nhds hr
  have hless : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < r :=
    hless0.filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, ⟨hδsmall, hδr⟩, hδpos⟩ := (hsmall.and hless).and self_mem_nhdsWithin |>.exists
  have hδvalue : ‖g δ‖ < (‖g r‖ - r) / 2 := by
    have h := Metric.mem_ball.mp hδsmall
    simpa only [dist_eq_norm, sub_zero] using h
  have haway (t : ℝ) (ht : t ∈ Set.Icc δ r) : γ t ∈ costaSaddleAwayLiftDomain := by
    have htpos : 0 < t := lt_of_lt_of_le hδpos ht.1
    have htlt : t < 1 := lt_of_le_of_lt ht.2 hrone
    simpa [γ] using costa_positive_ray_point_mem_saddle_away htpos htlt y hy
  have hderiv (t : ℝ) (ht : t ∈ Set.Icc δ r) : DifferentiableAt ℝ g t := by
    let z := γ t
    have hz : z ∈ costaSaddleAwayLiftDomain := by simpa [z] using haway t ht
    have hf := (costaActualSaddleAwayLimitJet_has_derivatives D z hz).1
    have hγ : HasDerivAt γ y t := by
      dsimp [γ]
      simpa using (hasDerivAt_id t).smul_const y |>.const_add omega
    exact hf.comp_hasDerivAt t hγ |>.differentiableAt
  have hderivBound (t : ℝ) (ht : t ∈ Set.Icc δ r) : ‖deriv g t‖ ≤ 1 := by
    let z := γ t
    have hz : z ∈ costaSaddleAwayLiftDomain := by simpa [z] using haway t ht
    have hgrad := costa_actual_saddle_away_diagonal_global_gradient_norm_le_one
      hHM α ε hε u hu D z hz
    have hf := (costaActualSaddleAwayLimitJet_has_derivatives D z hz).1
    have hγ : HasDerivAt γ y t := by
      dsimp [γ]
      simpa using (hasDerivAt_id t).smul_const y |>.const_add omega
    have hcomp := hf.comp_hasDerivAt t hγ
    have hder : deriv g t = costaActualSaddleAwayLimitGradient D z y := by
      change deriv (costaActualSaddleAwayLimitValue D ∘ γ) t = _
      rw [hcomp.deriv]
    rw [hder]
    calc
      ‖costaActualSaddleAwayLimitGradient D z y‖ ≤
          ‖costaActualSaddleAwayLimitGradient D z‖ * ‖y‖ :=
        (costaActualSaddleAwayLimitGradient D z).le_opNorm y
      _ = ‖costaActualSaddleAwayLimitGradient D z‖ := by rw [hy, mul_one]
      _ ≤ 1 := hgrad
  have hmv := (convex_Icc δ r).norm_image_sub_le_of_norm_deriv_le
    hderiv hderivBound ⟨le_rfl, hδr.le⟩ ⟨hδr.le, le_rfl⟩
  have hmv' : ‖g r - g δ‖ ≤ r - δ := by
    simpa [one_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hδr.le)] using hmv
  have htri := norm_le_norm_sub_add (g r) (g δ)
  nlinarith

/- The following estimates turn radial control into local Lipschitz regularity. -/

/-- The ray estimate in pointwise form, including the saddle itself. -/
theorem costa_actual_saddle_away_diagonal_global_value_le_distance_to_saddle
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u)
    (z : ℂ) (hz : ‖z - omega‖ < 1) :
    ‖costaActualSaddleAwayLimitValue D z‖ ≤ ‖z - omega‖ := by
  by_cases hzero : z = omega
  · subst z
    rw [costa_actual_saddle_away_diagonal_global_value_eq_zero_at_saddle
      hHM α ε hε u hu D omega rfl]
    simp
  have hr : 0 < ‖z - omega‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzero)
  let r : ℝ := ‖z - omega‖
  let y : ℂ := r⁻¹ • (z - omega)
  have hr' : 0 < r := by simpa [r] using hr
  have hinvNorm : ‖r⁻¹‖ = r⁻¹ := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr')]
  have hy : ‖y‖ = 1 := by
    calc
      ‖y‖ = ‖r⁻¹‖ * ‖z - omega‖ := by
        simp [y]
      _ = r⁻¹ * r := by rw [hinvNorm]
      _ = 1 := inv_mul_cancel₀ hr'.ne'
  have hrepr : z = omega + ‖z - omega‖ • y := by
    change z = omega + r • (r⁻¹ • (z - omega))
    calc
      z = omega + (z - omega) := by ring
      _ = omega + (r * r⁻¹) • (z - omega) := by
        rw [mul_inv_cancel₀ hr'.ne', one_smul]
      _ = omega + r • (r⁻¹ • (z - omega)) := by rw [smul_smul]
  calc
    ‖costaActualSaddleAwayLimitValue D z‖ =
        ‖costaActualSaddleAwayLimitValue D (omega + r • y)‖ := by rw [hrepr]
    _ ≤ r := costa_actual_saddle_away_diagonal_global_value_le_radius_on_saddle_ray
      hHM α ε hε u hu D y hy hr (by simpa [r] using hz)
    _ = ‖z - omega‖ := rfl

/-- The global positive-weight limit is genuinely 1-Lipschitz on the unit
parameter disk around a lifted saddle, including pairs whose joining segment
passes through the removed saddle. Away from that segment the bound follows
from the regular-locus gradient; on a segment through the saddle it follows
from the radial value estimates at its two endpoints. -/
theorem costa_actual_saddle_away_diagonal_global_value_lipschitz_on_saddle_ball
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u)
    {z w : ℂ} (hz : z ∈ Metric.ball omega 1) (hw : w ∈ Metric.ball omega 1) :
    ‖costaActualSaddleAwayLimitValue D z - costaActualSaddleAwayLimitValue D w‖ ≤
      ‖z - w‖ := by
  have hzr : ‖z - omega‖ < 1 := by
    simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hz
  have hwr : ‖w - omega‖ < 1 := by
    simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hw
  have hvaluez := costa_actual_saddle_away_diagonal_global_value_le_distance_to_saddle
    hHM α ε hε u hu D z hzr
  have hvaluew := costa_actual_saddle_away_diagonal_global_value_le_distance_to_saddle
    hHM α ε hε u hu D w hwr
  let γ : ℝ → ℂ := fun t => z + t • (w - z)
  let g : ℝ → ℝ := fun t => costaActualSaddleAwayLimitValue D (γ t)
  by_cases hhit : ∃ t ∈ Set.Icc (0 : ℝ) 1, γ t = omega
  · obtain ⟨t, ht, hω⟩ := hhit
    have hzω : z - omega = t • (z - w) := by
      calc
        z - omega = z - (z + t • (w - z)) := by rw [← hω]
        _ = t • (z - w) := by module
    have hwω : w - omega = (1 - t) • (w - z) := by
      calc
        w - omega = w - (z + t • (w - z)) := by rw [← hω]
        _ = (1 - t) • (w - z) := by module
    have hdistz : ‖z - omega‖ = t * ‖z - w‖ := by
      rw [hzω, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have hdistw : ‖w - omega‖ = (1 - t) * ‖z - w‖ := by
      rw [hwω, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ht.2), norm_sub_rev]
    have hsum : ‖z - omega‖ + ‖w - omega‖ =
        t * ‖z - w‖ + (1 - t) * ‖z - w‖ := by
      rw [hdistz, hdistw]
    have hdist : ‖z - omega‖ + ‖w - omega‖ = ‖z - w‖ := by
      calc
        _ = t * ‖z - w‖ + (1 - t) * ‖z - w‖ := hsum
        _ = ‖z - w‖ := by ring
    calc
      ‖costaActualSaddleAwayLimitValue D z - costaActualSaddleAwayLimitValue D w‖ ≤
          ‖costaActualSaddleAwayLimitValue D z‖ +
            ‖costaActualSaddleAwayLimitValue D w‖ := norm_sub_le _ _
      _ ≤ ‖z - omega‖ + ‖w - omega‖ := add_le_add hvaluez hvaluew
      _ = ‖z - w‖ := hdist
  · have hγball (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        ‖γ t - omega‖ < 1 := by
      have hconv : γ t - omega = (1 - t) • (z - omega) + t • (w - omega) := by
        dsimp [γ]
        rw [Complex.ofReal_sub]
        simp only [Complex.ofReal_one]
        ring
      have hmax : max ‖z - omega‖ ‖w - omega‖ < 1 := max_lt_iff.mpr ⟨hzr, hwr⟩
      have hcoeff1 : ‖(1 - t : ℝ)‖ = 1 - t := by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      have hcoeff2 : ‖(t : ℝ)‖ = t := by
        rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
      have hbound1 := mul_le_mul_of_nonneg_left
        (le_max_left ‖z - omega‖ ‖w - omega‖) (sub_nonneg.mpr ht.2)
      have hbound2 := mul_le_mul_of_nonneg_left
        (le_max_right ‖z - omega‖ ‖w - omega‖) ht.1
      rw [hconv]
      calc
        _ ≤ ‖(1 - t) • (z - omega)‖ + ‖t • (w - omega)‖ := norm_add_le _ _
        _ = (1 - t) * ‖z - omega‖ + t * ‖w - omega‖ := by
          rw [norm_smul, norm_smul, hcoeff1, hcoeff2]
        _ ≤ (1 - t) * max ‖z - omega‖ ‖w - omega‖ +
              t * max ‖z - omega‖ ‖w - omega‖ := add_le_add hbound1 hbound2
        _ = max ‖z - omega‖ ‖w - omega‖ := by ring
        _ < 1 := hmax
    have haway (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        γ t ∈ costaSaddleAwayLiftDomain := by
      change costaTorusProjection (γ t) ≠ costaTorusProjection omega
      intro he
      have hlat : γ t - omega ∈ squareLattice := QuotientAddGroup.eq_iff_sub_mem.mp he
      by_cases hzero : γ t - omega = 0
      · apply hhit
        exact ⟨t, ht, sub_eq_zero.mp hzero⟩
      · let l : squareLattice := ⟨γ t - omega, hlat⟩
        have hlne : l ≠ 0 := by
          intro hl
          apply hzero
          have hv : (l : ℂ) = 0 := congrArg Subtype.val hl
          simpa [l] using hv
        have hl := costaSquareLattice_norm_ge_one l hlne
        have heq : ‖γ t - omega‖ = ‖(l : ℂ)‖ := by rfl
        rw [heq] at hl
        linarith [hγball t ht]
    have hderiv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : DifferentiableAt ℝ g t := by
      let x := γ t
      have hx : x ∈ costaSaddleAwayLiftDomain := by simpa [x] using haway t ht
      have hf := (costaActualSaddleAwayLimitJet_has_derivatives D x hx).1
      have hγ' : HasDerivAt γ (w - z) t := by
        dsimp [γ]
        simpa using (hasDerivAt_id t).smul_const (w - z) |>.const_add z
      exact hf.comp_hasDerivAt t hγ' |>.differentiableAt
    have hderivBound (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        ‖deriv g t‖ ≤ ‖w - z‖ := by
      let x := γ t
      have hx : x ∈ costaSaddleAwayLiftDomain := by simpa [x] using haway t ht
      have hgrad := costa_actual_saddle_away_diagonal_global_gradient_norm_le_one
        hHM α ε hε u hu D x hx
      have hf := (costaActualSaddleAwayLimitJet_has_derivatives D x hx).1
      have hγ' : HasDerivAt γ (w - z) t := by
        dsimp [γ]
        simpa using (hasDerivAt_id t).smul_const (w - z) |>.const_add z
      have hcomp := hf.comp_hasDerivAt t hγ'
      have hder : deriv g t = costaActualSaddleAwayLimitGradient D x (w - z) := by
        change deriv (costaActualSaddleAwayLimitValue D ∘ γ) t = _
        rw [hcomp.deriv]
      rw [hder]
      calc
        ‖costaActualSaddleAwayLimitGradient D x (w - z)‖ ≤
            ‖costaActualSaddleAwayLimitGradient D x‖ * ‖w - z‖ :=
          (costaActualSaddleAwayLimitGradient D x).le_opNorm (w - z)
        _ ≤ 1 * ‖w - z‖ := mul_le_mul_of_nonneg_right hgrad (norm_nonneg _)
        _ = ‖w - z‖ := one_mul _
    have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      hderiv hderivBound ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    have hmv' : ‖costaActualSaddleAwayLimitValue D z -
        costaActualSaddleAwayLimitValue D w‖ ≤ ‖z - w‖ := by
      simpa [g, γ, norm_sub_rev] using hmv
    exact hmv'

/-- Lattice-periodicity transports the local Lipschitz estimate to the unit
disk about every lifted Costa saddle. -/
theorem costa_actual_saddle_away_diagonal_global_value_lipschitz_on_lifted_saddle_ball
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u)
    (l : squareLattice) {z w : ℂ}
    (hz : z ∈ Metric.ball (omega + (l : ℂ)) 1)
    (hw : w ∈ Metric.ball (omega + (l : ℂ)) 1) :
    ‖costaActualSaddleAwayLimitValue D z - costaActualSaddleAwayLimitValue D w‖ ≤
      ‖z - w‖ := by
  have hz' : z - (l : ℂ) ∈ Metric.ball omega 1 := by
    change dist (z - (l : ℂ)) omega < 1
    change dist z (omega + (l : ℂ)) < 1 at hz
    rw [dist_eq_norm] at hz ⊢
    have he : z - (l : ℂ) - omega = z - (omega + (l : ℂ)) := by ring
    rw [he]
    exact hz
  have hw' : w - (l : ℂ) ∈ Metric.ball omega 1 := by
    change dist (w - (l : ℂ)) omega < 1
    change dist w (omega + (l : ℂ)) < 1 at hw
    rw [dist_eq_norm] at hw ⊢
    have he : w - (l : ℂ) - omega = w - (omega + (l : ℂ)) := by ring
    rw [he]
    exact hw
  have hperiodz : costaActualSaddleAwayLimitValue D z =
      costaActualSaddleAwayLimitValue D (z - (l : ℂ)) := by
    have h := costa_actual_saddle_away_diagonal_global_jet_add_period_everywhere
      hHM α ε hε u D (z - (l : ℂ)) l
    have he : z - (l : ℂ) + (l : ℂ) = z := by ring
    rw [he] at h
    simpa [costaActualSaddleAwayLimitValue] using congrArg Prod.fst h
  have hperiodw : costaActualSaddleAwayLimitValue D w =
      costaActualSaddleAwayLimitValue D (w - (l : ℂ)) := by
    have h := costa_actual_saddle_away_diagonal_global_jet_add_period_everywhere
      hHM α ε hε u D (w - (l : ℂ)) l
    have he : w - (l : ℂ) + (l : ℂ) = w := by ring
    rw [he] at h
    simpa [costaActualSaddleAwayLimitValue] using congrArg Prod.fst h
  have hbase := costa_actual_saddle_away_diagonal_global_value_lipschitz_on_saddle_ball
    hHM α ε hε u hu D hz' hw'
  calc
    ‖costaActualSaddleAwayLimitValue D z - costaActualSaddleAwayLimitValue D w‖ =
        ‖costaActualSaddleAwayLimitValue D (z - (l : ℂ)) -
          costaActualSaddleAwayLimitValue D (w - (l : ℂ))‖ := by rw [hperiodz, hperiodw]
    _ ≤ ‖(z - (l : ℂ)) - (w - (l : ℂ))‖ := hbase
    _ = ‖z - w‖ := by congr 1; ring

end SteklovLean.Costa
