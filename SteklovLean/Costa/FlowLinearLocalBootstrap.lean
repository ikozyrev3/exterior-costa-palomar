module

public import SteklovLean.Costa.FlowLinearCoefficientForcing
public import SteklovLean.Costa.FlowLinearFlat
public import SteklovLean.Costa.FlowLinearQuotientFirstJet

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric Set
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1500000
local instance localInstance_ae3a2e26_1 : NormedAddCommGroup (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance localInstance_ae3a2e26_2 : NormedSpace ℝ (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance localInstance_ae3a2e26_3 : NormedAddCommGroup (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance localInstance_ae3a2e26_4 : NormedSpace ℝ (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

theorem costaLinearDifferenceForcing_local_holder (q : ℂ → ℝ × ℝ × ℝ) (F w : ℂ → ℝ)
    (x : ℂ) (α LU LF : ℝ) (hα : α ≤ 1) (hLU : 0 ≤ LU) (hLF : 0 ≤ LF)
    (hq : ContDiffAt ℝ 2 q x) (hF : ContDiffAt ℝ 1 F x) (hw : ContDiffAt ℝ 2 w x)
    (S : Set ℂ) (hS : S ∈ 𝓝 x)
    (hU : ∀ y ∈ S, ∀ z ∈ S,
      dist (fderiv ℝ (fderiv ℝ w) y) (fderiv ℝ (fderiv ℝ w) z) ≤ LU * dist y z ^ α)
    (hFh : ∀ y ∈ S, ∀ z ∈ S,
      dist (fderiv ℝ F y) (fderiv ℝ F z) ≤ LF * dist y z ^ α) :
    ∃ r M C : ℝ, 0 < r ∧ 0 < M ∧ 0 ≤ C ∧
      ∀ a : ℂ, ∀ h : ℝ, ‖a‖ ≤ r → ‖a‖ = |h| → h ≠ 0 →
        (∀ y ∈ closedBall x r, ‖costaLinearDifferenceForcing q F w a h y‖ ≤ M) ∧
        ∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r,
          dist (costaLinearDifferenceForcing q F w a h y)
            (costaLinearDifferenceForcing q F w a h z) ≤ C * dist y z ^ α := by
  obtain ⟨r1,M1,C1,hr1,hM1,hC1,h1⟩ :=
    costaLinearCoefficientQuotient_bound q w x hq hw α LU hα hLU S hS hU
  obtain ⟨r2,M2,hr2,hM2,h2⟩ :=
    costaLinearSourceQuotient_bound F x α LF hLF hF S hS hFh
  let r := min r1 r2
  refine ⟨r,M1+M2,C1+LF,by dsimp [r]; positivity,by positivity,by positivity,?_⟩
  intro a h ha hh hn
  have h1' := h1 a h (ha.trans (min_le_left _ _)) hh hn
  have h2' := h2 a h (ha.trans (min_le_right _ _)) hh hn
  have hb1 : closedBall x r ⊆ closedBall x r1 := closedBall_subset_closedBall (min_le_left _ _)
  have hb2 : closedBall x r ⊆ closedBall x r2 := closedBall_subset_closedBall (min_le_right _ _)
  constructor
  · intro y hy
    rw [costaLinearDifferenceForcing_decompose]
    exact (norm_add_le _ _).trans (add_le_add (h1'.1 y (hb1 hy)) (h2'.1 y (hb2 hy)))
  · intro y hy z hz
    simp only [costaLinearDifferenceForcing_decompose]
    have hd := dist_add_add_le (costaLinearCoefficientQuotient q w a h y)
      (costaLinearSourceQuotient F a h y)
      (costaLinearCoefficientQuotient q w a h z) (costaLinearSourceQuotient F a h z)
    have hh' := add_le_add (h1'.2 y (hb1 hy) z (hb1 hz)) (h2'.2 y (hb2 hy) z (hb2 hz))
    linarith

theorem costaLinearQuotient_local_data (q : ℂ → ℝ × ℝ × ℝ) (F w : ℂ → ℝ)
    (x : ℂ) (α LU LF : ℝ) (hα : α ≤ 1) (hLU : 0 ≤ LU) (hLF : 0 ≤ LF)
    (hq : ContDiffAt ℝ 2 q x) (hF : ContDiffAt ℝ 1 F x)
    (S : Set ℂ) (hS : S ∈ 𝓝 x) (hw : ∀ y ∈ S, ContDiffAt ℝ 2 w y)
    (hU : ∀ y ∈ S, ∀ z ∈ S,
      dist (fderiv ℝ (fderiv ℝ w) y) (fderiv ℝ (fderiv ℝ w) z) ≤ LU * dist y z ^ α)
    (hFh : ∀ y ∈ S, ∀ z ∈ S,
      dist (fderiv ℝ F y) (fderiv ℝ F z) ≤ LF * dist y z ^ α) :
    ∃ r M C W : ℝ, 0 < r ∧ 0 < M ∧ 0 ≤ C ∧ 0 < W ∧
      ∀ a : ℂ, ∀ h : ℝ, ‖a‖ ≤ r → ‖a‖ = |h| → h ≠ 0 →
        let d := h⁻¹ • ((fun y => w (y+a)) - w)
        (∀ y ∈ closedBall x r, ‖costaLinearDifferenceForcing q F w a h y‖ ≤ M) ∧
        (∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r,
          dist (costaLinearDifferenceForcing q F w a h y)
            (costaLinearDifferenceForcing q F w a h z) ≤ C * dist y z ^ α) ∧
        (∀ y ∈ closedBall x r, ‖d y‖ ≤ W ∧ ‖fderiv ℝ d y‖ ≤ W) ∧
        (∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r, dist (d y) (d z) ≤ W * dist y z) ∧
        ∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r,
          dist (fderiv ℝ d y) (fderiv ℝ d z) ≤ LU * dist y z ^ α := by
  obtain ⟨r1,M,C,hr1,hM,hC,hforcing⟩ := costaLinearDifferenceForcing_local_holder
    q F w x α LU LF hα hLU hLF hq hF (hw x (mem_of_mem_nhds hS)) S hS hU hFh
  obtain ⟨r2,W,hr2,hW,hjet⟩ := costaLinearQuotient_local_first_jet w x α LU S hS hLU hw hU
  let r := min r1 r2
  refine ⟨r,M,C,W,by dsimp [r]; positivity,hM,hC,hW,?_⟩
  intro a h ha hh hn d
  have hfor := hforcing a h (ha.trans (min_le_left _ _)) hh hn
  have hj := hjet a h (ha.trans (min_le_right _ _)) hh hn
  have hb1 : closedBall x r ⊆ closedBall x r1 := closedBall_subset_closedBall (min_le_left _ _)
  have hb2 : closedBall x r ⊆ closedBall x r2 := closedBall_subset_closedBall (min_le_right _ _)
  exact ⟨fun y hy => hfor.1 y (hb1 hy),
    fun y hy z hz => hfor.2 y (hb1 hy) z (hb1 hz),
    fun y hy => hj.1 y (hb2 hy),
    fun y hy z hz => hj.2.1 y (hb2 hy) z (hb2 hz),
    fun y hy z hz => hj.2.2 y (hb2 hy) z (hb2 hz)⟩

theorem costaLinearQuotient_local_flat_equation (q : ℂ → ℝ × ℝ × ℝ) (F w : ℂ → ℝ)
    (x : ℂ) (S : Set ℂ) (hS : S ∈ 𝓝 x)
    (he : ∀ y ∈ S, ContDiffAt ℝ 2 w y ∧
      costaLinearOperator q F y (fderiv ℝ (fderiv ℝ w) y) = 0) :
    ∃ R > 0, ∀ r : ℝ, 0 < r → r ≤ R → ∀ a : ℂ, ‖a‖ ≤ R → ∀ h : ℝ,
      let φ := costaHeightFlatChart (costaHeightFlatOrigin x r) r
      let Q := fun y => q (φ y+a)
      let d := h⁻¹ • ((fun y => w (y+a)) - w)
      ∀ z ∈ costaGTOuterHalfSquare, ContDiffAt ℝ 2 (d ∘ φ) z ∧
        costaGTFlatOperator (fun y => (Q y).1) (fun y => (Q y).2.1) (fun y => (Q y).2.2)
          0 0 0 (d ∘ φ) z = r^2 * costaLinearDifferenceForcing q F w a h (φ z) := by
  obtain ⟨b,hb,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hS
  refine ⟨b/2,by positivity,?_⟩
  intro r hr hr' a ha h φ Q d z hz
  have hz' : dist (φ z) x ≤ r := mem_closedBall.mp (costaHeightFlatOrigin_ball x r hr z hz)
  have h1 := hsub (show φ z ∈ closedBall x b from mem_closedBall.mpr (by linarith))
  have h2 := hsub (show φ z+a ∈ closedBall x b by
    apply mem_closedBall.mpr
    apply (dist_triangle _ (φ z) _).trans
    rw [dist_eq_norm,add_sub_cancel_left]
    linarith)
  have hy := he (φ z) h1
  have hv := he (φ z+a) h2
  constructor
  · have ht : ContDiffAt ℝ 2 (fun y => w (y+a)) (φ z) :=
      hv.1.comp (f := fun y => y+a) _ (contDiffAt_id.add contDiffAt_const)
    have hd : ContDiffAt ℝ 2 d (φ z) := contDiffAt_const.smul (ht.sub hy.1)
    apply hd.comp
    unfold φ costaHeightFlatChart
    fun_prop
  · apply costaLinearFlatChart_difference_equation q F w _ a r h hr.ne' z
    intro y hmem
    rcases Set.mem_insert_iff.mp hmem with rfl | hmem
    · exact hy
    · rw [Set.mem_singleton_iff.mp hmem]
      exact hv

end SteklovLean.Costa
