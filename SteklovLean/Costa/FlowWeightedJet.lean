module

public import SteklovLean.Costa.FlowArticleJet
public import SteklovLean.Costa.PlanarChartRegularity

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Metric Set
open scoped NNReal
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1800000

variable (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
local notation "X" => CostaPhysicalHoleWeightedSource H ε hε α
local notation "w" => costaPhysicalHoleWeight H ε
local notation "π₀" => costaPhysicalHoleInteriorReading ε

def costaTimeReading (u : X) := openLiftReading (costaPhysicalHoleInteriorLift ε) π₀
  (localWeightedHolderScalarMultiplier w u.val.1)

theorem costaTimeReading_bound (u : X) (z : costaPhysicalHoleInteriorLift ε)
    (c : ℝ) (hc : 0 < c) (hw : c ≤ w (π₀ z)) :
    ‖costaTimeJet (costaTimeReading H ε hε α u) z.val‖ ≤ ‖u‖ / c := by
  have h1 : w (π₀ z) ≤ 1 := costaArticleSaddleWeight_le_one H (π₀ z).val
  have hn := (weightedOpenC2Graph_norm_iff α w (costaPhysicalHoleWeight_pos H ε hε)
    _ π₀ u ‖u‖ (norm_nonneg u)).mp le_rfl
  have he := (weightedOpenC2Graph_first_derivative α w (costaPhysicalHoleWeight_pos H ε hε)
    _ π₀ u z).fderiv
  have hh := weightedOpenC2Graph_second_fderiv α w (costaPhysicalHoleWeight_pos H ε hε)
    _ (costaPhysicalHoleInteriorLift_isOpen ε) π₀ u z
  have hu : ‖u‖ ≤ ‖u‖ / c := le_div_iff₀ hc |>.mpr (mul_le_of_le_one_right (norm_nonneg u) (hw.trans h1))
  unfold costaTimeJet costaTimeReading
  change max ‖openLiftReading _ _ _ z.val‖ (max ‖fderiv ℝ _ z.val‖ ‖fderiv ℝ (fderiv ℝ _) z.val‖) ≤ _
  rw [hh, he]
  refine max_le (le_trans ?_ hu) (max_le ((hn.2.1 _).trans hu)
    (costaPhysicalHoleWeightedSource_hessian_norm_le_of_weight_lower H ε hε α u c hc _ hw))
  rw [openLiftReading_mem _ _ _ z]
  exact (costaPhysicalHoleWeightedSourceValue_norm_le H ε hε α u (π₀ z)).trans
    (mul_le_of_le_one_left (norm_nonneg _) h1)

theorem costaTimeReading_hessian_pair (u : X) (p : CostaPhysicalHoleCarrier ε)
    (x y : costaPhysicalHoleInteriorLift ε)
    (hx : π₀ x ∈ ball p (w p / (8 * Real.pi)))
    (hy : π₀ y ∈ ball p (w p / (8 * Real.pi))) :
    let F := costaTimeReading H ε hε α u
    w p ^ (1 + (α : ℝ)) * ‖fderiv ℝ (fderiv ℝ F) x.val - fderiv ℝ (fderiv ℝ F) y.val‖ ≤
      ‖u‖ * dist (π₀ x) (π₀ y) ^ (α : ℝ) := by
  intro F
  have hh := weightedOpenC2Graph_second_fderiv α w (costaPhysicalHoleWeight_pos H ε hε)
    _ (costaPhysicalHoleInteriorLift_isOpen ε) π₀ u
  unfold F costaTimeReading
  rw [hh x, hh y]
  by_cases he : π₀ x = π₀ y
  · have hzero {E : Type} [NormedAddCommGroup E] (A : E) : ‖A - A‖ = 0 := by simp
    rw [he,hzero (E := ℂ →L[ℝ] ℂ →L[ℝ] ℝ),mul_zero]
    positivity
  let t : LocalWeightedHolderPairs (CostaPhysicalHoleCarrier ε) (fun a => w a / (8 * Real.pi)) :=
    ⟨(p,π₀ x,π₀ y),he,hx,hy⟩
  have h := ((weightedOpenC2Graph_norm_iff α w (costaPhysicalHoleWeight_pos H ε hε)
    _ π₀ u ‖u‖ (norm_nonneg u)).mp le_rfl).2.2.2 t
  rw [localWeightedHolderDifference_norm _ _ _ (fun a =>
    Real.rpow_nonneg (costaPhysicalHoleWeight_pos H ε hε a).le _)] at h
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr he) _)).mp h

lemma jet_pair (F : ℂ → ℝ) (S : Set ℂ) (hs : Convex ℝ S)
    (hf : ∀ z ∈ S, ContDiffAt ℝ 2 F z) (M : ℝ)
    (hm : ∀ z ∈ S, ‖costaTimeJet F z‖ ≤ M)
    (x y : ℂ) (hx : x ∈ S) (hy : y ∈ S) (B : ℝ)
    (hh : ‖fderiv ℝ (fderiv ℝ F) x - fderiv ℝ (fderiv ℝ F) y‖ ≤ B) :
    ‖costaTimeJet F x - costaTimeJet F y‖ ≤ max (M * ‖x-y‖) B := by
  have hb (z) (hz : z ∈ S) : ‖fderiv ℝ F z‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ M := by
    have h := hm z hz
    change max ‖F z‖ (max ‖fderiv ℝ F z‖ ‖fderiv ℝ (fderiv ℝ F) z‖) ≤ M at h
    exact max_le_iff.mp (max_le_iff.mp h).2
  have hv := hs.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hf z hz).differentiableAt (by norm_num)) (fun z hz => (hb z hz).1) hy hx
  have hd := hs.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => ((hf z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    (fun z hz => (hb z hz).2) hy hx
  exact max_le (le_max_of_le_left hv) (max_le (le_max_of_le_left hd) (le_max_of_le_right hh))

/-- Full lifted jet estimate on a convex interior patch with weight bounded below.
The Hessian uses the carrier distance, including coincident projections. -/
theorem costaTimeReading_pair (u : X) (p : CostaPhysicalHoleCarrier ε)
    (S : Set ℂ) (hs : Convex ℝ S) (hi : S ⊆ costaPhysicalHoleInteriorLift ε)
    (c : ℝ) (hc : 0 < c) (hw : ∀ z : costaPhysicalHoleInteriorLift ε,
      z.val ∈ S → c ≤ w (π₀ z))
    (x y : costaPhysicalHoleInteriorLift ε) (hx : x.val ∈ S) (hy : y.val ∈ S)
    (hpx : π₀ x ∈ ball p (w p / (8 * Real.pi)))
    (hpy : π₀ y ∈ ball p (w p / (8 * Real.pi))) :
    let F := costaTimeReading H ε hε α u
    ‖costaTimeJet F x.val - costaTimeJet F y.val‖ ≤
      max (‖u‖ / c * ‖x.val-y.val‖)
        (‖u‖ * dist (π₀ x) (π₀ y) ^ (α : ℝ) / w p ^ (1 + (α : ℝ))) := by
  intro F
  refine jet_pair F S hs ?_ _ ?_ _ _ hx hy _ ?_
  · intro z hz
    exact (costaPhysicalHoleWeightedSource_contDiffOn H ε hε α u).contDiffAt
      ((costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds (hi hz))
  · intro z hz
    exact costaTimeReading_bound H ε hε α u ⟨z,hi hz⟩ c hc (hw _ hz)
  · rw [le_div_iff₀ (Real.rpow_pos_of_pos (costaPhysicalHoleWeight_pos H ε hε p) _),mul_comm]
    exact costaTimeReading_hessian_pair H ε hε α u p x y hpx hpy

end SteklovLean.Costa
