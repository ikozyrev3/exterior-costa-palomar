module

public import SteklovLean.Costa.FlowCompactHolder
public import SteklovLean.Costa.FlowWeightedJet

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

noncomputable section
namespace SteklovLean.Costa
open Metric Set CostaChallenge
open scoped NNReal Topology
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 5000000

variable (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
local notation "X" => CostaPhysicalHoleWeightedSource H ε hε α
local notation "w" => costaPhysicalHoleWeight H ε
local notation "π₀" => costaPhysicalHoleInteriorReading ε

def costaSourceJet (u : X) (z : costaPhysicalHoleInteriorLift ε) : CostaTimeJet :=
  costaTimeJet (costaTimeReading H ε hε α u) z.val

theorem costaSourceJet_sub (u v : X) (z : costaPhysicalHoleInteriorLift ε) :
    costaSourceJet H ε hε α (u-v) z =
      costaSourceJet H ε hε α u z - costaSourceJet H ε hε α v z := by
  have he (a : X) : costaSourceJet H ε hε α a z =
      (w (π₀ z) * a.val.1 (π₀ z), a.val.2.1 (π₀ z),
        scaledLocalHolderToContinuous α w (costaPhysicalHoleWeight_pos H ε hε)
          a.val.2.2 (π₀ z)) := by
    unfold costaSourceJet costaTimeJet costaTimeReading
    rw [weightedOpenC2Graph_second_fderiv α w (costaPhysicalHoleWeight_pos H ε hε)
      _ (costaPhysicalHoleInteriorLift_isOpen ε) π₀ a z,
      (weightedOpenC2Graph_first_derivative α w (costaPhysicalHoleWeight_pos H ε hε)
      _ π₀ a z).fderiv, openLiftReading_mem _ _ _ z]
    exact Prod.ext (costaPhysicalHoleWeightedSourceValue_apply H ε hε α a _) rfl
  refine (he (u-v)).trans (Eq.trans ?_ (congrArg₂ (· - ·) (he u) (he v)).symm)
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · exact mul_sub _ _ _
  · exact congrArg (fun f : C(CostaPhysicalHoleCarrier ε, ℂ →L[ℝ] ℂ →L[ℝ] ℝ) => f (π₀ z))
      (map_sub (scaledLocalHolderToContinuous α w (costaPhysicalHoleWeight_pos H ε hε))
        u.val.2.2 v.val.2.2)

open scoped NNReal

def costaSourceResidual (D : CostaBackground) (u : X) (z : costaPhysicalHoleInteriorLift ε) :=
  costaNormalizedJetResidual D z.val (costaSourceJet H ε hε α u z)

private lemma scalePair {a c t d e k s : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (ht : c ≤ t)
    (hd : 0 ≤ d) (he : e ≤ d) (hs : 0 ≤ s) (hk : k = max (1/c) (1/c^s)) :
    max (a/c * e) (a*d/t^s) ≤ k*a*d := by
  have h1 : c⁻¹ ≤ k := by rw [hk, ← one_div]; exact le_max_left _ _
  have h2 : (t^s)⁻¹ ≤ k := by
    rw [hk, ← one_div]
    exact (one_div_le_one_div_of_le (by positivity) (Real.rpow_le_rpow hc.le ht hs)).trans (le_max_right _ _)
  have h3 := mul_le_mul_of_nonneg_right h1 ha
  rw [div_eq_inv_mul, div_eq_inv_mul]
  exact max_le ((mul_le_mul_of_nonneg_left he (by positivity)).trans (mul_le_mul_of_nonneg_right h3 hd))
    ((mul_le_mul_of_nonneg_right h2 (mul_nonneg ha hd)).trans_eq (mul_assoc _ _ _).symm)

private lemma sizeSum {a b d K : ℝ} (ha : 0 ≤ a) (hd : d ≤ a+b) (hk : 0 ≤ K) :
    K*b + K*d ≤ 2*K*(a+b) := by nlinarith [mul_le_mul_of_nonneg_left hd hk, mul_nonneg hk ha]

private lemma rearrange (C K a b : ℝ) : C*(2*K*a)*(K*b) = C*(2*K)*K*a*b := by ring

theorem costaSourceResidual_compact (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (S : Set ℂ) (hs : IsCompact S) (hreg : S ⊆ costaRegularParameters)
    (hne : ∀ z ∈ S, costaEuclideanCover z ≠ 0) (c : ℝ) (hc : 0 < c) :
    ∃ r > 0, ∃ M ≥ 0, ∀ (ε : ℝ) (hε : 0 < ε)
      (u v : CostaPhysicalHoleWeightedSource H ε hε α),
      ‖u‖ + ‖v‖ ≤ r →
      ∀ (p : CostaPhysicalHoleCarrier ε) (T : Set ℂ), Convex ℝ T →
      T ⊆ costaPhysicalHoleInteriorLift ε →
      let W := costaPhysicalHoleWeight H ε
      let P := costaPhysicalHoleInteriorReading ε
      c ≤ W p → (∀ z : costaPhysicalHoleInteriorLift ε, z.val ∈ T → c ≤ W (P z)) →
      ∀ x y : costaPhysicalHoleInteriorLift ε, x.val ∈ S → y.val ∈ S →
      x.val ∈ T → y.val ∈ T →
      P x ∈ ball p (W p / (8 * Real.pi)) → P y ∈ ball p (W p / (8 * Real.pi)) →
      ‖x.val-y.val‖ ≤ dist (P x) (P y) ^ (α : ℝ) →
      let R := costaSourceResidual H ε hε α D
      let B := M * (‖u‖ + ‖v‖) * ‖u-v‖
      ‖R u y - R v y‖ ≤ B ∧
      ‖(R u x - R v x) - (R u y - R v y)‖ ≤ B * dist (P x) (P y) ^ (α : ℝ) := by
  obtain ⟨r,hr,C,hC,h⟩ := costaNormalizedJetResidual_holder D ha S hs hreg hne
  let K := max (1/c) (1/c^(1+(α : ℝ)))
  have hk : 0 < K := lt_max_of_lt_left (by positivity)
  refine ⟨r/(2*K),by positivity,C*(2*K)*K,by positivity,?_⟩
  intro ε hε u v huv p T ht hi W P hp hw x y hx hy hxt hyt hpx hpy hd R B
  let J := costaSourceJet H ε hε α
  let δ := dist (P x) (P y) ^ (α : ℝ)
  have hδ : 0 ≤ δ := Real.rpow_nonneg dist_nonneg _
  have hdiv (t : ℝ) (ht : 0 ≤ t) : t/c ≤ K*t := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by rw [← one_div]; exact le_max_left _ _) ht
  have h0 (a : CostaPhysicalHoleWeightedSource H ε hε α)
      (z : costaPhysicalHoleInteriorLift ε) (hz : z.val ∈ T) : ‖J a z‖ ≤ K*‖a‖ :=
    (costaTimeReading_bound H ε hε α a z c hc (hw z hz)).trans (hdiv _ (norm_nonneg _))
  have h1 (a : CostaPhysicalHoleWeightedSource H ε hε α) :
      ‖J a x - J a y‖ ≤ K*‖a‖*δ := by
    refine (costaTimeReading_pair H ε hε α a p T ht hi c hc hw x y hxt hyt hpx hpy).trans
      (scalePair (norm_nonneg a) hc hp hδ hd (by positivity) rfl)
  have hsum := sizeSum (norm_nonneg u) (norm_sub_le u v) hk.le
  have h2 (z : costaPhysicalHoleInteriorLift ε) (hz : z.val ∈ T) :=
    (add_le_add (h0 v z hz) (h0 (u-v) z hz)).trans hsum
  have h3 := (add_le_add (h1 v) (h1 (u-v))).trans
    ((add_mul _ _ δ).symm.le.trans (mul_le_mul_of_nonneg_right hsum hδ))
  have he := h x.val hx y.val hy (J v x) (J v y) (J (u-v) x) (J (u-v) y)
    (2*K*(‖u‖+‖v‖)) (K*‖u-v‖) δ (by exact (mul_comm _ _).le.trans ((le_div_iff₀ (by positivity)).mp huv))
    hd (h2 x hxt) (h2 y hyt) (h0 (u-v) y hyt) h3 (h1 (u-v))
  have hj (z : costaPhysicalHoleInteriorLift ε) : J v z + J (u-v) z = J u z := by
    unfold J
    exact (congrArg (costaSourceJet H ε hε α v z + ·) (costaSourceJet_sub H ε hε α u v z)).trans (add_sub_cancel (J v z) (J u z))
  rw [hj x,hj y,rearrange C K (‖u‖+‖v‖) ‖u-v‖] at he
  exact he

end SteklovLean.Costa
