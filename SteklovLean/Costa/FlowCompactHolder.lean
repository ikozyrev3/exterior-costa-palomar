module

public import SteklovLean.Costa.FlowCompactPair
public import SteklovLean.Costa.FlowCompactTaylor

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set
open scoped RealInnerProductSpace ContDiff
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 600000

def costaJetMultiplier (z : ℂ) : ℝ :=
  (⟪fderiv ℝ costaEuclideanCover z 1, fderiv ℝ costaEuclideanCover z 1⟫ ^ 3)⁻¹

theorem costaJetMultiplier_eq (q : costaRegularTorusOpen) :
    costaJetMultiplier (Quotient.out (q : CostaParameterTorus)) =
      (costaConformalMetricFactor q ^ 3)⁻¹ := by
  unfold costaJetMultiplier costaConformalMetricFactor
  rw [costaEuclideanCover_conformal_metric (costa_chart_center_regular q)]
  simp

theorem costaJetMultiplier_smooth {z : ℂ} (hz : z ∈ costaRegularParameters) :
    ContDiffAt ℝ 1 costaJetMultiplier z := by
  have h : ContDiffAt ℝ 1 (fun y => fderiv ℝ costaEuclideanCover y 1) z :=
    ((contDiffAt_costaEuclideanCover hz).fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const
  apply ((h.inner ℝ h).pow 3).inv
  rw [costaEuclideanCover_conformal_metric hz]
  simpa using pow_ne_zero 3 (costaRealDifferential_length_pos hz).ne'

def costaNormalizedJetResidual (D : CostaBackground) (z : ℂ) (j : CostaTimeJet) : ℝ :=
  costaJetMultiplier z * costaArticleJetResidual D z j

lemma productDiff (m n x y : ℝ) :
    ‖m*x-n*y‖ ≤ ‖m‖ * ‖x-y‖ + ‖m-n‖ * ‖y‖ := by
  rw [← norm_mul, ← norm_mul]
  exact (show m*x-n*y = m*(x-y)+(m-n)*y by ring) ▸ norm_add_le _ _

/-- Uniform compact Hölder difference bound for the normalized nonlinear
term. The input bounds use A for the combined size and B for the difference. -/
theorem costaNormalizedJetResidual_holder (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (S : Set ℂ) (hs : IsCompact S) (hreg : S ⊆ costaRegularParameters)
    (hne : ∀ z ∈ S, costaEuclideanCover z ≠ 0) :
    ∃ r > 0, ∃ C ≥ 0, ∀ p ∈ S, ∀ q ∈ S, ∀ x y a b : CostaTimeJet,
      ∀ A B δ : ℝ, A ≤ r → ‖p-q‖ ≤ δ →
      ‖x‖ + ‖a‖ ≤ A → ‖y‖ + ‖b‖ ≤ A → ‖b‖ ≤ B →
      ‖x-y‖ + ‖a-b‖ ≤ A * δ → ‖a-b‖ ≤ B * δ →
      let R := costaNormalizedJetResidual D
      ‖R q (y+b) - R q y‖ ≤ C*A*B ∧
      ‖(R p (x+a) - R p x) - (R q (y+b) - R q y)‖ ≤ C*A*B*δ := by
  have hm (z) (hz : z ∈ S) := costaJetMultiplier_smooth (hreg hz)
  have hl : LocallyLipschitzOn S costaJetMultiplier := by
    intro z hz
    obtain ⟨L,T,hT,hL⟩ := (hm z hz).exists_lipschitzOnWith
    exact ⟨L,T,mem_nhdsWithin_of_mem_nhds hT,hL⟩
  obtain ⟨K,hK⟩ := hl.exists_lipschitzOnWith_of_compact hs
  obtain ⟨P,hP⟩ := hs.exists_bound_of_continuousOn
    (show ContinuousOn costaJetMultiplier S from fun z hz => (hm z hz).continuousAt.continuousWithinAt)
  obtain ⟨s,hs',L,hL,M,hM,hpair⟩ := costaArticleJetResidual_pair D ha S hs hreg hne
  obtain ⟨t,ht,N,hN,hpt⟩ := compactFiber_taylor_difference S hs
    (fun p : ℂ × CostaTimeJet => costaArticleScalarJet (costaArticleSectionKernel D) p.1 p.2)
    (fun z hz => (costaArticleScalarJet_smooth _ (hreg hz)
      (costaArticleSectionKernel_data D ha (hreg hz) (hne z hz)).1).of_le (by simp))
  let C := |P| * N + (|P| * (2*L+2*M) + K*N)
  refine ⟨min s (min t 1),by positivity,C,by unfold C; positivity,?_⟩
  intro p hp q hq x y a b A B δ hr hd hx hy hb hxy hab R
  have hA := (add_nonneg (norm_nonneg x) (norm_nonneg a)).trans hx
  have hB := (norm_nonneg b).trans hb
  have hδ := (norm_nonneg (p-q)).trans hd
  obtain ⟨hAs,hAt,hA1⟩ := (show A ≤ s ∧ A ≤ t ∧ A ≤ 1 by simpa using hr)
  let U := costaArticleJetResidual D
  have hy' : ‖y‖ ≤ A := (le_add_of_nonneg_right (norm_nonneg b)).trans hy
  have hsum := (norm_add_le y b).trans hy
  have h0 : ‖U q (y+b) - U q y‖ ≤ N*A*B := by
    have h := hpt q hq y (y+b) (hy'.trans hAt) (hsum.trans hAt)
    rw [add_sub_cancel_left y b] at h
    exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (max_le hy' hsum) hN)
      hb (norm_nonneg _) (by positivity))
  have h1 : ‖(U p (x+a) - U p x) - (U q (y+b) - U q y)‖ ≤ (2*L+2*M)*A*B*δ := by
    refine (hpair p hp q hq x y a b (hx.trans hAs) (hy.trans hAs)).trans ?_
    have hdist := add_le_add hd (hxy.trans (mul_le_of_le_one_left hδ hA1))
    calc
      _ ≤ L*A*(B*δ) + (L*(A*δ) + M*(δ+δ)*A)*B := by gcongr
      _ = _ := by ring
  have hP' (z) (hz : z ∈ S) := (hP z hz).trans (le_abs_self P)
  unfold R costaNormalizedJetResidual
  rw [← mul_sub, ← mul_sub]
  constructor
  · rw [norm_mul]
    refine (mul_le_mul (hP' q hq) h0 (norm_nonneg _) (abs_nonneg _)).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    have hc : |P| * N ≤ C := le_add_of_nonneg_right (by positivity)
    gcongr
  · refine (productDiff _ _ _ _).trans ?_
    have hK' := (hK.norm_sub_le hp hq).trans (mul_le_mul_of_nonneg_left hd K.coe_nonneg)
    calc
      _ ≤ |P| * ((2*L+2*M)*A*B*δ) + K*δ*(N*A*B) := by gcongr; exact hP' p hp
      _ = (|P| * (2*L+2*M) + K*N)*A*B*δ := by ring
      _ ≤ _ := by
        have hc : |P| * (2*L+2*M) + K*N ≤ C := le_add_of_nonneg_left (by positivity)
        gcongr

open InnerProductSpace Laplacian

local instance localInstance_f2f6443b_1 : Module ℝ CostaTimeJet := (inferInstance : NormedSpace ℝ CostaTimeJet).toModule


end SteklovLean.Costa
