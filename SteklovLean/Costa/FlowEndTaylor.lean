module

public import SteklovLean.Costa.FlowEndTimeJet

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

noncomputable section
namespace SteklovLean.Costa
open Metric Filter Set CostaChallenge
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1400000

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem fiberResidual (F : V × E → ℝ) (z : V)
    (hf : ContDiffAt ℝ 3 F (z,0)) (v w : E) :
    costaFirstOrderRemainder (fun j => F (z,j)) 0 (v+w) -
      costaFirstOrderRemainder (fun j => F (z,j)) 0 v =
      F ((z,0)+(0,v)+(0,w)) - F ((z,0)+(0,v)) - fderiv ℝ F (z,0) (0,w) := by
  have hd := ((hf.differentiableAt (by norm_num)).hasFDerivAt.comp (0 : E)
    ((hasFDerivAt_const (𝕜 := ℝ) z (0 : E)).prodMk (hasFDerivAt_id (𝕜 := ℝ) 0))).fderiv
  change fderiv ℝ (fun j => F (z,j)) 0 = _ at hd
  unfold costaFirstOrderRemainder
  rw [sub_zero, sub_zero, map_add, hd]
  simp
  ring

theorem costaLipGerm_taylor [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
    (d : ℂ → V) (hd : CostaLipGerm d) (F : V × E → ℝ) (hf : ContDiff ℝ ∞ F) :
    ∃ R > 0, ∃ r > 0, ∃ C ≥ 0, ∀ p q : ℂ, ‖p‖ < R → ‖q‖ < R →
      ∀ x y a b : E, ∀ A B δ : ℝ, A ≤ r → ‖p-q‖ ≤ δ →
      ‖x‖ + ‖a‖ ≤ A → ‖y‖ + ‖b‖ ≤ A → ‖b‖ ≤ B →
      ‖x-y‖ + ‖a-b‖ ≤ A * δ → ‖a-b‖ ≤ B * δ →
      let U := fun z => costaFirstOrderRemainder (fun j => F (d z,j)) 0
      ‖U q (y+b) - U q y‖ ≤ C*A*B ∧
      ‖(U p (x+a) - U p x) - (U q (y+b) - U q y)‖ ≤ C*A*B*δ := by
  obtain ⟨K,hK,S,hs,h⟩ := hd
  obtain ⟨R,hR,hu⟩ := Metric.mem_nhds_iff.mp hs
  let T := closedBall (d 0) (K*R)
  have mem (p : ℂ) (hp : ‖p‖ < R) : p ∈ S := hu (by simpa using hp)
  have ht (p : ℂ) (hp : ‖p‖ < R) : d p ∈ T := by
    unfold T
    rw [mem_closedBall,dist_eq_norm]
    exact (h _ (mem p hp) _ (mem_of_mem_nhds hs)).trans
      (mul_le_mul_of_nonneg_left (by simpa using hp.le) hK)
  have hf' (z) : ContDiffAt ℝ 3 F z := hf.contDiffAt.of_le (by simp)
  obtain ⟨r,hr,L,hL,M,hM,hpair⟩ := compactTaylor_pair (T ×ˢ ({0} : Set E))
    ((isCompact_closedBall _ _).prod isCompact_singleton) F (fun z _ => hf' z)
  let C := 2*L + M*(K+1)
  refine ⟨R,hR,min r 1,by positivity,C,by unfold C; positivity,?_⟩
  intro p q hp hq x y a b A B δ hr' hd' hx hy hb hxy hab U
  have hA := (add_nonneg (norm_nonneg x) (norm_nonneg a)).trans hx
  have hB := (norm_nonneg b).trans hb
  have hδ := (norm_nonneg _).trans hd'
  obtain ⟨har,ha1⟩ := le_min_iff.mp hr'
  have pair (p q : ℂ) (hp : ‖p‖ < R) (hq : ‖q‖ < R) (x y a b : E)
      (hx : ‖x‖ + ‖a‖ ≤ A) (hy : ‖y‖ + ‖b‖ ≤ A) :
      let t := ‖x-y‖ + ‖a-b‖
      ‖(U p (x+a) - U p x) - (U q (y+b) - U q y)‖ ≤
        L*(‖x‖+‖a‖)*‖a-b‖ + (L*t + M*(‖d p-d q‖+t)*(‖y‖+‖b‖))*‖b‖ := by
    unfold U
    rw [fiberResidual F _ (hf' _),fiberResidual F _ (hf' _)]
    have hh := hpair (d p,0) ⟨ht p hp,rfl⟩ (d q,0) ⟨ht q hq,rfl⟩ (0,x) (0,y) (0,a) (0,b)
      (by simpa [Prod.norm_def] using hx.trans har) (by simpa [Prod.norm_def] using hy.trans har)
    simpa [Prod.norm_def] using hh
  constructor
  · have h0 := pair q q hq hq y y b 0 hy (by simpa using
      (le_add_of_nonneg_right (norm_nonneg b)).trans hy)
    simp only [add_zero,sub_self,sub_zero,norm_zero,mul_zero] at h0
    have hl : L ≤ C := by unfold C; nlinarith [mul_nonneg hM hK]
    exact h0.trans (by gcongr)
  · refine (pair p q hp hq x y a b hx hy).trans ?_
    have hd'' := (h _ (mem p hp) _ (mem q hq)).trans (mul_le_mul_of_nonneg_left hd' hK)
    have ht' := add_le_add hd'' (hxy.trans (mul_le_of_le_one_left hδ ha1))
    calc
      _ ≤ L*A*(B*δ) + (L*(A*δ) + M*(K*δ+δ)*A)*B := by gcongr
      _ = _ := by unfold C; ring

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


local instance endTaylorJetModule : Module ℝ CostaTimeJet := (inferInstance : NormedSpace ℝ CostaTimeJet).toModule
local instance endTaylorDataModule : Module ℝ CostaEndTimeData := (inferInstance : NormedSpace ℝ CostaEndTimeData).toModule
local instance endTaylorTimeFinite : FiniteDimensional ℝ CostaTimeJet := by infer_instance
local instance endTaylorMatrixFinite : FiniteDimensional ℝ CostaEndMatrix := by infer_instance
local instance endTaylorParamFinite : FiniteDimensional ℝ CostaEndParameters := by infer_instance
lemma finitePair [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] :
    FiniteDimensional ℝ (V × E) := by infer_instance
local instance endTaylorDataFinite : FiniteDimensional ℝ CostaEndTimeData :=
  finitePair (V := CostaEndParameters) (E := CostaTimeJet)

theorem end_estimate (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    {o : ℂ} (ho : o ∈ ({0,1 / 2,Complex.I / 2} : Set ℂ)) :
    ∃ R > 0, ∃ U : ℂ → CostaTimeJet → ℝ, ∃ r > 0, ∃ C ≥ 0,
      (∀ z : ℂ, z ≠ o → ‖z-o‖ < R → ∀ u : ℂ → ℝ, ContDiffAt ℝ 2 u z → |u z| < 1/6 →
        U z (costaTimeJet u z) = costaNormalizedJetResidual D z (costaTimeJet u z)) ∧
      ∀ p q : ℂ, ‖p-o‖ < R → ‖q-o‖ < R → ∀ x y a b : CostaTimeJet,
      ∀ A B δ : ℝ, A ≤ r → ‖p-q‖ ≤ δ →
      ‖x‖ + ‖a‖ ≤ A → ‖y‖ + ‖b‖ ≤ A → ‖b‖ ≤ B →
      ‖x-y‖ + ‖a-b‖ ≤ A * δ → ‖a-b‖ ≤ B * δ →
      ‖U q (y+b) - U q y‖ ≤ C*A*B ∧
      ‖(U p (x+a) - U p x) - (U q (y+b) - U q y)‖ ≤ C*A*B*δ := by
  obtain ⟨d,hl,he⟩ := costaEndTimePolynomial_residual D ha ho
  obtain ⟨s,hs,hsub⟩ := Metric.mem_nhdsWithin_iff.mp he
  obtain ⟨t,ht,r,hr,C,hC,h⟩ := costaLipGerm_taylor d hl costaEndTimePolynomial
    costaEndTimePolynomial_smooth
  refine ⟨min s t,by positivity,fun z => costaFirstOrderRemainder (fun j => costaEndTimePolynomial (d (z-o),j)) 0, ?_⟩
  refine ⟨r,hr,C,hC,?_,?_⟩
  · intro z hne hdz u hu hs'
    have hz' := hsub (show z-o ∈ Metric.ball (0 : ℂ) s ∩ ({0} : Set ℂ)ᶜ from
      ⟨by simpa using (lt_min_iff.mp hdz).1,sub_ne_zero.mpr hne⟩)
    have hval := hz' u
    rw [add_sub_cancel] at hval
    exact (hval hu hs').symm
  intro p q hp hq x y a b A B δ hr' hd
  exact h (p-o) (q-o) (lt_min_iff.mp hp).2 (lt_min_iff.mp hq).2 x y a b A B δ hr'
    (by simpa using hd)

set_option maxHeartbeats 10000000
theorem costaSourceResidual_end (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    {o : ℂ} (ho : o ∈ ({0,1 / 2,Complex.I / 2} : Set ℂ)) (c : ℝ) (hc : 0 < c) :
    ∃ R₀ > 0, ∃ r > 0, ∃ M ≥ 0, ∀ (ε : ℝ) (hε : 0 < ε)
      (u v : CostaPhysicalHoleWeightedSource H ε hε α),
      ‖u‖ + ‖v‖ ≤ r →
      ∀ (p : CostaPhysicalHoleCarrier ε) (T : Set ℂ), Convex ℝ T →
      T ⊆ costaPhysicalHoleInteriorLift ε →
      let W := costaPhysicalHoleWeight H ε
      let P := costaPhysicalHoleInteriorReading ε
      c ≤ W p → (∀ z : costaPhysicalHoleInteriorLift ε, z.val ∈ T → c ≤ W (P z)) →
      ∀ x y : costaPhysicalHoleInteriorLift ε, x.val ≠ o → y.val ≠ o →
      ‖x.val-o‖ < R₀ → ‖y.val-o‖ < R₀ →
      x.val ∈ T → y.val ∈ T →
      P x ∈ ball p (W p / (8 * Real.pi)) → P y ∈ ball p (W p / (8 * Real.pi)) →
      ‖x.val-y.val‖ ≤ dist (P x) (P y) ^ (α : ℝ) →
      let R := costaSourceResidual H ε hε α D
      let B := M * (‖u‖ + ‖v‖) * ‖u-v‖
      ‖R u y - R v y‖ ≤ B ∧
      ‖(R u x - R v x) - (R u y - R v y)‖ ≤ B * dist (P x) (P y) ^ (α : ℝ) := by

  obtain ⟨R₀,hR,U,r,hr,C,hC,he,h⟩ := end_estimate D ha ho
  let K := max (1/c) (1/c^(1+(α : ℝ)))
  have hk : 0 < K := lt_max_of_lt_left (by positivity)
  refine ⟨R₀,hR,min r (1/12)/(2*K),by positivity,C*(2*K)*K,by positivity,?_⟩
  intro ε hε u v huv p T ht hi W P hp hw x y hxo hyo hx hy hxt hyt hpx hpy hd R B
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

  have hsmall : 2*K*(‖u‖+‖v‖) ≤ min r (1/12) :=
    (mul_comm _ _).le.trans ((le_div_iff₀ (by positivity)).mp huv)
  have he' := h x.val y.val hx hy
    (J v x) (J v y) (J (u-v) x) (J (u-v) y)
    (2*K*(‖u‖+‖v‖)) (K*‖u-v‖) δ (le_min_iff.mp hsmall).1
    hd (h2 x hxt) (h2 y hyt) (h0 (u-v) y hyt) h3 (h1 (u-v))
  have eq (a : CostaPhysicalHoleWeightedSource H ε hε α) (ha' : ‖a‖ ≤ ‖u‖+‖v‖)
      (z : costaPhysicalHoleInteriorLift ε) (hz : z.val ∈ T)
      (hne : z.val ≠ o) (hdz : ‖z.val-o‖ < R₀) :
      U z.val
        (J a z) = R a z := by
    have hh : ContDiffAt ℝ 2 (costaTimeReading H ε hε α a) z.val :=
      (costaPhysicalHoleWeightedSource_contDiffOn H ε hε α a).contDiffAt
        ((costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds z.property)
    have hn : |costaTimeReading H ε hε α a z.val| < 1/6 := by
      have hj : ‖J a z‖ ≤ K*(‖u‖+‖v‖) := (h0 a z hz).trans (mul_le_mul_of_nonneg_left ha' hk.le)
      have hfst : |costaTimeReading H ε hε α a z.val| ≤ ‖J a z‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_fst_le (J a z)
      refine lt_of_le_of_lt (hfst.trans hj) (lt_of_le_of_lt ?_ (show (1:ℝ)/12 < 1/6 by norm_num))
      exact le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hk.le (by norm_num : (1:ℝ) ≤ 2)) (add_nonneg (norm_nonneg u) (norm_nonneg v))) (le_min_iff.mp hsmall).2
    exact he z.val hne hdz _ hh hn
  have hj (z : costaPhysicalHoleInteriorLift ε) : J v z + J (u-v) z = J u z := by
    unfold J
    exact (congrArg (costaSourceJet H ε hε α v z + ·) (costaSourceJet_sub H ε hε α u v z)).trans (add_sub_cancel (J v z) (J u z))

  have hu : ‖u‖ ≤ ‖u‖+‖v‖ := le_add_of_nonneg_right (norm_nonneg v)
  have hv : ‖v‖ ≤ ‖u‖+‖v‖ := le_add_of_nonneg_left (norm_nonneg u)
  rw [hj x,hj y,eq u hu x hxt hxo hx,eq u hu y hyt hyo hy,
    eq v hv x hxt hxo hx,eq v hv y hyt hyo hy,rearrange C K (‖u‖+‖v‖) ‖u-v‖] at he'
  exact he'

end SteklovLean.Costa
