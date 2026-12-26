module

public import SteklovLean.Costa.FlowHeightEquation

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 800000

variable {E : Type}

def costaFrozenQuotient (F : E → ℂ → ℝ) (U : ℂ → E) (a : ℂ) (h : ℝ) (x : ℂ) :=
  -(F (U x) (x+a) - F (U x) x) / h

theorem costaFrozenQuotient_bound (F : E → ℂ → ℝ) (U : ℂ → E)
    (s : Set ℂ) (r M L α : ℝ) (hr : 0 ≤ r)
    (hd : ∀ x ∈ s, ∀ b ∈ closedBall (0:ℂ) r, DifferentiableAt ℝ (F (U x)) (x+b))
    (hm : ∀ x ∈ s, ∀ b ∈ closedBall (0:ℂ) r, ‖fderiv ℝ (F (U x)) (x+b)‖ ≤ M)
    (hl : ∀ x ∈ s, ∀ y ∈ s, ∀ b ∈ closedBall (0:ℂ) r,
      ‖fderiv ℝ (F (U x)) (x+b) - fderiv ℝ (F (U y)) (y+b)‖ ≤ L * dist x y ^ α)
    (a : ℂ) (h : ℝ) (ha : ‖a‖ ≤ r) (hh : ‖a‖ = |h|) (hne : h ≠ 0) :
    (∀ x ∈ s, ‖costaFrozenQuotient F U a h x‖ ≤ M) ∧
    ∀ x ∈ s, ∀ y ∈ s, dist (costaFrozenQuotient F U a h x)
      (costaFrozenQuotient F U a h y) ≤ L * dist x y ^ α := by
  let G := fun x b => F (U x) (x+b)
  let B := closedBall (0:ℂ) r
  have hg (x) (hx : x ∈ s) (b) (hb : b ∈ B) : DifferentiableAt ℝ (G x) b :=
    (hd x hx b hb).comp (f := fun t => x+t) b (differentiableAt_const _ |>.add differentiableAt_id)
  have ht (x b) : fderiv ℝ (G x) b = fderiv ℝ (F (U x)) (x+b) := fderiv_comp_add_left _
  have hmv (f : ℂ → ℝ) (C : ℝ) (hf : ∀ b ∈ B, DifferentiableAt ℝ f b)
      (hc : ∀ b ∈ B, ‖fderiv ℝ f b‖ ≤ C) : ‖-(f a - f 0) / h‖ ≤ C := by
    rw [norm_div,norm_neg,Real.norm_eq_abs h,div_le_iff₀ (abs_pos.mpr hne),← hh]
    simpa using (convex_closedBall (0:ℂ) r).norm_image_sub_le_of_norm_fderiv_le hf hc
      (mem_closedBall_self hr) (show a ∈ B by simpa [B] using ha)
  constructor
  · intro x hx
    simpa [costaFrozenQuotient,G] using hmv (G x) M (hg x hx)
      (fun b hb => by rw [ht]; exact hm x hx b hb)
  intro x hx y hy
  have hxy := hmv (G x - G y) (L * dist x y ^ α) (fun b hb => (hg x hx b hb).sub (hg y hy b hb))
    (fun b hb => by rw [fderiv_sub (hg x hx b hb) (hg y hy b hb),ht,ht]; exact hl x hx y hy b hb)
  rw [dist_eq_norm]
  unfold costaFrozenQuotient
  rw [← sub_div]
  simp only [Pi.sub_apply,G,add_zero] at hxy
  convert hxy using 3
  ring

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def costaFrozenGradient (G : V × E → ℝ) (j : (V × E) × (ℂ →L[ℝ] V)) :=
  (fderiv ℝ G j.1).comp (j.2.prod (0 : ℂ →L[ℝ] E))

theorem costaFrozenGradient_smooth (G : V × E → ℝ) (p : V × E) (A : ℂ →L[ℝ] V)
    (h : ContDiffAt ℝ 2 G p) : ContDiffAt ℝ 1 (costaFrozenGradient G) (p,A) := by
  have hd : ContDiffAt ℝ 1 (fun j : (V × E) × (ℂ →L[ℝ] V) => fderiv ℝ G j.1) (p,A) :=
    (h.fderiv_right (m := 1) (by norm_num)).comp (p,A) contDiffAt_fst
  unfold costaFrozenGradient
  have hp : ContDiffAt ℝ 1 (fun j : (V × E) × (ℂ →L[ℝ] V) =>
      j.2.prod (0 : ℂ →L[ℝ] E)) (p,A) := by
    have he : (fun j : (V × E) × (ℂ →L[ℝ] V) => j.2.prod (0 : ℂ →L[ℝ] E)) =
        fun j => (ContinuousLinearMap.inl ℝ V E).comp j.2 := by
      funext j
      ext v <;> simp
    rw [he]
    exact contDiffAt_const.clm_comp contDiffAt_snd
  exact hd.clm_comp hp

theorem costaFrozenGradient_eq (G : V × E → ℝ) (P : ℂ → V) (u : E) (y : ℂ)
    (hg : DifferentiableAt ℝ G (P y,u)) (hp : DifferentiableAt ℝ P y) :
    fderiv ℝ (fun z => G (P z,u)) y = costaFrozenGradient G ((P y,u),fderiv ℝ P y) :=
  (hg.hasFDerivAt.comp (f := fun z => (P z,u)) y
    (hp.hasFDerivAt.prodMk (hasFDerivAt_const u y))).fderiv

theorem costaFrozen_local_estimate (G : V × E → ℝ) (P : ℂ → V) (U : ℂ → E) (x : ℂ)
    (hg : ContDiffAt ℝ 2 G (P x,U x)) (hp : ContDiffAt ℝ 1 P x) (hu : ContinuousAt U x)
    (α L : ℝ) (s : Set ℂ)
    (hj : ∀ y ∈ s, ∀ z ∈ s, ∀ b : ℂ, y+b ∈ s → z+b ∈ s →
      dist ((P (y+b),U y),fderiv ℝ P (y+b)) ((P (z+b),U z),fderiv ℝ P (z+b)) ≤
        L * dist y z ^ α) (hs : s ∈ 𝓝 x) :
    ∃ r M C : ℝ, 0 < r ∧ 0 < M ∧ 0 ≤ C ∧
    ∀ a : ℂ, ∀ h : ℝ, ‖a‖ ≤ r → ‖a‖ = |h| → h ≠ 0 →
      let Q := costaFrozenQuotient (fun u z => G (P z,u)) U a h
      (∀ y ∈ closedBall x r, ‖Q y‖ ≤ M) ∧ ∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r,
        dist (Q y) (Q z) ≤ C * dist y z ^ α := by
  let J := fun p : ℂ × ℂ => ((P (p.1+p.2),U p.1), fderiv ℝ P (p.1+p.2))
  let j := ((P x,U x),fderiv ℝ P x)
  have hd := costaFrozenGradient_smooth G (P x,U x) (fderiv ℝ P x) hg
  obtain ⟨K,T,hT,hK⟩ := hd.exists_lipschitzOnWith
  let M := ‖costaFrozenGradient G j‖ + 1
  have ht : ∀ᶠ p : ℂ × ℂ in 𝓝 (x,0), J p ∈ T ∧ ‖costaFrozenGradient G (J p)‖ < M ∧
      DifferentiableAt ℝ G (J p).1 ∧ DifferentiableAt ℝ P (p.1+p.2) ∧ p.1+p.2 ∈ s := by
    have ha : Tendsto (fun p : ℂ × ℂ => p.1+p.2) (𝓝 (x,0)) (𝓝 x) := by
      simpa [Pi.add_def] using (continuous_fst.add continuous_snd).tendsto (x,(0:ℂ))
    have hJ : Tendsto J (𝓝 (x,0)) (𝓝 j) :=
      ((hp.continuousAt.tendsto.comp ha).prodMk_nhds
        (hu.tendsto.comp (continuous_fst.tendsto _))).prodMk_nhds
          ((hp.fderiv_right (m := 0) (by norm_num)).continuousAt.tendsto.comp ha)
    filter_upwards [hJ hT,(hd.continuousAt.norm.tendsto.comp hJ).eventually
      (gt_mem_nhds (show ‖costaFrozenGradient G j‖ < M by unfold M; linarith)),
      ((continuous_fst.tendsto j).comp hJ).eventually (hg.eventually (by simp)),ha.eventually (hp.eventually (by simp)),ha hs]
      with p h1 h2 h3 h4 h5
    exact ⟨h1,h2,h3.differentiableAt (by norm_num),h4.differentiableAt one_ne_zero,h5⟩
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp ht
  have hb (y b : ℂ) (hy : y ∈ closedBall x (r/2)) (hb : b ∈ closedBall (0:ℂ) (r/2)) :=
    hr' (show (y,b) ∈ ball (x,0) r by
      rw [mem_ball,Prod.dist_eq,max_lt_iff]
      exact ⟨(mem_closedBall.mp hy).trans_lt (by linarith),(mem_closedBall.mp hb).trans_lt (by linarith)⟩)
  refine ⟨r/2,M,K * |L|,by positivity,by unfold M; positivity,by positivity,?_⟩
  intro a h ha hh hn
  have he (y) (hy : y ∈ closedBall x (r/2)) (b) (hb' : b ∈ closedBall (0:ℂ) (r/2)) :=
    costaFrozenGradient_eq G P (U y) (y+b) (hb y b hy hb').2.2.1 (hb y b hy hb').2.2.2.1
  apply costaFrozenQuotient_bound _ _ _ (r/2) _ _ _ (by positivity) _ _ _ a h ha hh hn
  · intro y hy b hb'
    exact (hb y b hy hb').2.2.1.comp (f := fun z => (P z,U y)) (y+b)
      ((hb y b hy hb').2.2.2.1.prodMk (differentiableAt_const _))
  · intro y hy b hb'
    rw [he y hy b hb']
    exact (hb y b hy hb').2.1.le
  · intro y hy z hz b hb'
    rw [he y hy b hb',he z hz b hb',← dist_eq_norm,mul_assoc]
    have hys (w) (hw : w ∈ closedBall x (r/2)) : w ∈ s := by
      simpa using (hb w 0 hw (mem_closedBall_self (by positivity))).2.2.2.2
    exact (hK.dist_le_mul _ (hb y b hy hb').1 _ (hb z b hz hb').1).trans
      (mul_le_mul_of_nonneg_left ((hj y (hys y hy) z (hys z hz) b
        (hb y b hy hb').2.2.2.2 (hb z b hz hb').2.2.2.2).trans
          (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))) K.coe_nonneg)

local notation "Grad" => (ℂ →L[ℝ] ℝ)
local notation "Hess" => (ℂ →L[ℝ] ℂ →L[ℝ] ℝ)

def costaHeightForcing (K : ℂ × ℝ → Space) (u : ℂ → ℝ) :=
  costaFrozenQuotient (fun U z => costaHeightOperator K (z,u z) (fderiv ℝ u z) U)
    (fderiv ℝ (fderiv ℝ u))

theorem costaHeightForcing_bound (K : ℂ × ℝ → Space) (u : ℂ → ℝ) (x : ℂ)
    (hk : ContDiffAt ℝ ∞ K (x,u x)) (hi : Function.Injective (fderiv ℝ K (x,u x)))
    (hu : ContDiffAt ℝ 2 u x) (α L : ℝ) (hα : α ≤ 1)
    (s : Set ℂ) (hs : s ∈ 𝓝 x)
    (hh : ∀ y ∈ s, ∀ z ∈ s,
      dist (fderiv ℝ (fderiv ℝ u) y) (fderiv ℝ (fderiv ℝ u) z) ≤ L * dist y z ^ α) :
    ∃ r M C : ℝ, 0 < r ∧ 0 < M ∧ 0 ≤ C ∧
    ∀ a : ℂ, ∀ h : ℝ, ‖a‖ ≤ r → ‖a‖ = |h| → h ≠ 0 →
      let Q := costaHeightForcing K u a h
      (∀ y ∈ closedBall x r, ‖Q y‖ ≤ M) ∧ ∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r,
        dist (Q y) (Q z) ≤ C * dist y z ^ α := by
  let P := fun z => ((z,u z),fderiv ℝ u z)
  let U := fderiv ℝ (fderiv ℝ u)
  let G := fun p : ((ℂ × ℝ) × Grad) × Hess => costaHeightOperator K p.1.1 p.1.2 p.2
  have hg : ContDiffAt ℝ 2 G (P x,U x) := by
    have he := (costaHeight_smooth K x (u x) (fderiv ℝ u x) (U x) hk hi).of_le
      (show (2 : WithTop ℕ∞) ≤ ∞ by simp)
    exact he.comp (f := fun p : ((ℂ × ℝ) × Grad) × Hess => (p.1.1,p.1.2,p.2))
      (P x,U x) (by fun_prop)
  have hp : ContDiffAt ℝ 1 P x :=
    (contDiffAt_id.prodMk (hu.of_le (by norm_num))).prodMk (hu.fderiv_right (by norm_num))
  obtain ⟨B,T,hT,hB⟩ := hp.exists_lipschitzOnWith
  let S := s ∩ T ∩ ball x (1/2) ∩ {y | ContDiffAt ℝ 2 u y}
  have hS : S ∈ 𝓝 x := inter_mem (inter_mem (inter_mem hs hT)
    (ball_mem_nhds _ (by norm_num))) (hu.eventually (by simp))
  let C := max (B:ℝ) L
  refine costaFrozen_local_estimate G P U x hg hp
    ((hu.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
    α C S ?_ hS
  have hP (y) (hy : y ∈ S) (z) (hz : z ∈ S) : dist (P y) (P z) ≤ C * dist y z ^ α := by
    by_cases h : y = z
    · subst z
      rw [dist_self]
      exact mul_nonneg (le_max_of_le_left B.coe_nonneg) (by positivity)
    have hd : dist y z ≤ 1 := by
      linarith [dist_triangle_right y z x,mem_ball.mp hy.1.2,mem_ball.mp hz.1.2]
    exact (hB.dist_le_mul _ hy.1.1.2 _ hz.1.1.2).trans
      (mul_le_mul (le_max_left _ _) (by simpa using
        Real.rpow_le_rpow_of_exponent_ge (dist_pos.mpr h) hd hα)
        dist_nonneg (le_max_of_le_left B.coe_nonneg))
  have hU (y) (hy : y ∈ S) (z) (hz : z ∈ S) : dist (U y) (U z) ≤ C * dist y z ^ α :=
    (hh y hy.1.1.1 z hz.1.1.1).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hd (y) (hy : y ∈ S) : fderiv ℝ P y =
      ((ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ u y)).prod (U y) :=
    (((hasFDerivAt_id y).prodMk ((show ContDiffAt ℝ 2 u y from hy.2).differentiableAt (by norm_num)).hasFDerivAt).prodMk
      (((show ContDiffAt ℝ 2 u y from hy.2).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt).fderiv
  intro y hy z hz b h1 h2
  have h3 := hP _ h1 _ h2
  have h4 := hU _ h1 _ h2
  rw [dist_add_right] at h3 h4
  rw [Prod.dist_eq,Prod.dist_eq,hd _ h1,hd _ h2]
  refine max_le (max_le h3 (hU _ hy _ hz)) ?_
  rw [dist_eq_norm]
  change ‖((ContinuousLinearMap.id ℝ ℂ - ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ u (y+b) - fderiv ℝ u (z+b))).prod
    (U (y+b) - U (z+b))‖ ≤ _
  simp only [ContinuousLinearMap.opNorm_prod,Prod.norm_def,sub_self,norm_zero]
  exact max_le (max_le ((dist_nonneg).trans h3) (by
    rw [← dist_eq_norm]; simp only [P,Prod.dist_eq] at h3; exact (le_max_right _ _).trans h3)) (by rwa [← dist_eq_norm])

set_option maxHeartbeats 2200000 in
theorem costaArticle_height_forcing (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) (hα : α ≤ 1)
    (u : CostaPhysicalHoleWeightedSource H ε hε α)
    (x : costaPhysicalHoleInteriorLift ε) (hx : x.val ∈ costaRegularParameters) :
    ∃ r M C : ℝ, 0 < r ∧ 0 < M ∧ 0 ≤ C ∧
    ∀ a : ℂ, ∀ h : ℝ, ‖a‖ ≤ r → ‖a‖ = |h| → h ≠ 0 →
      let Q := costaHeightForcing (costaArticleSectionKernel D) (costaTimeReading H ε hε α u) a h
      (∀ y ∈ closedBall x.val r, ‖Q y‖ ≤ M) ∧ ∀ y ∈ closedBall x.val r, ∀ z ∈ closedBall x.val r,
        dist (Q y) (Q z) ≤ C * dist y z ^ (α:ℝ) := by
  let π₀ := costaPhysicalHoleInteriorReading ε
  let w := costaPhysicalHoleWeight H ε (π₀ x)
  have hw : 0 < w := costaPhysicalHoleWeight_pos H ε hε _
  have hn := costaMeridian_lift_nonzero D ha H ε hε x hx
  have hi := (costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds x.property
  refine costaHeightForcing_bound _ _ x.val (costaArticleSectionKernel_smooth D ha hx hn _)
    (costaArticleSectionKernel_injective D ha hx hn _)
    ((costaPhysicalHoleWeightedSource_contDiffOn H ε hε α u).contDiffAt hi)
    α (‖u‖ / w ^ (1+(α:ℝ))) (by exact_mod_cast hα)
    (costaPhysicalHoleInteriorLift ε ∩ ball x.val (w / (8 * Real.pi)))
    (inter_mem hi (ball_mem_nhds _ (by positivity))) ?_
  intro y hy z hz
  have hdist (v b : costaPhysicalHoleInteriorLift ε) : dist (π₀ v) (π₀ b) ≤ dist v.val b.val := by
    change dist (costaTorusProjection v.val) (costaTorusProjection b.val) ≤ _
    simpa using costaTorusProjection_lipschitz.dist_le_mul v.val b.val
  have ht := costaTimeReading_hessian_pair H ε hε α u (π₀ x) ⟨y,hy.1⟩ ⟨z,hz.1⟩
    (mem_ball.mpr ((hdist _ x).trans_lt (mem_ball.mp hy.2)))
    (mem_ball.mpr ((hdist _ x).trans_lt (mem_ball.mp hz.2)))
  rw [@dist_eq_norm Hess _,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact ht.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow dist_nonneg (hdist _ _) α.coe_nonneg) (norm_nonneg _))

end SteklovLean.Costa
