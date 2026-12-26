module

public import SteklovLean.Costa.ArticleConformalArea

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

noncomputable section
namespace SteklovLean.Costa
open Set Filter Metric
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 400000

abbrev U := costaArticle_upperHalfDisk
def L (r : ℝ) := closedBall (0 : ℂ) r ∩ {z | z.im ≤ 0}
def R (k : ℝ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.id ℝ ℂ - k • Complex.imCLM.smulRight Complex.I

lemma mapsR {k r : ℝ} (hk : 1 ≤ k) (hk' : k ≤ 3) :
    MapsTo (R k) (L (r/4)) (U r) := by
  rintro z ⟨hz, hi⟩
  change z.im ≤ 0 at hi
  rw [mem_closedBall, dist_zero_right] at hz
  constructor
  · rw [mem_closedBall, dist_zero_right]
    change ‖z - k • (z.im • Complex.I)‖ ≤ r
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_smul, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos
      (show 0 < k by linarith)]
    nlinarith [Complex.abs_im_le_norm z, abs_nonneg z.im]
  · change 0 ≤ (z - k • (z.im • Complex.I)).im
    simp only [Complex.sub_im, Complex.smul_im, Complex.I_im, smul_eq_mul, mul_one]
    nlinarith

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ} {α : ℝ≥0}

def joinHalf (f g : ℂ → E) (z : ℂ) := if 0 ≤ z.im then f z else g z

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma lowerEq {f g : ℂ → E} (h : ∀ z : ℂ, z.im = 0 → f z = g z)
    {z : ℂ} (hz : z.im ≤ 0) : joinHalf f g z = g z := by
  unfold joinHalf
  split
  · exact h z (by linarith)
  · rfl

lemma joinDeriv {f g : ℂ → E} {F G : ℂ → ℂ →L[ℝ] E}
    (h : ∀ z : ℂ, z.im = 0 → f z = g z) (H : ∀ z : ℂ, z.im = 0 → F z = G z)
    (hf : ∀ z ∈ U r, HasFDerivWithinAt f (F z) (U r) z)
    (hg : ∀ z ∈ L r, HasFDerivWithinAt g (G z) (L r) z)
    (z : ℂ) (hz : z ∈ ball 0 r) :
    HasFDerivAt (joinHalf f g) (joinHalf F G z) z := by
  have hb := isOpen_ball.mem_nhds hz
  have hc := ball_subset_closedBall hz
  have up (a : 0 ≤ z.im) : HasFDerivWithinAt (joinHalf f g) (joinHalf F G z) (U r) z := by
    rw [show joinHalf F G z = F z from ite_eq_left a]
    exact (hf z ⟨hc,a⟩).congr (fun _ hy => ite_eq_left hy.2) (ite_eq_left a)
  have lo (a : z.im ≤ 0) : HasFDerivWithinAt (joinHalf f g) (joinHalf F G z) (L r) z := by
    rw [lowerEq H a]
    exact (hg z ⟨hc,a⟩).congr (fun _ hy => lowerEq h hy.2) (lowerEq h a)
  rcases lt_trichotomy z.im 0 with a|a|a
  · exact (lo a.le).hasFDerivAt (inter_mem (mem_of_superset hb ball_subset_closedBall)
      (mem_of_superset ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds a) (fun x b => le_of_lt (show x.im < 0 from b))))
  · apply ((up a.ge).union (lo a.le)).hasFDerivAt
    exact mem_of_superset hb fun x hx => (le_total 0 x.im).imp
      (fun b => ⟨ball_subset_closedBall hx,b⟩) (fun b => ⟨ball_subset_closedBall hx,b⟩)
  · exact (up a.le).hasFDerivAt (inter_mem (mem_of_superset hb ball_subset_closedBall)
      (mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds a) (fun x b => le_of_lt (show 0 < x.im from b))))
private lemma to_holder {E : Type} [NormedAddCommGroup E] {f : ℂ → E} {S : Set ℂ}
    {M : ℝ} (h : ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ M * dist x y ^ (α : ℝ)) :
    ∃ K' : ℝ≥0, HolderOnWith K' α f S := by
  refine ⟨M.toNNReal,?_⟩
  intro x hx y hy
  have h' := (h x hx y hy).trans (mul_le_mul_of_nonneg_right
    (Real.le_coe_toNNReal M) (Real.rpow_nonneg dist_nonneg _))
  rw [edist_dist,edist_dist,dist_eq_norm (f x)]
  simpa only [ENNReal.ofReal_mul M.toNNReal.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg (dist_nonneg : 0 ≤ dist x y) α.coe_nonneg]
    using ENNReal.ofReal_le_ofReal h'

omit [NormedSpace ℝ E] in
lemma joinHolder {f g : ℂ → E} {A B : ℝ≥0}
    (h : ∀ z : ℂ, z.im = 0 → f z = g z)
    (hf : HolderOnWith A α f (U r)) (hg : HolderOnWith B α g (L r)) :
    ∃ K, HolderOnWith K α (joinHalf f g) (ball 0 r) := by
  have cross (x y : ℂ) (hx : x ∈ U r) (hy : y ∈ L r) :
      dist (f x) (g y) ≤ ((A : ℝ) + B) * dist x y ^ (α : ℝ) := by
    let p : ℂ := x.re
    have hp : p ∈ closedBall (0 : ℂ) r := by
      simpa [mem_closedBall,p] using (Complex.abs_re_le_norm x).trans
        (show ‖x‖ ≤ r by simpa using mem_closedBall.mp hx.1)
    have a : 0 ≤ x.im := hx.2
    have b : y.im ≤ 0 := hy.2
    have d : dist x p ≤ dist x y ∧ dist p y ≤ dist x y := by
      simp only [dist_eq_norm, Complex.norm_def, Complex.normSq_apply, p,
        Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
      constructor <;> apply Real.sqrt_le_sqrt <;> nlinarith [sq_nonneg (x.re-y.re)]
    rw [add_mul]
    refine (dist_triangle _ (f p) _).trans (add_le_add
      (hf.dist_le_of_le hx ⟨hp,by simp [p]⟩ d.1) ?_)
    rw [h p rfl]
    exact hg.dist_le_of_le ⟨hp,by simp [p]⟩ hy d.2
  apply to_holder (M := (A : ℝ) + B)
  intro x hx y hy
  rw [← dist_eq_norm]
  have a := ball_subset_closedBall hx
  have b := ball_subset_closedBall hy
  unfold joinHalf
  split <;> split
  · exact (hf.dist_le ⟨a,by assumption⟩ ⟨b,by assumption⟩).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right B.coe_nonneg) (by positivity))
  · exact cross x y ⟨a,by assumption⟩ ⟨b,le_of_not_ge (by assumption)⟩
  · rw [dist_comm, dist_comm x y]
    exact cross y x ⟨b,by assumption⟩ ⟨a,le_of_not_ge (by assumption)⟩
  · exact (hg.dist_le (x := x) (y := y) ⟨a,by simp only [mem_ofPred_eq]; linarith⟩ ⟨b,by simp only [mem_ofPred_eq]; linarith⟩).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left A.coe_nonneg) (by positivity))

def mix (f : ℝ → ℂ → E) := (3 : ℝ) • f 1 - (3 : ℝ) • f 2 + f 3

lemma mixHolder {f : ℝ → ℂ → E} {s : Set ℂ}
    (hf : ∀ k : ℝ, 1 ≤ k → k ≤ 3 → ∃ M, HolderOnWith M α (f k) s) :
    ∃ M, HolderOnWith M α (mix f) s := by
  obtain ⟨A,a⟩ := hf 1 le_rfl (by norm_num)
  obtain ⟨B,b⟩ := hf 2 (by norm_num) (by norm_num)
  obtain ⟨C,c⟩ := hf 3 (by norm_num) le_rfl
  apply to_holder (M := 3 * (A : ℝ) + 3 * B + C)
  intro x hx y hy
  have e : mix f x - mix f y = (3 : ℝ) • (f 1 x - f 1 y) -
      (3 : ℝ) • (f 2 x - f 2 y) + (f 3 x - f 3 y) := by
    simp only [mix, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_sub]
    abel
  rw [e,add_mul,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
  · rw [norm_smul,norm_smul,← dist_eq_norm,← dist_eq_norm, mul_assoc,mul_assoc]
    norm_num
    exact add_le_add (by gcongr; exact a.dist_le hx hy) (by gcongr; exact b.dist_le hx hy)
  · rw [← dist_eq_norm]
    exact c.dist_le hx hy

abbrev V := ℂ →L[ℝ] ℝ
abbrev W := ℂ →L[ℝ] V
def B (k : ℝ) : V →L[ℝ] V :=
  (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ).flip (R k)
def J (k : ℝ) : W →L[ℝ] W :=
  LinearMap.toContinuousLinearMap {
    toFun := fun T : W => (B k).comp (T.comp (R k))
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }

lemma axisR {z : ℂ} (h : z.im = 0) (k : ℝ) : R k z = z := by
  change z - k • (z.im • Complex.I) = z
  simp [h]

lemma axisJ (Q : ℂ → W) (z : ℂ) (h : z.im = 0) :
    Q z = mix (fun k => J k ∘ Q ∘ R k) z := by
  ext x y
  simp only [mix, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Function.comp_apply, axisR h]
  change Q z x y = 3 * Q z (R 1 x) (R 1 y) - 3 * Q z (R 2 x) (R 2 y) +
    Q z (R 3 x) (R 3 y)
  simp only [R, sub_apply, ContinuousLinearMap.id_apply,
    smul_apply,map_sub,map_smul,smul_eq_mul]
  ring

lemma axisB (P : ℂ → V) (z : ℂ) (h : z.im = 0) :
    P z = mix (fun k => B k ∘ P ∘ R k) z := by
  ext x
  simp only [mix, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Function.comp_apply, axisR h]
  change P z x = 3 * P z (R 1 x) - 3 * P z (R 2 x) + P z (R 3 x)
  simp only [R, sub_apply, ContinuousLinearMap.id_apply,
    smul_apply,map_sub,map_smul,smul_eq_mul]
  ring

lemma mixDeriv {f : ℝ → ℂ → E} {F : ℝ → ℂ → ℂ →L[ℝ] E} {s : Set ℂ} {z : ℂ}
    (hf : ∀ k : ℝ, 1 ≤ k → k ≤ 3 → HasFDerivWithinAt (f k) (F k z) s z) :
    HasFDerivWithinAt (mix f) (mix F z) s z :=
  (((hf 1 le_rfl (by norm_num)).const_smul (3 : ℝ)).sub
    ((hf 2 (by norm_num) (by norm_num)).const_smul (3 : ℝ))).add (hf 3 (by norm_num) le_rfl)

lemma pullHolder {f : ℂ → E} {M : ℝ≥0} {s t : Set ℂ} (T : E →L[ℝ] E)
    (A : ℂ →L[ℝ] ℂ) (m : MapsTo A s t) (h : HolderOnWith M α f t) :
    ∃ K, HolderOnWith K α (T ∘ f ∘ A) s := by
  have v := h.comp A.lipschitzWith.lipschitzOnWith.holderOnWith m
  rw [mul_one] at v
  have u := T.lipschitzWith.holderWith.comp_holderOnWith v
  rw [one_mul] at u
  exact ⟨_,u⟩

lemma pullMix {f : ℂ → E} {M : ℝ≥0} (T : ℝ → E →L[ℝ] E)
    (h : HolderOnWith M α f (U r)) :
    ∃ K, HolderOnWith K α (mix fun k => T k ∘ f ∘ R k) (L (r/4)) := by
  apply mixHolder
  intro k a b
  exact pullHolder (T k) (R k) (mapsR a b) h

/-- Extend the one-sided second jet across the diameter by a linear combination
of three pullbacks with matching moments through order two. -/
theorem costaArticle_upperHalfDisk_extension (hr : 0 < r) (ha : 0 < α)
    {v : ℂ → ℝ} {P : ℂ → ℂ →L[ℝ] ℝ} {Q : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {M : ℝ≥0}
    (hv : ∀ z ∈ costaArticle_upperHalfDisk r,
      HasFDerivWithinAt v (P z) (costaArticle_upperHalfDisk r) z)
    (hp : ∀ z ∈ costaArticle_upperHalfDisk r,
      HasFDerivWithinAt P (Q z) (costaArticle_upperHalfDisk r) z)
    (hq : HolderOnWith M α Q (costaArticle_upperHalfDisk r)) :
    ∃ w : ℂ → ℝ, EqOn w v {z | 0 ≤ z.im} ∧ ContDiffOn ℝ 2 w (ball 0 (r/4)) ∧
      ∃ K, HolderOnWith K α (fderiv ℝ (fderiv ℝ w)) (ball 0 (r/4)) := by
  let w := joinHalf v (mix fun k => v ∘ R k)
  let p := joinHalf P (mix fun k => B k ∘ P ∘ R k)
  let q := joinHalf Q (mix fun k => J k ∘ Q ∘ R k)
  have sub : U (r/4) ⊆ U r :=
    inter_subset_inter_left _ (closedBall_subset_closedBall (by linarith : r/4 ≤ r))
  have dw : ∀ z ∈ ball 0 (r/4), HasFDerivAt w (p z) z := by
    apply joinDeriv _ (axisB P) (fun z hz => (hv z (sub hz)).mono sub)
    · intro z hz
      apply mixDeriv
      intro k a b
      have m := mapsR (r := r) a b
      exact (hv _ (m hz)).comp z (R k).hasFDerivAt.hasFDerivWithinAt m
    · intro z hz
      simp only [mix,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Function.comp_apply,
        axisR hz,smul_eq_mul]
      ring
  have dp : ∀ z ∈ ball 0 (r/4), HasFDerivAt p (q z) z := by
    apply joinDeriv (axisB P) (axisJ Q) (fun z hz => (hp z (sub hz)).mono sub)
    intro z hz
    apply mixDeriv
    intro k a b
    have m := mapsR (r := r) a b
    exact (B k).hasFDerivAt.comp_hasFDerivWithinAt z
      ((hp _ (m hz)).comp z (R k).hasFDerivAt.hasFDerivWithinAt m)
  have low : ∃ K, HolderOnWith K α (mix fun k => J k ∘ Q ∘ R k) (L (r/4)) := by
    have result := pullMix (E := W) (r := r) (α := α) (M := M) (f := Q) J hq
    exact result
  obtain ⟨_,hl⟩ := low
  obtain ⟨K,hK⟩ := joinHolder (axisJ Q) (hq.mono sub) hl
  have e : EqOn (fderiv ℝ w) p (ball 0 (r/4)) := fun z hz => (dw z hz).fderiv
  have e' : EqOn (fderiv ℝ (fderiv ℝ w)) q (ball 0 (r/4)) := by
    intro z hz
    exact (EventuallyEq.fderiv_eq (e.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz))).trans
      (dp z hz).fderiv
  refine ⟨w, fun _ h => ite_eq_left h, ?_, K, ?_⟩
  · apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) isOpen_ball).mpr
    refine ⟨fun z hz => (dw z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine ContDiffOn.congr ?_ e
    apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) isOpen_ball).mpr
    exact ⟨fun z hz => (dp z hz).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.mpr ((hK.continuousOn ha).congr fun z hz => (dp z hz).fderiv)⟩
  · intro x hx y hy
    rw [e' hx,e' hy]
    exact hK x hx y hy

end SteklovLean.Costa
