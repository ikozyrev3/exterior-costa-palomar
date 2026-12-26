module

public import SteklovLean.Costa.FlowHeightUniformLimit

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric Set
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1500000

theorem costaUniformNormLimit_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (v : E) (S : Set E) (_hS : IsOpen S)
    (t : ℕ → ℝ)
    (hu : ∀ n x, x ∈ S → ContDiffAt ℝ 2 u x ∧ ContDiffAt ℝ 2 u (x+t n • v))
    (G : E → (E →L[ℝ] E →L[ℝ] ℝ))
    (hG : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S,
      ‖fderiv ℝ (fderiv ℝ ((t n)⁻¹ • ((fun y => u (y+t n • v)) - u))) x - G x‖ < ε) :
    ContinuousOn G S := by
  let : SeminormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toSeminormedAddCommGroup
  let : PseudoMetricSpace (E →L[ℝ] E →L[ℝ] ℝ) := SeminormedAddCommGroup.toPseudoMetricSpace
  have huni : TendstoUniformlyOn
      (fun n x => fderiv ℝ (fderiv ℝ ((t n)⁻¹ • ((fun y => u (y+t n • v)) - u))) x)
      G atTop S := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hG ε hε] with n hn x hx
    have hd (a b : E →L[ℝ] E →L[ℝ] ℝ) : dist a b = ‖a-b‖ := by exact dist_eq_norm a b
    rw [hd,norm_sub_rev]
    exact hn x hx
  apply huni.continuousOn
  apply (Eventually.of_forall (fun n => ?_)).frequently
  intro x hx
  have h1 := (hu n x hx).1
  have h2 := (hu n x hx).2
  have ht : ContDiffAt ℝ 2 (fun y => u (y+t n • v)) x :=
    h2.comp (f := fun y => y+t n • v) x (contDiffAt_id.add contDiffAt_const)
  have hw : ContDiffAt ℝ 2 ((t n)⁻¹ • ((fun y => u (y+t n • v)) - u)) x :=
    contDiffAt_const.smul (ht.sub h1)
  exact ((hw.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
      (by norm_num)).continuousAt.continuousWithinAt

theorem costaUniformNormLimit_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (v : E) (S : Set E) (hS : IsOpen S)
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝[≠] (0:ℝ)))
    (hu : ∀ n x, x ∈ S → ContDiffAt ℝ 2 u x ∧ ContDiffAt ℝ 2 u (x+t n • v))
    (G : E → (E →L[ℝ] E →L[ℝ] ℝ))
    (hG : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S,
      ‖fderiv ℝ (fderiv ℝ ((t n)⁻¹ • ((fun y => u (y+t n • v)) - u))) x - G x‖ < ε) :
    ∀ x ∈ S, ContDiffAt ℝ 1 (fun y => fderiv ℝ (fderiv ℝ u) y v) x := by
  have hc := costaUniformNormLimit_continuous u v S hS t hu G hG
  have hd := costaUniformNormLimit_derivative u v S hS t ht hu G hG
  intro x hx
  rw [contDiffAt_one_iff]
  exact ⟨G,S,hS.mem_nhds hx,hc,hd⟩

theorem costaUniformNormLimit_contDiffAtOnBall
    (u : CostaGTPlane → ℝ) (v z₀ : CostaGTPlane) (δ : ℝ)
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝[≠] (0:ℝ)))
    (hu : ∀ n z, z ∈ ball z₀ δ → ContDiffAt ℝ 2 u z ∧ ContDiffAt ℝ 2 u (z+t n • v))
    (G : closedBall z₀ δ → (CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℝ))
    (hG : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z : closedBall z₀ δ,
      ‖fderiv ℝ (fderiv ℝ ((t n)⁻¹ • ((fun y => u (y+t n • v)) - u))) z.val - G z‖ < ε) :
    ∀ z ∈ ball z₀ δ, ContDiffAt ℝ 1 (fun y => fderiv ℝ (fderiv ℝ u) y v) z := by
  classical
  let S := ball z₀ δ
  let G' : CostaGTPlane → CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℝ :=
    fun z => if hz : z ∈ closedBall z₀ δ then G ⟨z,hz⟩ else 0
  have hg : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ S,
      ‖fderiv ℝ (fderiv ℝ ((t n)⁻¹ • ((fun y => u (y+t n • v)) - u))) z - G' z‖ < ε := by
    intro ε hε
    filter_upwards [hG ε hε] with n hn z hz
    have hz' : z ∈ closedBall z₀ δ := ball_subset_closedBall hz
    change ‖fderiv ℝ (fderiv ℝ ((t n)⁻¹ • ((fun y => u (y+t n • v)) - u))) z - G' z‖ < ε
    rw [show G' z = G ⟨z,hz'⟩ from dite_eq_left hz']
    exact hn ⟨z,hz'⟩
  exact costaUniformNormLimit_contDiffAt u v S isOpen_ball t ht hu G' hg


theorem costaPlaneLinearField_contDiffAt (H : CostaGTPlane → CostaGTPlane →L[ℝ] (CostaGTPlane →L[ℝ] ℝ))
    (z : CostaGTPlane) (r : ℝ) (hr : r ≠ 0)
    (h1 : ContDiffAt ℝ 1 (fun y => H y (r⁻¹ • (1,0))) z)
    (h2 : ContDiffAt ℝ 1 (fun y => H y (r⁻¹ • (0,1))) z) :
    ContDiffAt ℝ 1 H z := by
  let e1 : CostaGTPlane →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let e2 : CostaGTPlane →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let H1 := fun y => r • H y (r⁻¹ • (1,0))
  let H2 := fun y => r • H y (r⁻¹ • (0,1))
  have hH1 : ContDiffAt ℝ 1 H1 z := by simpa [H1] using h1.const_smul r
  have hH2 : ContDiffAt ℝ 1 H2 z := by simpa [H2] using h2.const_smul r
  have he : H = fun y => e1.smulRight (H1 y) + e2.smulRight (H2 y) := by
    funext y
    apply ContinuousLinearMap.ext
    intro v
    have hv : v = v.1 • ((1,0):CostaGTPlane) + v.2 • ((0,1):CostaGTPlane) := by
      ext <;> simp
    conv_lhs => rw [hv]
    simp only [map_add,map_smul,add_apply,ContinuousLinearMap.smulRight_apply,H1,H2]
    change v.1 • H y (1,0) + v.2 • H y (0,1) =
      v.1 • (r • (r⁻¹ • H y (1,0))) + v.2 • (r • (r⁻¹ • H y (0,1)))
    simp only [smul_smul, mul_inv_cancel₀ hr, one_smul]

  rw [he]
  exact (((ContinuousLinearMap.smulRightL ℝ _ _ e1).contDiff.contDiffAt.comp z hH1).add
    ((ContinuousLinearMap.smulRightL ℝ _ _ e2).contDiff.contDiffAt.comp z hH2))


end SteklovLean.Costa
