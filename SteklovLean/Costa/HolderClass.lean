module

public import SteklovLean.Costa.ActualGTBoundaryPullback

@[expose] public section

/-!
# Bounded Hölder functions, without named constants

`HolderClass α f S` says that `f` is bounded and `α`-Hölder on `S` with some
constant. It is used to check that the classical solutions to which the oblique
Schauder estimate is applied have second derivatives in `C^α` up to the
boundary, as in the statement of the estimate. No constant is tracked.
-/

noncomputable section
namespace SteklovLean.Costa
open Set Metric Filter
open scoped NNReal ENNReal ContDiff Topology
set_option linter.unusedSectionVars false

/-- Bounded and Hölder on `S` with some constant. -/
def HolderClass {X V : Type*} [PseudoMetricSpace X] [NormedAddCommGroup V]
    (α : ℝ≥0) (f : X → V) (S : Set X) : Prop :=
  ∃ M : ℝ≥0, (∀ z ∈ S, ‖f z‖ ≤ M) ∧ HolderOnWith M α f S

namespace HolderClass
variable {X Y E F G : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {α : ℝ≥0} {S T : Set X}

theorem of_dist {f : X → E} {A B : ℝ} (hA : ∀ z ∈ S, ‖f z‖ ≤ A)
    (hB : ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ B * dist x y ^ (α:ℝ)) : HolderClass α f S := by
  refine ⟨(max A B).toNNReal,fun z hz =>
    (hA z hz).trans ((le_max_left _ _).trans (Real.le_coe_toNNReal _)),?_⟩
  refine HolderOnWith.mono_const (C₁ := B.toNNReal) (fun x hx y hy => ?_)
    (Real.toNNReal_le_toNNReal (le_max_right _ _))
  have h := (hB x hx y hy).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal B)
    (Real.rpow_nonneg dist_nonneg _))
  rw [edist_dist,edist_dist,ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal (p := B.toNNReal),
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h

theorem dist_le {f : X → E} (h : HolderClass α f S) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ z ∈ S, ‖f z‖ ≤ M) ∧
      ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ M * dist x y ^ (α:ℝ) := by
  obtain ⟨M,hM,hH⟩ := h
  exact ⟨M,M.coe_nonneg,hM,fun x hx y hy => hH.dist_le hx hy⟩

theorem mono {f : X → E} (h : HolderClass α f S) (hT : T ⊆ S) : HolderClass α f T := by
  obtain ⟨M,hM,hH⟩ := h
  exact ⟨M,fun z hz => hM z (hT hz),hH.mono hT⟩

theorem congr {f g : X → E} (h : HolderClass α f S) (hfg : ∀ x ∈ S, f x = g x) :
    HolderClass α g S := by
  obtain ⟨M,_,hM,hH⟩ := h.dist_le
  exact of_dist (fun z hz => by rw [← hfg z hz]; exact hM z hz)
    (fun x hx y hy => by rw [← hfg x hx,← hfg y hy]; exact hH x hx y hy)


theorem add {f g : X → E} (hf : HolderClass α f S) (hg : HolderClass α g S) :
    HolderClass α (fun x => f x + g x) S := by
  obtain ⟨M,_,hM,hH⟩ := hf.dist_le
  obtain ⟨N,_,hN,hK⟩ := hg.dist_le
  refine of_dist (A := M+N) (B := M+N)
    (fun z hz => (norm_add_le _ _).trans (add_le_add (hM z hz) (hN z hz))) (fun x hx y hy => ?_)
  rw [add_mul]
  exact (dist_add_add_le _ _ _ _).trans (add_le_add (hH x hx y hy) (hK x hx y hy))

/-- A bounded bilinear map preserves the class. -/
theorem bilin (B : E →L[ℝ] F →L[ℝ] G) {f : X → E} {g : X → F}
    (hf : HolderClass α f S) (hg : HolderClass α g S) :
    HolderClass α (fun x => B (f x) (g x)) S := by
  obtain ⟨M,hM0,hM,hH⟩ := hf.dist_le
  obtain ⟨N,hN0,hN,hK⟩ := hg.dist_le
  refine of_dist (A := ‖B‖*M*N) (B := 2*(‖B‖*M*N)) (fun z hz => ?_) (fun x hx y hy => ?_)
  · refine (B.le_opNorm₂ _ _).trans ?_
    gcongr
    · exact hM z hz
    · exact hN z hz
  · have he : B (f x) (g x) - B (f y) (g y) = B (f x) (g x - g y) + B (f x - f y) (g y) := by
      simp [sub_eq_add_neg]
    rw [dist_eq_norm,he]
    have h1 := (B.le_opNorm₂ (f x) (g x - g y))
    have h2 := (B.le_opNorm₂ (f x - f y) (g y))
    have h3 := hK x hx y hy
    have h4 := hH x hx y hy
    rw [dist_eq_norm] at h3 h4
    set r := dist x y ^ (α:ℝ)
    calc _ ≤ ‖B‖*‖f x‖*‖g x - g y‖ + ‖B‖*‖f x - f y‖*‖g y‖ :=
          (norm_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ ‖B‖*M*(N*r) + ‖B‖*(M*r)*N := by
          gcongr
          · exact hM x hx
          · exact hN y hy
      _ = _ := by ring

theorem clm (L : E →L[ℝ] F) {f : X → E} (hf : HolderClass α f S) :
    HolderClass α (fun x => L (f x)) S := by
  obtain ⟨M,hM0,hM,hH⟩ := hf.dist_le
  refine of_dist (A := ‖L‖*M) (B := ‖L‖*M) (fun z hz => ?_) (fun x hx y hy => ?_)
  · exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM z hz) (norm_nonneg _))
  · rw [dist_eq_norm,← map_sub,mul_assoc]
    refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [← dist_eq_norm]
    exact hH x hx y hy

theorem const_smul (c : ℝ) {f : X → E} (hf : HolderClass α f S) :
    HolderClass α (fun x => c • f x) S := by
  simpa using hf.clm (c • ContinuousLinearMap.id ℝ E)

theorem clm_comp {f : X → F →L[ℝ] G} {g : X → E →L[ℝ] F}
    (hf : HolderClass α f S) (hg : HolderClass α g S) :
    HolderClass α (fun x => (f x).comp (g x)) S :=
  hf.bilin (ContinuousLinearMap.compL ℝ E F G) hg

theorem smul {f : X → ℝ} {g : X → E} (hf : HolderClass α f S) (hg : HolderClass α g S) :
    HolderClass α (fun x => f x • g x) S :=
  hf.bilin (ContinuousLinearMap.lsmul ℝ ℝ (E := E)) hg

theorem smulRight {f : X → E →L[ℝ] ℝ} {g : X → F} (hf : HolderClass α f S)
    (hg : HolderClass α g S) : HolderClass α (fun x => (f x).smulRight (g x)) S :=
  hf.bilin (ContinuousLinearMap.smulRightL ℝ E F) hg

/-- The bare Hölder condition with some constant. -/
theorem holder {f : X → E} (hf : HolderClass α f S) : ∃ A : ℝ≥0, HolderOnWith A α f S :=
  ⟨hf.choose,hf.choose_spec.2⟩

/-- On a compact set the bound follows from the Hölder condition. -/
theorem of_holder {f : X → E} (hc : IsCompact S) (ha : 0 < α)
    (h : ∃ A : ℝ≥0, HolderOnWith A α f S) : HolderClass α f S := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (hA.continuousOn ha)
  exact ⟨max B.toNNReal A,fun z hz => (hB z hz).trans ((Real.le_coe_toNNReal B).trans
    (by exact_mod_cast le_max_left _ _)),hA.mono_const (le_max_right _ _)⟩


/-- Composition with a Lipschitz map. -/
theorem comp {f : X → E} (hf : HolderClass α f S) {φ : Y → X} {U : Set Y} {L : ℝ≥0}
    (hφ : LipschitzOnWith L φ U) (hm : MapsTo φ U S) : HolderClass α (f ∘ φ) U := by
  obtain ⟨M,hM0,hM,hH⟩ := hf.dist_le
  refine of_dist (A := M) (B := M*(L:ℝ)^(α:ℝ)) (fun z hz => hM _ (hm hz)) (fun x hx y hy => ?_)
  refine (hH _ (hm hx) _ (hm hy)).trans ?_
  rw [mul_assoc,← Real.mul_rpow L.coe_nonneg dist_nonneg]
  gcongr
  exact hφ.dist_le_mul x hx y hy

end HolderClass

section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {α : ℝ≥0}

theorem lipschitz_holderClass {S : Set X} (hd : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1)
    (ha : (α:ℝ) ≤ 1) {f : X → Y} {A : ℝ} {L : ℝ≥0} (hA : ∀ x ∈ S, ‖f x‖ ≤ A)
    (hf : LipschitzOnWith L f S) : HolderClass α f S := by
  refine HolderClass.of_dist hA (B := L) (fun x hx y hy => ?_)
  refine (hf.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
  exact Real.self_le_rpow_of_le_one dist_nonneg (hd x hx y hy) ha

/-- A `C¹` function on a compact convex set of diameter at most one. -/
theorem holderClass_of_hasFDerivWithinAt {S : Set X} (hc : IsCompact S) (hv : Convex ℝ S)
    (hd : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1) (ha : (α:ℝ) ≤ 1) {f : X → Y} {f' : X → X →L[ℝ] Y}
    (hf : ∀ x ∈ S, HasFDerivWithinAt f (f' x) S x) (hf' : ContinuousOn f' S) :
    HolderClass α f S := by
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn
    (f := f) (fun x hx => (hf x hx).continuousWithinAt)
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hf'
  refine lipschitz_holderClass hd ha hA (L := B.toNNReal) ?_
  exact hv.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le hf (fun x hx => by
    rw [← NNReal.coe_le_coe,coe_nnnorm]
    exact (hB x hx).trans (Real.le_coe_toNNReal B))

theorem contDiffAt_holderClass {S : Set X} (hc : IsCompact S) (hv : Convex ℝ S)
    (hd : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1) (ha : (α:ℝ) ≤ 1) {f : X → Y}
    (hf : ∀ x ∈ S, ContDiffAt ℝ 1 f x) : HolderClass α f S :=
  holderClass_of_hasFDerivWithinAt hc hv hd ha
    (fun x hx => ((hf x hx).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
    (fun x hx => ((hf x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt)

end

/-- Second derivatives as bilinear maps. -/
def hessCurry : (ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ) ≃ₗᵢ[ℝ]
    (CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℝ) :=
  (continuousMultilinearCurryRightEquiv' ℝ 1 CostaGTPlane ℝ).trans
    (continuousMultilinearCurryFin1 ℝ CostaGTPlane (CostaGTPlane →L[ℝ] ℝ))

theorem hessCurry_apply (M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ)
    (v w : CostaGTPlane) : hessCurry M v w = M ![v,w] := by
  have h : (Fin.snoc (fun _ : Fin 1 => v) w : Fin 2 → CostaGTPlane) = ![v,w] := by
    funext i
    fin_cases i <;> rfl
  rw [← h]
  rfl

/-- A field of multilinear forms is Hölder when its bilinear form is. -/
theorem HolderClass.of_curry {X : Type*} [PseudoMetricSpace X] {α : ℝ≥0} {S : Set X}
    {J : X → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ}
    {B : X → CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℝ} (hB : HolderClass α B S)
    (h : ∀ z ∈ S, ∀ v w, J z ![v,w] = B z v w) : HolderClass α J S := by
  have h1 := HolderClass.clm (E := CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℝ)
    (F := ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ)
    hessCurry.symm.toContinuousLinearEquiv.toContinuousLinearMap hB
  refine h1.congr (fun z hz => ?_)
  change hessCurry.symm (B z) = J z
  rw [LinearIsometryEquiv.symm_apply_eq]
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  rw [hessCurry_apply,h z hz]

theorem outerSquare_compact : IsCompact costaGTOuterHalfSquare := isCompact_Icc.prod isCompact_Icc

theorem outerSquare_diam : ∀ x ∈ costaGTOuterHalfSquare, ∀ y ∈ costaGTOuterHalfSquare,
    dist x y ≤ 1 := by
  rintro ⟨a,b⟩ ⟨⟨h1,h2⟩,h3,h4⟩ ⟨c,d⟩ ⟨⟨h5,h6⟩,h7,h8⟩
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  simp only at *
  refine max_le (abs_le.mpr ⟨?_,?_⟩) (abs_le.mpr ⟨?_,?_⟩) <;> linarith

/-- The algebraic expression for the second derivative of a pullback:
gradient `D`, Hessian `H`, chart derivatives `A` and `Q`. -/
def pullForm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (D : F →L[ℝ] ℝ) (H : F →L[ℝ] F →L[ℝ] ℝ)
    (A : E →L[ℝ] F) (Q : E →L[ℝ] E →L[ℝ] F) : E →L[ℝ] E →L[ℝ] ℝ :=
  let B := ContinuousLinearMap.compL ℝ E F ℝ
  (B D).comp Q + (B.flip A).comp (H.comp A)

theorem pullForm_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (D : F →L[ℝ] ℝ) (H : F →L[ℝ] F →L[ℝ] ℝ)
    (A : E →L[ℝ] F) (Q : E →L[ℝ] E →L[ℝ] F) (v w : E) :
    pullForm D H A Q v w = D (Q v w) + H (A v) (A w) := by
  simp [pullForm]

theorem pullForm_holderClass {X E F : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} {S : Set X} {D : X → F →L[ℝ] ℝ} {H : X → F →L[ℝ] F →L[ℝ] ℝ}
    {A : X → E →L[ℝ] F} {Q : X → E →L[ℝ] E →L[ℝ] F}
    (hD : HolderClass α D S) (hH : HolderClass α H S) (hA : HolderClass α A S)
    (hQ : HolderClass α Q S) : HolderClass α (fun z => pullForm (D z) (H z) (A z) (Q z)) S := by
  let L : (F →L[ℝ] ℝ) →L[ℝ] ((E →L[ℝ] F) →L[ℝ] (E →L[ℝ] ℝ)) := ContinuousLinearMap.compL ℝ E F ℝ
  let M : (E →L[ℝ] F) →L[ℝ] ((F →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)) := L.flip
  have k1 := HolderClass.clm (E := F →L[ℝ] ℝ) (F := (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] ℝ)) L hD
  have k2 := HolderClass.clm (E := E →L[ℝ] F) (F := (F →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)) M hA
  have k3 : HolderClass α (fun z => (H z).comp (A z)) S :=
    HolderClass.clm_comp (E := E) (F := F) (G := F →L[ℝ] ℝ) hH hA
  have k4 := HolderClass.clm_comp (E := E) (F := E →L[ℝ] F) (G := E →L[ℝ] ℝ) k1 hQ
  have k5 := HolderClass.clm_comp (E := E) (F := F →L[ℝ] ℝ) (G := E →L[ℝ] ℝ) k2 k3
  exact HolderClass.add (E := E →L[ℝ] E →L[ℝ] ℝ) k4 k5

theorem chart_holderClass {α : ℝ≥0} (ha : (α:ℝ) ≤ 1) {p : CostaGTPlane → ℂ}
    (hp : ∀ z ∈ costaGTOuterHalfSquare, ContDiffAt ℝ 3 p z) :
    HolderClass α (fderiv ℝ p) costaGTOuterHalfSquare ∧
      HolderClass α (fderiv ℝ (fderiv ℝ p)) costaGTOuterHalfSquare := by
  have h1 (z) (hz : z ∈ costaGTOuterHalfSquare) : ContDiffAt ℝ 2 (fderiv ℝ p) z :=
    (hp z hz).fderiv_right (by norm_num)
  have h2 (z) (hz : z ∈ costaGTOuterHalfSquare) : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ p)) z :=
    (h1 z hz).fderiv_right (by norm_num)
  exact ⟨contDiffAt_holderClass outerSquare_compact costaGTOuterHalfSquare_convex
    outerSquare_diam ha (fun z hz => (h1 z hz).of_le (by norm_num)),
    contDiffAt_holderClass outerSquare_compact costaGTOuterHalfSquare_convex
    outerSquare_diam ha h2⟩

/-- The pulled back Hessian is Hölder on the closed square when the chart is
`C³` there and both fields are Hölder along the chart. -/
theorem pullHess_holderClass {α : ℝ≥0} (ha : (α:ℝ) ≤ 1) {p : CostaGTPlane → ℂ}
    (hp : ∀ z ∈ costaGTOuterHalfSquare, ContDiffAt ℝ 3 p z)
    {D : CostaGTPlane → ℂ →L[ℝ] ℝ} {H : CostaGTPlane → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (hD : HolderClass α D costaGTOuterHalfSquare) (hH : HolderClass α H costaGTOuterHalfSquare) :
    HolderClass α (fun z => pullForm (D z) (H z) (fderiv ℝ p z) (fderiv ℝ (fderiv ℝ p) z))
      costaGTOuterHalfSquare :=
  pullForm_holderClass hD hH (chart_holderClass ha hp).1 (chart_holderClass ha hp).2

end SteklovLean.Costa
