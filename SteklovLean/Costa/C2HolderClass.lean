module

public import SteklovLean.Costa.HolderClass

@[expose] public section

/-!
# Functions with Hölder second derivatives on the closed half-square

`C2Holder α f S`: `f` is twice differentiable at the points of `S` and its
second derivative is bounded and `α`-Hölder on `S`. The class is closed under
products, linear combinations and composition with smooth charts. It is used
to check the regularity premise of the oblique Schauder estimate.
-/

noncomputable section
namespace SteklovLean.Costa
open Set Metric Filter
open scoped NNReal ENNReal ContDiff Topology
set_option linter.unusedSectionVars false

/-- Twice differentiable at each point of `S`, with Hölder second derivative. -/
def C2Holder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ≥0) (f : E → ℝ) (S : Set E) : Prop :=
  (∀ z ∈ S, ContDiffAt ℝ 2 f z) ∧ HolderClass α (fderiv ℝ (fderiv ℝ f)) S

namespace C2Holder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} {S T : Set E} {f g : E → ℝ}

theorem mono (h : C2Holder α f S) (hT : T ⊆ S) : C2Holder α f T :=
  ⟨fun z hz => h.1 z (hT hz),h.2.mono hT⟩

theorem deriv_at (h : C2Holder α f S) {z : E} (hz : z ∈ S) :
    HasFDerivAt f (fderiv ℝ f z) z ∧
      HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z :=
  ⟨((h.1 z hz).differentiableAt (by norm_num)).hasFDerivAt,
    (((h.1 z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt⟩

/-- Lower order terms are Hölder on compact convex sets. -/
theorem lower (h : C2Holder α f S) (hc : IsCompact S) (hv : Convex ℝ S)
    (hd : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1) (ha : (α:ℝ) ≤ 1) :
    HolderClass α f S ∧ HolderClass α (fderiv ℝ f) S :=
  ⟨contDiffAt_holderClass hc hv hd ha (fun z hz => (h.1 z hz).of_le (by norm_num)),
    contDiffAt_holderClass hc hv hd ha
      (fun z hz => (h.1 z hz).fderiv_right (m := 1) (by norm_num))⟩

theorem of_contDiffAt (hc : IsCompact S) (hv : Convex ℝ S)
    (hd : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1) (ha : (α:ℝ) ≤ 1)
    (h : ∀ z ∈ S, ContDiffAt ℝ 3 f z) : C2Holder α f S :=
  ⟨fun z hz => (h z hz).of_le (by norm_num),
    contDiffAt_holderClass hc hv hd ha (fun z hz =>
      ((h z hz).fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num))⟩

theorem second_eq {A : E → E →L[ℝ] ℝ} {f : E → ℝ} {z : E} {Q : E →L[ℝ] E →L[ℝ] ℝ}
    (h : ∀ᶠ y in 𝓝 z, HasFDerivAt f (A y) y) (hA : HasFDerivAt A Q z) :
    fderiv ℝ (fderiv ℝ f) z = Q := by
  have he : fderiv ℝ f =ᶠ[𝓝 z] A := h.mono fun y hy => hy.fderiv
  rw [he.fderiv_eq,hA.fderiv]

theorem sub (hf : C2Holder α f S) (hg : C2Holder α g S) :
    C2Holder α (fun z => f z - g z) S := by
  refine ⟨fun z hz => (hf.1 z hz).sub (hg.1 z hz),?_⟩
  refine (hf.2.add (hg.2.const_smul (-1))).congr (fun z hz => ?_)
  have h1 : ∀ᶠ y in 𝓝 z, HasFDerivAt (fun z => f z - g z) (fderiv ℝ f y - fderiv ℝ g y) y := by
    filter_upwards [(hf.1 z hz).eventually (by simp),(hg.1 z hz).eventually (by simp)] with y h1 h2
    exact (h1.differentiableAt (by norm_num)).hasFDerivAt.sub
      (h2.differentiableAt (by norm_num)).hasFDerivAt
  rw [second_eq h1 ((hf.deriv_at hz).2.sub (hg.deriv_at hz).2),neg_one_smul,sub_eq_add_neg]

theorem const_mul (c : ℝ) (hf : C2Holder α f S) : C2Holder α (fun z => c * f z) S := by
  refine ⟨fun z hz => contDiffAt_const.mul (hf.1 z hz),?_⟩
  refine (hf.2.const_smul c).congr (fun z hz => ?_)
  have h1 : ∀ᶠ y in 𝓝 z, HasFDerivAt (fun z => c * f z) (c • fderiv ℝ f y) y := by
    filter_upwards [(hf.1 z hz).eventually (by simp)] with y h1
    exact (h1.differentiableAt (by norm_num)).hasFDerivAt.const_mul c
  rw [second_eq h1 ((hf.deriv_at hz).2.const_smul c)]

theorem mul (hf : C2Holder α f S) (hg : C2Holder α g S) (hc : IsCompact S) (hv : Convex ℝ S)
    (hd : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1) (ha : (α:ℝ) ≤ 1) :
    C2Holder α (fun z => f z * g z) S := by
  refine ⟨fun z hz => (hf.1 z hz).mul (hg.1 z hz),?_⟩
  obtain ⟨f0,f1⟩ := hf.lower hc hv hd ha
  obtain ⟨g0,g1⟩ := hg.lower hc hv hd ha
  have h1 := HolderClass.smul (E := E →L[ℝ] E →L[ℝ] ℝ) f0 hg.2
  have h2 := HolderClass.smulRight (E := E) (F := E →L[ℝ] ℝ) f1 g1
  have h3 := HolderClass.smul (E := E →L[ℝ] E →L[ℝ] ℝ) g0 hf.2
  have h4 := HolderClass.smulRight (E := E) (F := E →L[ℝ] ℝ) g1 f1
  refine ((h1.add h2).add (h3.add h4)).congr (fun z hz => ?_)
  have e1 : ∀ᶠ y in 𝓝 z, HasFDerivAt (fun z => f z * g z)
      (f y • fderiv ℝ g y + g y • fderiv ℝ f y) y := by
    filter_upwards [(hf.1 z hz).eventually (by simp),(hg.1 z hz).eventually (by simp)] with y h1 h2
    exact (h1.differentiableAt (by norm_num)).hasFDerivAt.mul
      (h2.differentiableAt (by norm_num)).hasFDerivAt
  have e2 := ((hf.deriv_at hz).1.smul (hg.deriv_at hz).2).add
    ((hg.deriv_at hz).1.smul (hf.deriv_at hz).2)
  rw [second_eq e1 e2]


/-- Composition with a chart which is `C³` along `T`. -/
theorem comp {T : Set F} {p : F → E} (hf : C2Holder α f S) (hm : MapsTo p T S)
    (hp : ∀ z ∈ T, ContDiffAt ℝ 3 p z) (hc : IsCompact T) (hv : Convex ℝ T)
    (hd : ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ 1) (ha : (α:ℝ) ≤ 1) : C2Holder α (f ∘ p) T := by
  have p1 (z) (hz : z ∈ T) : ContDiffAt ℝ 2 (fderiv ℝ p) z := (hp z hz).fderiv_right (by norm_num)
  have q1 := contDiffAt_holderClass hc hv hd ha (fun z hz => (p1 z hz).of_le (by norm_num))
  have q2 := contDiffAt_holderClass hc hv hd ha
    (fun z hz => (p1 z hz).fderiv_right (m := 1) (by norm_num))
  have hD : HolderClass α (fun z => fderiv ℝ f (p z)) T := by
    refine contDiffAt_holderClass hc hv hd ha (fun z hz => ?_)
    exact ((hf.1 _ (hm hz)).fderiv_right (m := 1) (by norm_num)).comp z
      ((hp z hz).of_le (by norm_num))
  have hH : HolderClass α (fun z => fderiv ℝ (fderiv ℝ f) (p z)) T := by
    obtain ⟨L,hL⟩ : ∃ L : ℝ≥0, LipschitzOnWith L p T := by
      obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (f := fderiv ℝ p)
        (fun z hz => (p1 z hz).continuousAt.continuousWithinAt)
      refine ⟨B.toNNReal,hv.lipschitzOnWith_of_nnnorm_fderiv_le
        (fun z hz => (hp z hz).differentiableAt (by norm_num)) (fun z hz => ?_)⟩
      rw [← NNReal.coe_le_coe,coe_nnnorm]
      exact (hB z hz).trans (Real.le_coe_toNNReal B)
    exact hf.2.comp hL hm
  refine ⟨fun z hz => (hf.1 _ (hm hz)).comp z ((hp z hz).of_le (by norm_num)),?_⟩
  refine (pullForm_holderClass hD hH q1 q2).congr (fun z hz => ?_)
  have e1 : ∀ᶠ y in 𝓝 z, HasFDerivAt (f ∘ p) ((fderiv ℝ f (p y)).comp (fderiv ℝ p y)) y := by
    filter_upwards [(hp z hz).eventually (by simp),
      (hp z hz).continuousAt.eventually ((hf.1 _ (hm hz)).eventually (by simp))] with y h1 h2
    exact (h2.differentiableAt (by norm_num)).hasFDerivAt.comp y
      (h1.differentiableAt (by norm_num)).hasFDerivAt
  have e2 := ((hf.deriv_at (hm hz)).2.comp z
    ((hp z hz).differentiableAt (by norm_num)).hasFDerivAt).clm_comp
    ((p1 z hz).differentiableAt (by norm_num)).hasFDerivAt
  rw [second_eq e1 e2]
  rfl

end C2Holder

/-- The multilinear form of the second derivative on the half-square. -/
theorem C2Holder.iterated {α : ℝ≥0} {f : CostaGTPlane → ℝ} {S : Set CostaGTPlane}
    (h : C2Holder α f S) : HolderClass α (iteratedFDeriv ℝ 2 f) S :=
  HolderClass.of_curry h.2 (fun z _ v w => by rw [iteratedFDeriv_two_apply]; rfl)

/-- Hölder second derivative near a point. -/
def C2Germ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ≥0) (f : E → ℝ) (x : E) : Prop :=
  ∃ r : ℝ, 0 < r ∧ C2Holder α f (closedBall x r)

theorem closedBall_diam_le_one {E : Type*} [NormedAddCommGroup E] {x : E} {r : ℝ}
    (hr : r ≤ 1/2) : ∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r, dist y z ≤ 1 :=
  fun y hy z hz => by
    linarith [dist_triangle_right y z x,mem_closedBall.mp hy,mem_closedBall.mp hz]

theorem C2Germ.of_nhds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} {f : E → ℝ} {x : E} {U : Set E} (hU : U ∈ 𝓝 x) (h : C2Holder α f U) :
    C2Germ α f x := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  exact ⟨r,hr,h.mono hs⟩


/-- Difference quotients of a function in the class. -/
theorem C2Holder.quotient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} {f : E → ℝ} {S T : Set E} (h : C2Holder α f S) (c : ℝ) (a : E) (hT : T ⊆ S)
    (ha : ∀ y ∈ T, y+a ∈ S) (hc : IsCompact T) (hv : Convex ℝ T)
    (hd : ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ 1) (hα : (α:ℝ) ≤ 1) :
    C2Holder α (c • ((fun y => f (y+a)) - f)) T := by
  have h1 : C2Holder α (f ∘ fun y => y+a) T :=
    h.comp ha (fun z _ => contDiffAt_id.add contDiffAt_const) hc hv hd hα
  exact (h1.sub (h.mono hT)).const_mul c

theorem norm_le_add_dist {V : Type*} [NormedAddCommGroup V] (a b : V) : ‖a‖ ≤ ‖b‖ + dist a b := by
  rw [dist_eq_norm]
  exact norm_le_norm_add_norm_sub' _ _

/-- A Hölder second derivative near a point gives a germ in the class. -/
theorem C2Germ.of_dist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} {f : E → ℝ} {x : E} {S : Set E} (hS : S ∈ 𝓝 x) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ y ∈ S, ContDiffAt ℝ 2 f y)
    (hh : ∀ y ∈ S, ∀ z ∈ S,
      dist (fderiv ℝ (fderiv ℝ f) y) (fderiv ℝ (fderiv ℝ f) z) ≤ L * dist y z ^ (α:ℝ)) :
    C2Germ α f x := by
  have hx := mem_of_mem_nhds hS
  refine C2Germ.of_nhds (U := S ∩ closedBall x 1)
    (inter_mem hS (closedBall_mem_nhds x one_pos)) ⟨fun y hy => hf y hy.1,?_⟩
  refine HolderClass.of_dist (A := ‖fderiv ℝ (fderiv ℝ f) x‖+L) (B := L) (fun y hy => ?_)
    (fun y hy z hz => hh y hy.1 z hz.1)
  have h1 := hh y hy.1 x hx
  have h2 : dist y x ^ (α:ℝ) ≤ 1 :=
    Real.rpow_le_one dist_nonneg (mem_closedBall.mp hy.2) α.coe_nonneg
  have h3 := norm_le_add_dist (fderiv ℝ (fderiv ℝ f) y) (fderiv ℝ (fderiv ℝ f) x)
  nlinarith

end SteklovLean.Costa
