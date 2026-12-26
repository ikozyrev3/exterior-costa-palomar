module

public import SteklovLean.Costa.FlowHeightThirdChart
public import SteklovLean.Costa.FlowLinearDifference
public import SteklovLean.Costa.UniformInteriorFlat

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Complex Filter Metric Set
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

/-- Common bound for the supremum and Hölder seminorm on a specified set. -/
def CostaHolderBound {E V : Type*} [PseudoMetricSpace E] [NormedAddCommGroup V]
    (α M : ℝ≥0) (f : E → V) (S : Set E) : Prop :=
  (∀ z ∈ S, ‖f z‖ ≤ M) ∧ HolderOnWith M α f S

namespace CostaHolderBound
variable {E F V W : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
  [NormedAddCommGroup V] [NormedAddCommGroup W]
  {α M N : ℝ≥0} {f : E → V} {S T : Set E}

theorem mono (h : CostaHolderBound α M f S) (hs : T ⊆ S) (hm : M ≤ N) :
    CostaHolderBound α N f T :=
  ⟨fun z hz => (h.1 z (hs hz)).trans (by exact_mod_cast hm),(h.2.mono hs).mono_const hm⟩

theorem post [NormedSpace ℝ V] [NormedSpace ℝ W] (h : CostaHolderBound α M f S)
    (A : V →L[ℝ] W) : CostaHolderBound α (‖A‖₊ * M) (A ∘ f) S := by
  refine ⟨fun z hz => (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h.1 z hz)
    (norm_nonneg A)),?_⟩
  simpa using A.lipschitzWith.holderWith.comp_holderOnWith h.2

theorem pre (h : CostaHolderBound α M f S) {φ : F → E} {U : Set F}
    (hl : LipschitzWith N φ) (hs : MapsTo φ U S) :
    CostaHolderBound α (max M (M * N ^ (α:ℝ))) (f ∘ φ) U := by
  refine ⟨fun z hz => (h.1 _ (hs hz)).trans (by simp),?_⟩
  have hh : HolderOnWith (M * N ^ (α:ℝ)) α (f ∘ φ) U := by
    simpa using h.2.comp hl.lipschitzOnWith.holderOnWith hs
  exact hh.mono_const (le_max_right _ _)

theorem congr (h : CostaHolderBound α M f S) {g : E → V} (he : EqOn f g S) :
    CostaHolderBound α M g S := by
  refine ⟨fun x hx => by rw [← he hx]; exact h.1 x hx,?_⟩
  intro x hx y hy
  rw [← he hx,← he hy]
  exact h.2 x hx y hy

end CostaHolderBound

/-- Transfer of the flat Hessian bound through the inverse affine chart.
Neither the neighborhood nor the constant depends on the scalar field. -/
theorem costaUniformInterior_transfer (x : ℂ) (r : ℝ) (hr : 0 < r)
    (α M : ℝ≥0) (S : Set CostaGTPlane) (hS : S ∈ 𝓝 costaFlatCenter) :
    ∃ U ∈ 𝓝 x, ∃ L : ℝ≥0, ∀ u : ℂ → ℝ,
      CostaHolderBound α M (iteratedFDeriv ℝ 2
        (u ∘ costaHeightFlatChart (costaHeightFlatOrigin x r) r)) S →
      CostaHolderBound α L (iteratedFDeriv ℝ 2 u) U := by
  let e : CostaGTPlane ≃L[ℝ] ℂ := equivRealProdCLM.symm.trans
    { toFun := fun x => r • x
      invFun := fun x => r⁻¹ • x
      left_inv := fun x => inv_smul_smul₀ hr.ne' x
      right_inv := fun x => smul_inv_smul₀ hr.ne' x
      map_add' := fun x y => smul_add r x y
      map_smul' := fun t x => smul_comm r t x
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let p := costaHeightFlatOrigin x r
  let φ := costaHeightFlatChart p r
  let ψ := fun y : ℂ => -e.symm p + e.symm y
  have hp (y : ℂ) : φ (ψ y) = y := by
    change p + e (-e.symm p + e.symm y) = y
    rw [map_add,map_neg,e.apply_symm_apply,e.apply_symm_apply]
    abel
  have hx : ψ x = costaFlatCenter := by
    apply e.injective
    apply add_left_cancel (a := p)
    exact (hp x).trans (costaHeightFlatOrigin_center x r).2.symm
  have hl : LipschitzWith ‖e.symm.toContinuousLinearMap‖₊ ψ := by
    intro y z
    simpa [ψ,edist_add_left] using e.symm.toContinuousLinearMap.lipschitzWith y z
  have hm : ψ ⁻¹' S ∈ 𝓝 x := hl.continuous.continuousAt.preimage_mem_nhds (by rwa [hx])
  let A := ContinuousMultilinearMap.compContinuousLinearMapL
    (F := ℝ) (fun _ : Fin 2 => e.symm.toContinuousLinearMap)
  refine ⟨_,hm,‖A‖₊ * max M (M * ‖e.symm.toContinuousLinearMap‖₊ ^ (α:ℝ)),?_⟩
  intro u hu
  apply ((hu.pre hl (show MapsTo ψ (ψ ⁻¹' S) S from fun _ hz => hz)).post A).congr
  intro y _
  have he := costaIteratedFDeriv_affine_equiv e.symm (-e.symm p) (u ∘ φ) 2 y
  have heq : (fun z => (u ∘ φ) (-e.symm p + e.symm z)) = u := by
    funext z
    change u (φ (ψ z)) = _
    rw [hp]
  rw [heq] at he
  exact he.symm

/-- Common local Schauder estimate in the complex coordinate of the article.
The data can vary arbitrarily subject to the same displayed bounds. -/
theorem costaUniformInterior_schauder
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (α : ℝ≥0) (hp : 0 < α) (hl : α < 1)
    (c C : ℝ) (hc : 0 < c) (hC : 0 < C) (M : ℝ≥0)
    (x : ℂ) (S : Set ℂ) (hS : S ∈ 𝓝 x) :
    ∃ U ∈ 𝓝 x, ∃ L : ℝ≥0, ∀ (q : ℂ → ℝ × ℝ × ℝ) (u F : ℂ → ℝ),
      CostaHolderBound α M q S → CostaHolderBound α M F S →
      CostaHolderBound α M u S → CostaHolderBound α M (fderiv ℝ u) S →
      (∀ z ∈ S, costaPrincipalBounds c C (q z)) →
      (∀ z ∈ S, ContDiffAt ℝ 2 u z ∧
        costaLinearOperator q F z (fderiv ℝ (fderiv ℝ u) z) = 0) → C2Holder α u S →
      CostaHolderBound α L (iteratedFDeriv ℝ 2 u) U := by
  obtain ⟨r,hr,hrS⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hS
  let p := costaHeightFlatOrigin x r
  let φ := costaHeightFlatChart p r
  let A := costaHeightFlatLinear r
  let B : (ℂ →L[ℝ] ℝ) →L[ℝ] (CostaGTPlane →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ CostaGTPlane ℂ ℝ).flip A
  let T : ℝ →L[ℝ] ℝ := (r^2) • ContinuousLinearMap.id ℝ ℝ
  let N := max M (M * ‖A‖₊ ^ (α:ℝ))
  let K := max N (max (‖B‖₊ * N) (‖T‖₊ * N))
  have hN : N ≤ K := le_max_left _ _
  have hB : ‖B‖₊ * N ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hT : ‖T‖₊ * N ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hφ : LipschitzWith ‖A‖₊ φ := by
    intro z w
    change edist (p + A z) (p + A w) ≤ _
    rw [edist_add_left]
    exact A.lipschitzWith z w
  have hmap : MapsTo φ costaGTOuterHalfSquare S :=
    fun z hz => hrS (costaHeightFlatOrigin_ball x r hr z hz)
  obtain ⟨V,hV,L,hflat⟩ := costaUniformInterior_flat O α hp hl c C hc hC K K
  obtain ⟨U,hU,J,hback⟩ := costaUniformInterior_transfer x r hr α L V hV
  refine ⟨U,hU,J,?_⟩
  intro q u F hq hF hu hd hell he huα
  let Q := q ∘ φ
  let w := u ∘ φ
  let G := T ∘ F ∘ φ
  have hQ : CostaHolderBound α K Q costaGTOuterHalfSquare :=
    (hq.pre hφ hmap).mono Subset.rfl hN
  have hw : CostaHolderBound α K w costaGTOuterHalfSquare :=
    (hu.pre hφ hmap).mono Subset.rfl hN
  have hG : CostaHolderBound α K G costaGTOuterHalfSquare :=
    ((hF.pre hφ hmap).post T).mono Subset.rfl hT
  have hdw : CostaHolderBound α K (fderiv ℝ w) costaGTOuterHalfSquare := by
    apply (((hd.pre hφ hmap).post B).mono Subset.rfl hB).congr
    intro z hz
    exact (costaHeightFlatChart_fderiv p r u z
      ((he _ (hmap hz)).1.differentiableAt (by norm_num))).symm
  apply hback
  refine hflat Q w G ?_ ?_ hQ.2 hG.2 hw.2 hdw.2 ?_
  · intro z hz
    obtain ⟨hdz,heq⟩ := he _ (hmap hz)
    have hs : ContDiff ℝ 2 φ := by unfold φ costaHeightFlatChart; fun_prop
    refine ⟨hdz.comp _ hs.contDiffAt,?_⟩
    change costaGTFlatOperator _ _ _ _ _ _ (u ∘ costaHeightFlatChart p r) z =
      r^2 * F (φ z)
    rw [← sub_eq_zero.mp heq]
    have h1 : equivRealProdCLM.symm (1,0) = 1 := by rfl
    have hi : equivRealProdCLM.symm (0,1) = I := by rfl
    simp only [costaGTFlatOperator,Q,Function.comp_apply,φ,costaLinearPrincipal,
      costaHeightFlatChart_hessian p r hr.ne',h1,hi,Pi.zero_apply,zero_mul,add_zero]
    ring
  · exact fun z hz => ⟨hQ.1 z hz,hG.1 z hz,hw.1 z hz,hdw.1 z hz,hell _ (hmap hz)⟩
  · exact huα.flat (by exact_mod_cast hl.le) p r hmap

end SteklovLean.Costa
