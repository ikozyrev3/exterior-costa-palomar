module

public import SteklovLean.Costa.ConstantObliqueFirstOrder
public import SteklovLean.Costa.FlowHeightCutoffProblem

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

def costaPrincipalBounds (c C : ℝ) (a : ℝ × ℝ × ℝ) : Prop :=
  ∀ ξ : ℝ × ℝ,
    c*(ξ.1^2+ξ.2^2) ≤ a.1*ξ.1^2+2*a.2.1*ξ.1*ξ.2+a.2.2*ξ.2^2 ∧
    a.1*ξ.1^2+2*a.2.1*ξ.1*ξ.2+a.2.2*ξ.2^2 ≤ C*(ξ.1^2+ξ.2^2)

abbrev costaFlatCenter : CostaGTPlane := (0,-1/128)

def costaInteriorFlatOp (q : CostaGTPlane → ℝ × ℝ × ℝ) :=
  costaGTFlatOperator (fun y => (q y).1) (fun y => (q y).2.1) (fun y => (q y).2.2) 0 0 0

/-- Uniform interior Hessian estimates from the corrected oblique estimate.
The same neighborhood and constant work for every coefficient field and
solution with the displayed common bounds. The solutions are in the class
`C²,α`, as in the oblique estimate, but no bound of the Hessian is assumed. -/
theorem costaUniformInterior_flat
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (α : ℝ≥0) (hp : 0 < α) (hl : α < 1)
    (c C : ℝ) (hc : 0 < c) (hC : 0 < C) (M K : ℝ≥0) :
    ∃ U ∈ 𝓝 costaFlatCenter, ∃ L : ℝ≥0,
      ∀ (q : CostaGTPlane → ℝ × ℝ × ℝ) (w F : CostaGTPlane → ℝ),
        let S := costaGTOuterHalfSquare
        (∀ z ∈ S, ContDiffAt ℝ 2 w z ∧ costaInteriorFlatOp q w z = F z) →
        (∀ z ∈ S, ‖q z‖ ≤ M ∧ ‖F z‖ ≤ M ∧ ‖w z‖ ≤ M ∧ ‖fderiv ℝ w z‖ ≤ M ∧
          costaPrincipalBounds c C (q z)) →
        HolderOnWith K α q S → HolderOnWith K α F S →
        HolderOnWith K α w S → HolderOnWith K α (fderiv ℝ w) S → C2Holder α w S →
        (∀ z ∈ U, ‖iteratedFDeriv ℝ 2 w z‖ ≤ L) ∧
          HolderOnWith L α (iteratedFDeriv ℝ 2 w) U := by
  have hl' : (α:ℝ) < 1 := by exact_mod_cast hl
  let A := costaHeightObliqueControls α hp hl' c C hc hC M K
  obtain ⟨B,G,hcut⟩ := costaHeightCutoff_uniform_of_component_bounds (max 1 M) (max 1 K) α
  obtain ⟨T,_,hT⟩ := costa_firstOrderObliqueSchauder_constant_boundary O A
  have hχ : ∀ᶠ z in 𝓝 costaFlatCenter, costaHeightCutoff z = 1 := by
    change (fun z => costaHeightCutoff z) =ᶠ[𝓝 ((0,-1/128) : CostaGTPlane)] fun _ => 1
    simpa using costaHeightCutoff_center (fun _ => 1)
  let U := costaGTInnerHalfSquare ∩ interior {z | costaHeightCutoff z = 1}
  have hU : U ∈ 𝓝 costaFlatCenter :=
    inter_mem (costaHeightFlatOrigin_center 0 1).1 (interior_mem_nhds.mpr hχ)
  refine ⟨U,hU,T*(M+B+G),?_⟩
  intro q w F S he hb hq hF hw hd hwα
  have hi : HolderOnWith (max 1 K) α (fun z : CostaGTPlane => z) S := by
    have h : HolderOnWith (1:ℝ).toNNReal α (fun z : CostaGTPlane => z) S :=
      costaGTOuterHalfSquare_lipschitz_holder α hl.le 1 _ (by intros; simp)
    exact h.mono_const (by simp)
  have hmax : (M:ℝ) ≤ (max 1 M : ℝ≥0) := by exact_mod_cast le_max_right 1 M
  have hbound (z : CostaGTPlane) (hz : z ∈ S) : ‖z‖ ≤ (max 1 M : ℝ≥0) := by
    have hz0 : (0: CostaGTPlane) ∈ S := by constructor <;> constructor <;> norm_num [S,costaGTOuterHalfSquare]
    have h1 : ‖z‖ ≤ 1 := by simpa using costaGTOuterHalfSquare_diameter z hz 0 hz0
    exact h1.trans (by simp)
  have hdata := hcut q w F he (by
    intro z hz
    obtain ⟨a,b,d,e,_⟩ := hb z hz
    exact ⟨hbound z hz,a.trans hmax,b.trans hmax,d.trans hmax,e.trans hmax⟩)
    hi (hq.mono_const (le_max_right _ _)) (hF.mono_const (le_max_right _ _))
    (hw.mono_const (le_max_right _ _)) (hd.mono_const (le_max_right _ _))
  let v := fun z => costaHeightCutoff z * w z
  obtain ⟨hq1,hq2,hq3⟩ := costaHeightCoefficient_components α K q hq
  have hval (z) (hz : z ∈ S) : ‖q z‖ ≤ M := (hb z hz).1
  have hv (z) (hz : z ∈ S) : ‖v z‖ ≤ M := by
    have h1 : ‖costaHeightCutoff z‖ ≤ 1 := by
      rw [Real.norm_eq_abs,costaHeightCutoff,abs_of_nonneg costaHeightVerticalBump.nonneg]
      exact costaHeightVerticalBump.le_one
    unfold v
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (hb z hz).2.2.1
  let P := costaHeightObliqueProblem α hp hl' c C hc hC M K q v M B G
    (hwα.cutoff hl'.le)
    (fun z hz => (norm_fst_le (q z)).trans (hval z hz))
    (fun z hz => (norm_fst_le (q z).2).trans ((norm_snd_le (q z)).trans (hval z hz)))
    (fun z hz => (norm_snd_le (q z).2).trans ((norm_snd_le (q z)).trans (hval z hz)))
    hq1 hq2 hq3 (fun z hz => (hb z hz).2.2.2.2) hv hdata.1 hdata.2.1 hdata.2.2
  have hest := hT P ⟨0,1,rfl,rfl⟩
  have hess (z) (hz : z ∈ U) : iteratedFDeriv ℝ 2 w z = P.solutionHessian z := by
    have hlocal : v =ᶠ[𝓝 z] w := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hz.2] with y hy
      exact (congrArg (fun a => a * w y) (show costaHeightCutoff y = 1 from hy)).trans (one_mul _)
    exact (hlocal.iteratedFDeriv ℝ 2).eq_of_nhds.symm
  have hR : P.solutionSup + P.sourceSup + P.sourceHolder + P.boundarySup +
      P.boundaryDerivativeSup + P.boundaryDerivativeHolder = M+B+G := by
    change M+B+G+0+0+0 = _
    simp
  constructor
  · intro z hz
    rw [hess z hz]
    simpa only [hR] using (hest.1 z hz.1).2.2
  · intro x hx y hy
    rw [hess x hx,hess y hy]
    simpa only [hR, show A.alpha = α from rfl] using hest.2 x hx.1 y hy.1

end SteklovLean.Costa
