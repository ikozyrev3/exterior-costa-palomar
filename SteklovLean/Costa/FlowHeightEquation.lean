module

public import SteklovLean.Costa.FlowEndGram
public import SteklovLean.Costa.FlowHeightSymbol
public import SteklovLean.Costa.FlowSectionEllipticity

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 340000

local notation "Grad" => (ℂ →L[ℝ] ℝ)
local notation "Hess" => (ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
local notation "Chart" => (ℂ × ℝ →L[ℝ] Space)

def costaHeightPrincipal (A : Chart) (l : Grad) (U : Hess) : ℝ :=
  let a := A (flowJetTangent l 1)
  let b := A (flowJetTangent l I)
  ⟪b,b⟫ * U 1 1 - ⟪a,b⟫ * U I 1 - ⟪a,b⟫ * U 1 I + ⟪a,a⟫ * U I I

def costaHeightLower (K : ℂ × ℝ → Space) (p : ℂ × ℝ) (l : Grad) : ℝ :=
  let A := fderiv ℝ K p
  let w := A.inverse (flowCurvatureJet 1 I A (fderiv ℝ (fderiv ℝ K) p) l 0)
  w.2 - l w.1

theorem costaHeight_decompose (A : Chart) (H : ℂ × ℝ →L[ℝ] Chart) (l : Grad) (U : Hess) :
    flowCurvatureJet 1 I A H l U = flowCurvatureJet 1 I A H l 0 +
      costaHeightPrincipal A l U • A (0,1) := by
  simp only [flowCurvatureJet,flowJetHessian,costaHeightPrincipal,zero_apply,zero_smul,add_zero]
  module

theorem costaHeight_equation (K : ℂ × ℝ → Space) (u : ℂ → ℝ) (x : ℂ)
    (hk : ContDiffAt ℝ 2 K (x,u x)) (hu : ContDiffAt ℝ 2 u x)
    (hi : Function.Injective (fderiv ℝ K (x,u x)))
    (hz : let f := K ∘ fun z => (z,u z)
          let A := fderiv ℝ f x
          ((LinearMap.range A.toLinearMap)ᗮ).orthogonalProjectionOnto
            (parametricCurvatureJet 1 I (A,fderiv ℝ (fderiv ℝ f) x)) = 0) :
    costaHeightPrincipal (fderiv ℝ K (x,u x)) (fderiv ℝ u x) (fderiv ℝ (fderiv ℝ u) x) +
      costaHeightLower K (x,u x) (fderiv ℝ u x) = 0 := by
  let A := fderiv ℝ K (x,u x)
  let l := fderiv ℝ u x
  let U := fderiv ℝ (fderiv ℝ u) x
  let H := fderiv ℝ (fderiv ℝ K) (x,u x)
  have hs : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap)
      (by simp [Module.finrank_prod])).mp hi
  let B := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs)
  have h := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hz
  rw [Submodule.orthogonal_orthogonal,flowCurvatureJet_eq_graphSection K u x 1 I hk hu] at h
  obtain ⟨v,hv⟩ := h
  have hd := (hk.differentiableAt (by norm_num)).hasFDerivAt.comp (f := fun z => (z,u z)) x
    ((hasFDerivAt_id x).prodMk (hu.differentiableAt (by norm_num)).hasFDerivAt)
  change fderiv ℝ (K ∘ fun z => (z,u z)) x v = _ at hv
  rw [hd.fderiv] at hv
  change B (flowJetTangent l v) = flowCurvatureJet 1 I A H l U at hv
  rw [costaHeight_decompose] at hv
  have he := congrArg (costaHeightCovector B l) hv
  rw [costaHeightCovector_apply,map_add,map_smul] at he
  have he1 : costaHeightCovector B l (A (0,1)) = 1 :=
    (costaHeightCovector_apply B l (0,1)).trans (by simp)
  rw [he1,smul_eq_mul,mul_one] at he
  have he0 : (flowJetTangent l v).2 - l (flowJetTangent l v).1 = 0 := sub_self _
  rw [he0,add_comm] at he
  unfold costaHeightLower
  change costaHeightPrincipal A l U + ((A.inverse _).2 - l (A.inverse _).1) = 0
  rw [show A.inverse = B.symm.toContinuousLinearMap from ContinuousLinearMap.inverse_equiv B]
  exact he.symm

def costaHeightOperator (K : ℂ × ℝ → Space) (p : ℂ × ℝ) (l : Grad) (U : Hess) :=
  costaHeightPrincipal (fderiv ℝ K p) l U + costaHeightLower K p l

theorem costaHeight_difference (K : ℂ × ℝ → Space) (p q : ℂ × ℝ)
    (l m : Grad) (U V : Hess) (h : ℝ)
    (hp : costaHeightOperator K p l U = 0) (hq : costaHeightOperator K q m V = 0) :
    costaHeightPrincipal (fderiv ℝ K q) m (h⁻¹ • (V - U)) =
      -(costaHeightOperator K q m U - costaHeightOperator K p l U) / h := by
  rw [hp,sub_zero]
  unfold costaHeightOperator at hq ⊢
  rw [eq_neg_of_add_eq_zero_right hq]
  simp only [costaHeightPrincipal,smul_apply,sub_apply,smul_eq_mul]
  ring

theorem costaHeight_smooth (K : ℂ × ℝ → Space) (z : ℂ) (t : ℝ) (l : Grad) (U : Hess)
    (hk : ContDiffAt ℝ ∞ K (z,t)) (hi : Function.Injective (fderiv ℝ K (z,t))) :
    ContDiffAt ℝ ∞ (fun p : (ℂ × ℝ) × Grad × Hess =>
      costaHeightPrincipal (fderiv ℝ K p.1) p.2.1 p.2.2 +
      costaHeightLower K p.1 p.2.1) ((z,t),l,U) := by
  let P := (ℂ × ℝ) × Grad × Hess
  let x : P := ((z,t),l,U)
  let A := fderiv ℝ K (z,t)
  have hs : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap)
      (by simp [Module.finrank_prod])).mp hi
  let B := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs)
  have hd := hk.fderiv_right (m := ∞) (by simp)
  have hA : ContDiffAt ℝ ∞ (fun p : P => fderiv ℝ K p.1) x := hd.comp x contDiffAt_fst
  have hH : ContDiffAt ℝ ∞ (fun p : P => fderiv ℝ (fderiv ℝ K) p.1) x :=
    (hd.fderiv_right (m := ∞) (by simp)).comp x contDiffAt_fst
  have hInv : ContDiffAt ℝ ∞ (fun p : P => (fderiv ℝ K p.1).inverse) x :=
    (show ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : Chart → Space →L[ℝ] ℂ × ℝ) A from
      contDiffAt_map_inverse (n := ∞) B).comp (g := ContinuousLinearMap.inverse) x hA
  have hl : ContDiffAt ℝ ∞ (fun p : P => p.2.1) x := contDiffAt_snd.fst
  have hZ : ContDiffAt ℝ ∞ (fun _ : P => (0 : Hess)) x := contDiffAt_const
  have hJ : ContDiffAt ℝ ∞ (fun p : P => flowCurvatureJet 1 I (fderiv ℝ K p.1)
      (fderiv ℝ (fderiv ℝ K) p.1) p.2.1 0) x :=
    (flowCurvatureJet_contDiff (V := Space) (1 : ℂ) I).contDiffAt.comp (f := fun p : P => ((fderiv ℝ K p.1,fderiv ℝ (fderiv ℝ K) p.1),(p.2.1,(0:Hess)))) x
      ((hA.prodMk hH).prodMk (hl.prodMk hZ))
  have hV (v : ℂ) : ContDiffAt ℝ ∞ (fun p : P => fderiv ℝ K p.1 (flowJetTangent p.2.1 v)) x :=
    hA.clm_apply (contDiffAt_const.prodMk (hl.clm_apply contDiffAt_const))
  have hP : ContDiffAt ℝ ∞ (fun p : P => costaHeightPrincipal (fderiv ℝ K p.1) p.2.1 p.2.2) x := by
    have hU (v w : ℂ) : ContDiffAt ℝ ∞ (fun p : P => p.2.2 v w) x :=
      ((show ContDiffAt ℝ ∞ (fun p : P => p.2.2) x from contDiffAt_snd.snd).clm_apply contDiffAt_const).clm_apply contDiffAt_const
    exact (((((hV I).inner ℝ (hV I)).mul (hU 1 1)).sub
      (((hV 1).inner ℝ (hV I)).mul (hU I 1))).sub
      (((hV 1).inner ℝ (hV I)).mul (hU 1 I))).add (((hV 1).inner ℝ (hV 1)).mul (hU I I))
  exact hP.add <| (hInv.clm_apply hJ).snd.sub (hl.clm_apply (hInv.clm_apply hJ).fst)

theorem costaHeight_difference_hessian (u : ℂ → ℝ) (x a : ℂ) (h : ℝ)
    (hx : ContDiffAt ℝ 2 u x) (hy : ContDiffAt ℝ 2 u (x+a)) :
    let w := h⁻¹ • ((fun y => u (y+a)) - u)
    fderiv ℝ (fderiv ℝ w) x = h⁻¹ • (fderiv ℝ (fderiv ℝ u) (x+a) -
      fderiv ℝ (fderiv ℝ u) x) := by
  intro w
  have ht : ContDiffAt ℝ 2 (fun y => u (y+a)) x :=
    hy.comp (f := fun y => y+a) x (contDiffAt_id.add contDiffAt_const)
  have hg : fderiv ℝ w =ᶠ[𝓝 x] h⁻¹ • ((fun y => fderiv ℝ u (y+a)) - fderiv ℝ u) := by
    unfold w
    rw [fderiv_const_smul_field]
    filter_upwards [ht.eventually (by simp),hx.eventually (by simp)] with y h1 h2
    simp only [Pi.smul_apply,Pi.sub_apply]
    rw [fderiv_sub (h1.differentiableAt (by norm_num)) (h2.differentiableAt (by norm_num)),
      fderiv_comp_add_right]
  have hd := (hy.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd' : DifferentiableAt ℝ (fun y => fderiv ℝ u (y+a)) x :=
    hd.comp (f := fun y => y+a) x (differentiableAt_id.add (differentiableAt_const a))
  rw [hg.fderiv_eq,fderiv_const_smul_field (𝕜 := ℝ) (f := ((fun y => fderiv ℝ u (y+a)) - fderiv ℝ u)) h⁻¹,Pi.smul_apply,
    fderiv_sub hd' ((hx.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero),
    fderiv_comp_add_right]

theorem costaHeight_difference_equation (K : ℂ × ℝ → Space) (u : ℂ → ℝ) (x a : ℂ) (h : ℝ)
    (he : ∀ y ∈ ({x,x+a} : Set ℂ), ContDiffAt ℝ 2 u y ∧
      costaHeightOperator K (y,u y) (fderiv ℝ u y) (fderiv ℝ (fderiv ℝ u) y) = 0) :
    let w := h⁻¹ • ((fun y => u (y+a)) - u)
    let F := fun y => costaHeightOperator K (y,u y) (fderiv ℝ u y) (fderiv ℝ (fderiv ℝ u) x)
    costaHeightPrincipal (fderiv ℝ K (x+a,u (x+a))) (fderiv ℝ u (x+a))
      (fderiv ℝ (fderiv ℝ w) x) = -(F (x+a) - F x) / h := by
  obtain ⟨hx,hp⟩ := he x (by simp)
  obtain ⟨hy,hq⟩ := he (x+a) (by simp)
  intro w F
  rw [show fderiv ℝ (fderiv ℝ w) x = _ from costaHeight_difference_hessian u x a h hx hy]
  exact costaHeight_difference K _ _ _ _ _ _ h hp hq

set_option maxHeartbeats 3000000 in
theorem costaMeridian_height_equation (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) :
    ∃ s > 0, ∀ ε (hε : 0 < ε) (u : CostaPhysicalHoleWeightedSource H ε hε α),
      ‖u‖ < s →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε α u x.val +
          costaRegularCarrierResidual D H ε hε α u x = 0) →
      ∀ z ∈ costaPhysicalHoleInteriorLift ε, z ∈ costaRegularParameters →
        let f := costaTimeReading H ε hε α u
        ContDiffAt ℝ 2 f z ∧ costaHeightOperator (costaArticleSectionKernel D) (z,f z)
          (fderiv ℝ f z) (fderiv ℝ (fderiv ℝ f) z) = 0 := by
  obtain ⟨s,hs,h⟩ := costaMeridian_projected_zero D ha H α
  refine ⟨s,hs,?_⟩
  intro ε hε u hu he z hi hz f
  have hx := costaMeridian_lift_nonzero D ha H ε hε ⟨z,hi⟩ hz
  have hf : ContDiffAt ℝ 2 f z := (costaPhysicalHoleWeightedSource_contDiffOn H ε hε α u).contDiffAt
    ((costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds hi)
  exact ⟨hf,costaHeight_equation (costaArticleSectionKernel D) f z
    ((costaArticleSectionKernel_smooth D ha hz hx _).of_le (by simp)) hf
    (costaArticleSectionKernel_injective D ha hz hx _) (h ε hε u hu he ⟨z,hi⟩ hz).2.2⟩

end SteklovLean.Costa
