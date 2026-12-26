module

public import SteklovLean.Costa.ArticleEndNormalLimits
public import SteklovLean.Costa.FlowEndMetric
public import SteklovLean.Costa.FlowNormalizedTrace

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Complex Filter Asymptotics
open scoped Topology ContDiff RealInnerProductSpace

lemma costaCoverHessian_component {z : ℂ} (hz : z ∈ costaRegularParameters)
    (u v : ℂ) (j : Fin 3) :
    fderiv ℝ (fderiv ℝ costaEuclideanCover) z u v j =
      (deriv (fun x => saddleDifferential x j) z * v * u).re := by
  let L : CostaAmbient →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) j
  have hd := ((contDiffAt_costaEuclideanCover hz).fderiv_right
    (m := 1) (by simp)).differentiableAt one_ne_zero
  have ht := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v z)
  have he : (fun x => L (fderiv ℝ costaEuclideanCover x v)) =ᶠ[𝓝 z]
      fun x => (saddleDifferential x j * v).re := by
    filter_upwards [isOpen_costaRegularParameters.mem_nhds hz] with x hx
    rw [fderiv_costaEuclideanCover hx]
    rfl
  have hp := ((analyticAt_saddleDifferential_of_regular hz.1 hz.2.1 hz.2.2 j).differentiableAt.hasDerivAt.mul_const v)
  have h := congrArg (fun f : ℂ →L[ℝ] ℝ => f u) ((L.hasFDerivAt.comp z ht).unique
    ((reCLM.hasFDerivAt.comp z hp.complexToReal_fderiv).congr_of_eventuallyEq he))
  simpa [L,mul_comm] using h

/-- The leading cubic pole disappears after pairing with any smooth vector
which is vertical at the puncture. -/
theorem costaEndHessian_pair_factor {a : ℂ} (ha : a ∈ ({0,1 / 2,I / 2} : Set ℂ))
    {N : ℂ → CostaAmbient} (hn : ContDiffAt ℝ ∞ N 0)
    (h₀ : N 0 0 = 0) (h₁ : N 0 1 = 0) (u v : ℂ) :
    ∃ B : ℂ → ℂ, ContDiffAt ℝ ∞ B 0 ∧ B 0 = 0 ∧
      ∀ᶠ w in 𝓝[≠] (0 : ℂ),
        ⟪N w,fderiv ℝ (fderiv ℝ costaEuclideanCover) (a+w) u v⟫ = (B w / w ^ 3).re := by
  obtain ⟨G,hG,_,h₂,he⟩ := costaEndPole_derivative ha
  let B := fun w => ∑ j : Fin 3, (N w j : ℂ) * (G w j * v * u)
  refine ⟨B,?_,?_,?_⟩
  · have hc (j : Fin 3) : ContDiffAt ℝ ∞ (fun w => (N w j : ℂ)) 0 := by
      let L : CostaAmbient →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) j
      exact (ofRealCLM.comp L).contDiff.contDiffAt.comp 0 hn
    have hg (j : Fin 3) : ContDiffAt ℝ ∞ (fun w => G w j) 0 :=
      (hG j).contDiffAt.restrict_scalars ℝ
    simp only [B,Fin.sum_univ_three]
    fun_prop
  · simp [B,Fin.sum_univ_three,h₀,h₁,h₂]
  filter_upwards [self_mem_nhdsWithin,costaEnd_regular_germ ha,eventually_all.mpr he]
    with w hw hz h
  have hw' : w ≠ 0 := hw
  have hi (x y : CostaAmbient) : ⟪x,y⟫ = ∑ j : Fin 3, x j * y j :=
    inner_costaAmbientCoordinates (costaAmbientCoordinates.symm x) (costaAmbientCoordinates.symm y)
  rw [hi]
  simp only [B,Finset.sum_div,Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [costaCoverHessian_component hz,h j]
  rw [show (N w j : ℂ) * (w ^ 3 * deriv (fun x => saddleDifferential x j) (a+w) * v * u) /
      w ^ 3 = (N w j : ℂ) * (deriv (fun x => saddleDifferential x j) (a+w) * v * u) by
        field_simp,Complex.re_ofReal_mul]


lemma costaEndNormal_germ {a : ℂ} (ha : a ∈ ({0,1 / 2,I / 2} : Set ℂ)) :
    ∃ N : ℂ → CostaAmbient, ContDiffAt ℝ ∞ N 0 ∧ N 0 0 = 0 ∧ N 0 1 = 0 ∧
      ∀ᶠ w in 𝓝[≠] (0 : ℂ), N w = costaGaussNormal (a+w) := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
  rcases ha with rfl|rfl|rfl
  · refine ⟨costaPlanarGaussNormalExtension,contDiffAt_costaPlanarGaussNormalExtension,
      ?_,?_,by simpa [Filter.EventuallyEq] using costaPlanarGaussNormalExtension_germ⟩ <;>
      rw [costaPlanarGaussNormalExtension_zero] <;> rfl
  · refine ⟨fun w => costaGaussNormal (1/2+w),?_,?_,?_,Eventually.of_forall fun _ => rfl⟩
    · apply ContDiffAt.comp (g := costaGaussNormal) (f := fun w => 1/2+w)
      · simpa using contDiffAt_costaGaussNormal_of_nonlattice half_not_mem_squareLattice
      · fun_prop
    all_goals dsimp only; rw [add_zero,costaGaussNormal_half]; rfl
  · refine ⟨fun w => costaGaussNormal (I/2+w),?_,?_,?_,Eventually.of_forall fun _ => rfl⟩
    · apply ContDiffAt.comp (g := costaGaussNormal) (f := fun w => I/2+w)
      · simpa using contDiffAt_costaGaussNormal_of_nonlattice I_half_not_mem_squareLattice
      · fun_prop
    all_goals dsimp only; rw [add_zero,costaGaussNormal_I_half]; rfl

def costaEndGramVector (r : ℝ) (n v w p q : CostaAmbient) : CostaAmbient :=
  costaReducedNormal n (v + r • p) (w + r • q) p q
    (1 + costaMetricIncrement r v v p p) (costaMetricIncrement r v w p q)
    (1 + costaMetricIncrement r w w q q)


end SteklovLean.Costa
