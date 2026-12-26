module

public import SteklovLean.Costa.FlowHeightCoefficients
public import SteklovLean.Costa.FlowHeightForcing

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1300000

def costaHeightFlatChart (p : ℂ) (r : ℝ) (z : CostaGTPlane) :=
  p + r • equivRealProdCLM.symm z

theorem costaHeightFlatChart_hessian (p : ℂ) (r : ℝ) (hr : r ≠ 0) (w : ℂ → ℝ)
    (z v b : CostaGTPlane) :
    iteratedFDeriv ℝ 2 (w ∘ costaHeightFlatChart p r) z ![v,b] =
      r^2 * fderiv ℝ (fderiv ℝ w) (costaHeightFlatChart p r z)
        (equivRealProdCLM.symm v) (equivRealProdCLM.symm b) := by
  let A : CostaGTPlane ≃L[ℝ] ℂ := equivRealProdCLM.symm.trans
    { toFun := fun x => r • x
      invFun := fun x => r⁻¹ • x
      left_inv := fun x => inv_smul_smul₀ hr x
      right_inv := fun x => smul_inv_smul₀ hr x
      map_add' := fun x y => smul_add r x y
      map_smul' := fun t x => smul_comm r t x
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let g := fun x : ℂ => w (p + x)
  have he := A.iteratedFDerivWithin_comp_right g uniqueDiffOn_univ
    (Set.mem_univ (A z)) 2
  rw [Set.preimage_univ,iteratedFDerivWithin_univ,iteratedFDerivWithin_univ] at he
  change iteratedFDeriv ℝ 2 (g ∘ A) z ![v,b] = _
  rw [he,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  unfold g
  rw [iteratedFDeriv_comp_add_left,iteratedFDeriv_two_apply]
  change fderiv ℝ (fderiv ℝ w) (costaHeightFlatChart p r z)
    (r • equivRealProdCLM.symm v) (r • equivRealProdCLM.symm b) = _
  simp only [map_smul,smul_apply,smul_eq_mul]
  ring

theorem costaHeightFlatChart_equation (K : ℂ × ℝ → Space) (u : ℂ → ℝ)
    (p a : ℂ) (r h : ℝ) (hr : r ≠ 0) (z : CostaGTPlane)
    (he : ∀ y ∈ ({costaHeightFlatChart p r z,costaHeightFlatChart p r z+a} : Set ℂ),
      ContDiffAt ℝ 2 u y ∧
      costaHeightOperator K (y,u y) (fderiv ℝ u y) (fderiv ℝ (fderiv ℝ u) y) = 0) :
    let φ := costaHeightFlatChart p r
    let q := fun y => costaHeightCoefficients K u (φ y + a)
    let w := h⁻¹ • ((fun y => u (y+a)) - u)
    costaGTFlatOperator (fun y => (q y).1) (fun y => (q y).2.1) (fun y => (q y).2.2)
      0 0 0 (w ∘ φ) z = r^2 * costaHeightForcing K u a h (φ z) := by
  intro φ q w
  have hd : costaHeightPrincipal (fderiv ℝ K (φ z+a,u (φ z+a))) (fderiv ℝ u (φ z+a))
      (fderiv ℝ (fderiv ℝ w) (φ z)) = costaHeightForcing K u a h (φ z) :=
    costaHeight_difference_equation K u (φ z) a h he
  have h1 : equivRealProdCLM.symm (1,0) = 1 := by rfl
  have hi : equivRealProdCLM.symm (0,1) = I := by rfl
  rw [← hd]
  simp only [costaGTFlatOperator,q,φ,costaHeightCoefficients,costaHeightPrincipal,
    costaHeightFlatChart_hessian p r hr,h1,hi,Pi.zero_apply,zero_mul,add_zero]
  ring

def costaHeightFlatOrigin (x : ℂ) (r : ℝ) := x + r • ((1/128 : ℝ) • I)

theorem costaHeightFlatOrigin_center (x : ℂ) (r : ℝ) :
    costaGTInnerHalfSquare ∈ 𝓝 ((0,-1/128) : CostaGTPlane) ∧
    costaHeightFlatChart (costaHeightFlatOrigin x r) r (0,-1/128) = x := by
  constructor
  · exact prod_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
      (Icc_mem_nhds (by norm_num) (by norm_num))
  · have h : equivRealProdCLM.symm (0,-1/128) = (-1/128 : ℝ) • I := by
      apply equivRealProdCLM.injective
      rw [ContinuousLinearEquiv.apply_symm_apply,map_smul]
      change _ = (-1/128 : ℝ) • ((0,1) : CostaGTPlane)
      simp
    unfold costaHeightFlatChart costaHeightFlatOrigin
    rw [h,neg_div,neg_smul,smul_neg,add_neg_cancel_right]

theorem costaHeightFlatOrigin_ball (x : ℂ) (r : ℝ) (hr : 0 < r)
    (z : CostaGTPlane) (hz : z ∈ costaGTOuterHalfSquare) :
    costaHeightFlatChart (costaHeightFlatOrigin x r) r z ∈ closedBall x r := by
  obtain ⟨⟨ha,hb⟩,hc,hd⟩ := hz
  have h : ‖equivRealProdCLM.symm z‖ ≤ 1/2 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2),
      Complex.sq_norm,Complex.normSq_apply]
    change z.1*z.1 + z.2*z.2 ≤ _
    nlinarith
  rw [mem_closedBall,costaHeightFlatChart,costaHeightFlatOrigin,add_assoc,dist_eq_norm,
    add_sub_cancel_left,← smul_add,norm_smul,Real.norm_of_nonneg hr.le]
  apply mul_le_of_le_one_right hr.le
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_I,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/128)]
  linarith

theorem costaMeridian_height_flat (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) :
    ∃ s > 0, ∀ ε (hε : 0 < ε) (u : CostaPhysicalHoleWeightedSource H ε hε α),
      ‖u‖ < s →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε α u x.val +
          costaRegularCarrierResidual D H ε hε α u x = 0) →
      ∀ x ∈ costaPhysicalHoleInteriorLift ε, x ∈ costaRegularParameters →
        ∃ R > 0, ∀ r : ℝ, 0 < r → r ≤ R → ∀ a : ℂ, ‖a‖ ≤ R → ∀ h : ℝ,
          let f := costaTimeReading H ε hε α u
          let K := costaArticleSectionKernel D
          let φ := costaHeightFlatChart (costaHeightFlatOrigin x r) r
          let q := fun y => costaHeightCoefficients K f (φ y + a)
          let w := h⁻¹ • ((fun y => f (y+a)) - f)
          ∀ z ∈ costaGTOuterHalfSquare, ContDiffAt ℝ 2 (w ∘ φ) z ∧
            costaGTFlatOperator (fun y => (q y).1) (fun y => (q y).2.1) (fun y => (q y).2.2)
              0 0 0 (w ∘ φ) z = r^2 * costaHeightForcing K f a h (φ z) := by
  obtain ⟨s,hs,he⟩ := costaMeridian_height_equation D ha H α
  refine ⟨s,hs,?_⟩
  intro ε hε u hu hu' x hx hx'
  obtain ⟨b,hb,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem
    ((costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds hx)
    (isOpen_costaRegularParameters.mem_nhds hx'))
  refine ⟨b/2,by positivity,?_⟩
  intro r hr hr' a ha' h f K φ q w z hz
  have hz' : dist (φ z) x ≤ r := mem_closedBall.mp (costaHeightFlatOrigin_ball x r hr z hz)
  have h1 := hsub (show φ z ∈ closedBall x b from mem_closedBall.mpr (by linarith))
  have h2 := hsub (show φ z+a ∈ closedBall x b by
    apply mem_closedBall.mpr
    apply (dist_triangle _ (φ z) _).trans
    rw [dist_eq_norm,add_sub_cancel_left]
    linarith)
  have hy := he ε hε u hu hu' _ h1.1 h1.2
  have hv := he ε hε u hu hu' _ h2.1 h2.2
  constructor
  · have ht : ContDiffAt ℝ 2 (fun y => f (y+a)) (φ z) :=
      hv.1.comp (f := fun y => y+a) _ (contDiffAt_id.add contDiffAt_const)
    have hw : ContDiffAt ℝ 2 w (φ z) := contDiffAt_const.smul (ht.sub hy.1)
    apply hw.comp
    unfold φ costaHeightFlatChart
    fun_prop
  · apply costaHeightFlatChart_equation K f _ a r h hr.ne' z
    intro y hmem
    rcases Set.mem_insert_iff.mp hmem with rfl | hmem
    · exact hy
    · rw [Set.mem_singleton_iff.mp hmem]
      exact hv

end SteklovLean.Costa
