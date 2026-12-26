module

public import SteklovLean.Costa.ActualGTHessianChartPullback

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

/-! Direct chart-coordinate identities, independent of the unrelated
compactness and oblique estimates in the original meridian development. -/
noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Manifold
open scoped ContDiff RealInnerProductSpace NNReal Topology Manifold
set_option maxHeartbeats 4000000

/-- The exact differential of the physical GT map is the article frame after
the scaled graph shear. No metric normalization is discarded. -/
theorem costaGTPhysicalArticleMap_fderiv_apply_formula_direct
    (ε ρ : ℝ) (γ : ℝ → ℂ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀) (p v : CostaGTPlane)
    (hg : DifferentiableAt ℝ c.graphFunction (ρ*p.1)) :
    let speed := ‖deriv γ t₀‖
    let tangent : ℂ := speed⁻¹ • deriv γ t₀
    let frame := costaArticleGraphFrameLinearMap speed tangent (Complex.I * tangent)
    fderiv ℝ (costaGTPhysicalArticleMap γ t₀ ε ρ c) p v =
      (ε*ρ/Real.pi) • frame (v.1,v.2 + deriv c.graphFunction (ρ*p.1)*v.1) := by
  intro speed tangent frame
  let coords : CostaGTPlane → CostaGTPlane :=
    fun q => (ρ*q.1,ρ*q.2+c.graphFunction (ρ*q.1))
  let L : CostaGTPlane →L[ℝ] ℂ := (ε/Real.pi) • frame
  have hfst : HasFDerivAt (fun q : CostaGTPlane => ρ*q.1)
      (ρ • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    simpa [smul_eq_mul] using
      (hasFDerivAt_fst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p).const_mul ρ
  have hsnd : HasFDerivAt (fun q : CostaGTPlane => ρ*q.2)
      (ρ • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    simpa [smul_eq_mul] using
      (hasFDerivAt_snd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p).const_mul ρ
  have hcoord : HasFDerivAt coords
      ((ρ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ρ • ContinuousLinearMap.snd ℝ ℝ ℝ +
          (fderiv ℝ c.graphFunction (ρ*p.1)).comp (ρ • ContinuousLinearMap.fst ℝ ℝ ℝ))) p := by
    exact hfst.prodMk (hsnd.add (hg.hasFDerivAt.comp p hfst))
  have hframe : HasFDerivAt (costaArticleGraphAffineMap γ t₀ (ε/Real.pi) omega) L (coords p) := by
    change HasFDerivAt ((fun _ : CostaGTPlane => omega+(ε/Real.pi) • γ t₀) +
      (L : CostaGTPlane → ℂ)) L (coords p)
    simpa [zero_add] using (hasFDerivAt_const (𝕜 := ℝ)
      (omega+(ε/Real.pi) • γ t₀) (coords p)).add L.hasFDerivAt
  have hD := (hframe.comp p hcoord).fderiv
  change fderiv ℝ (costaGTPhysicalArticleMap γ t₀ ε ρ c) p = _ at hD
  rw [hD]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,add_apply,smul_apply,
    smul_eq_mul]
  rw [fderiv_real_apply_eq_deriv_mul]
  change (ε/Real.pi) • frame (ρ*v.1,ρ*v.2 + deriv c.graphFunction (ρ*p.1)*(ρ*v.1)) = _
  have hv : (ρ*v.1,ρ*v.2 + deriv c.graphFunction (ρ*p.1)*(ρ*v.1)) =
      ρ • (v.1,v.2 + deriv c.graphFunction (ρ*p.1)*v.1) := by
    ext <;> simp [smul_eq_mul] <;> ring
  rw [hv,map_smul,smul_smul]
  congr 1
  ring

/-- The normalized inverse differential is exactly the inverse graph shear
applied to the article tangent-normal coordinates. -/
theorem costaGTPhysicalArticleMap_normalizedInverse_formula_direct
    (ε ρ : ℝ) (hε : 0 < ε) (hρ : 0 < ρ) (hρle : ρ ≤ 1/8)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hspeed : (1/2 : ℝ) ≤ ‖deriv γ t₀‖)
    (hsecond : ∀ t, ‖deriv (deriv γ) t‖ ≤ 2)
    (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare) (z : ℂ) :
    let E := costaGTPhysicalArticleMap_fderivEquiv ε hε ρ hρ hρle γ hγ t₀ c hspeed hsecond p hp
    let q := costaBoundaryProjectionVectorCoordinates γ t₀ z
    (ε*ρ) • E.symm z = Real.pi • (q.1,q.2 - deriv c.graphFunction (ρ*p.1)*q.1) := by
  intro E q
  have hpball : ρ*p.1 ∈ closedBall 0 (1/32 : ℝ) := by
    have hx : |p.1| ≤ 1/32 := abs_le.mpr hp.1
    have hscaled : |ρ*p.1| ≤ 1/32 := by
      rw [abs_mul,abs_of_pos hρ]
      calc
        ρ * |p.1| ≤ (1/8) * (1/32) := mul_le_mul hρle hx (by norm_num) (by norm_num)
        _ ≤ 1/32 := by norm_num
    simpa [Metric.mem_closedBall,Real.dist_eq] using hscaled
  have htarget := c.target_uniform_radius hpball
  have hg : DifferentiableAt ℝ c.graphFunction (ρ*p.1) :=
    (c.graph_smooth.contDiffAt (c.parameterChart.open_target.mem_nhds htarget)).differentiableAt (by simp)
  let speed := ‖deriv γ t₀‖
  let tangent : ℂ := speed⁻¹ • deriv γ t₀
  let frame := costaArticleGraphFrameLinearMap speed tangent (Complex.I*tangent)
  have hframe : frame q = z := by
    have hh := costaBoundaryProjectionVectorCoordinates_reconstruct γ t₀ (by linarith : 0 < ‖deriv γ t₀‖) z
    rw [costaArticleGraphFrameLinearMap_apply]
    exact hh.symm
  apply E.injective
  rw [map_smul,E.apply_symm_apply,map_smul]
  change (ε*ρ) • z = Real.pi •
    fderiv ℝ (costaGTPhysicalArticleMap γ t₀ ε ρ c) p
      (q.1,q.2-deriv c.graphFunction (ρ*p.1)*q.1)
  rw [costaGTPhysicalArticleMap_fderiv_apply_formula_direct ε ρ γ t₀ c p _ hg]
  change (ε*ρ) • z = Real.pi • ((ε*ρ/Real.pi) • frame
    (q.1,(q.2-deriv c.graphFunction (ρ*p.1)*q.1)+deriv c.graphFunction (ρ*p.1)*q.1))
  have hv : (q.1,(q.2-deriv c.graphFunction (ρ*p.1)*q.1)+deriv c.graphFunction (ρ*p.1)*q.1) = q := by
    ext <;> simp
  rw [hv,hframe,smul_smul]
  congr 1
  field_simp [Real.pi_ne_zero]


/-- The normalized inverse GT chart sends a scaled oriented unit normal of
the article boundary curve to the exact graph-conormal vector. -/
theorem costaGTPhysicalArticleMap_normalizedInverse_unitNormal_direct
    (ε ρ : ℝ) (hε : 0 < ε) (hρ : 0 < ρ) (hρle : ρ ≤ 1/8)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hspeed : (1/2 : ℝ) ≤ ‖deriv γ t₀‖)
    (hsecond : ∀ t, ‖deriv (deriv γ) t‖ ≤ 2)
    (x a : ℝ) (hx : x ∈ costaGTBoundaryInterval) :
    let p : CostaGTPlane := (x,0)
    let hp : p ∈ costaGTOuterHalfSquare := ⟨hx,by norm_num⟩
    let E := costaGTPhysicalArticleMap_fderivEquiv ε hε ρ hρ hρle γ hγ t₀ c hspeed hsecond p hp
    let t := c.parameterChart.symm (ρ*x)
    let n := (‖deriv γ t‖⁻¹ : ℝ) • (Complex.I * deriv γ t)
    let k := ‖deriv γ t‖⁻¹ * deriv (c.parameterChart : ℝ → ℝ) t
    (ε*ρ) • E.symm (a • n) =
      (Real.pi*a*k) • (-deriv c.graphFunction (ρ*x),1+(deriv c.graphFunction (ρ*x))^2) := by
  intro p hp E t n k
  have hxabs : |x| ≤ 1/32 := abs_le.mpr hx
  have hxball : ρ*x ∈ closedBall 0 (1/32 : ℝ) := by
    have hh : |ρ*x| ≤ 1/32 := by
      rw [abs_mul,abs_of_pos hρ]
      calc
        ρ*|x| ≤ (1/8)*(1/32) := mul_le_mul hρle hxabs (by norm_num) (by norm_num)
        _ ≤ 1/32 := by norm_num
    simpa [Metric.mem_closedBall,Real.dist_eq] using hh
  have htarget := c.target_uniform_radius hxball
  have hcoords := c.graph_unit_rotated_tangent_coordinates γ hγ t₀
    (by linarith : 0 < ‖deriv γ t₀‖) (ρ*x) htarget
  change costaBoundaryProjectionVectorCoordinates γ t₀ n = k • (-deriv c.graphFunction (ρ*x),1) at hcoords
  rw [costaGTPhysicalArticleMap_normalizedInverse_formula_direct ε ρ hε hρ hρle γ hγ t₀ c hspeed hsecond p hp]
  rw [costaBoundaryProjectionVectorCoordinates_smul,hcoords]
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ext <;> simp [smul_eq_mul] <;> ring


end SteklovLean.Costa
