module

public import SteklovLean.Costa.BoundaryJetPullback
public import SteklovLean.Costa.SaddleArticleGraphSide

@[expose] public section

/-! Pull the actual weighted Costa source back through a shrunken, flattened
article graph chart onto the fixed GT half-square. The closed-domain and
open-domain mapping facts are supplied as the precise level-collar statements;
this adapter retains both the true closed lift and the true interior lift. -/

noncomputable section
namespace SteklovLean.Costa

open Set
open scoped ContDiff NNReal

theorem costaGTOuterHalfSquareInterior_closure :
    closure costaGTOuterHalfSquareInterior = costaGTOuterHalfSquare := by
  unfold costaGTOuterHalfSquareInterior costaGTOuterHalfSquare
  rw [interior_prod_eq, closure_prod_eq,
    closure_interior_Icc (by norm_num : (-(1 / 32 : ℝ)) ≠ (1 / 32 : ℝ)),
    closure_interior_Icc (by norm_num : (-(1 / 32 : ℝ)) ≠ (0 : ℝ))]

theorem costaGTOuterHalfSquare_convex : Convex ℝ costaGTOuterHalfSquare := by
  unfold costaGTOuterHalfSquare
  exact (convex_Icc _ _).prod (convex_Icc _ _)

theorem costaGTOuterHalfSquareInterior_nonempty :
    costaGTOuterHalfSquareInterior.Nonempty := by
  refine ⟨(0, -(1 / 64 : ℝ)), ?_⟩
  change (0, -(1 / 64 : ℝ)) ∈
    interior (Icc (-(1 / 32 : ℝ)) (1 / 32) ×ˢ Icc (-(1 / 32 : ℝ)) (0 : ℝ))
  rw [interior_prod_eq, interior_Icc, interior_Icc]
  norm_num

theorem costaGTOuterHalfSquare_uniqueDiffOn :
    UniqueDiffOn ℝ costaGTOuterHalfSquare :=
  uniqueDiffOn_convex costaGTOuterHalfSquare_convex
    costaGTOuterHalfSquareInterior_nonempty

/-- The actual one-sided solution jet on the closed reference square. Its
gradient and Hessian are the intrinsic within-derivatives on the closed set;
the interior identities below connect them to ambient derivatives. -/
structure CostaGTClosedOneSidedJets (solution : CostaGTPlane → ℝ) where
  gradient : CostaGTPlane → CostaGTPlane →L[ℝ] ℝ
  hessian : CostaGTPlane →
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ
  regular_interior : ContDiffOn ℝ 2 solution costaGTOuterHalfSquareInterior
  solution_continuous : ContinuousOn solution costaGTOuterHalfSquare
  gradient_continuous : ContinuousOn gradient costaGTOuterHalfSquare
  hessian_continuous : ContinuousOn hessian costaGTOuterHalfSquare
  gradient_eq_fderiv : ∀ z ∈ costaGTOuterHalfSquareInterior,
    gradient z = fderiv ℝ solution z
  hessian_eq_iteratedFDeriv : ∀ z ∈ costaGTOuterHalfSquareInterior,
    hessian z = iteratedFDeriv ℝ 2 solution z

def costaGTClosedSquareGradient (solution : CostaGTPlane → ℝ) :
    CostaGTPlane → CostaGTPlane →L[ℝ] ℝ :=
  fun z => fderivWithin ℝ solution costaGTOuterHalfSquare z

def costaGTClosedSquareHessian (solution : CostaGTPlane → ℝ) :
    CostaGTPlane → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ :=
  fun z => iteratedFDerivWithin ℝ (Nat.succ 1) solution costaGTOuterHalfSquare z

theorem costaGTClosedSquareGradient_continuous
    (solution : CostaGTPlane → ℝ)
    (hsolution : ContDiffOn ℝ 2 solution costaGTOuterHalfSquare) :
    ContinuousOn (costaGTClosedSquareGradient solution) costaGTOuterHalfSquare :=
  hsolution.continuousOn_fderivWithin costaGTOuterHalfSquare_uniqueDiffOn (by norm_num)

theorem costaGTClosedSquareHessian_continuous
    (solution : CostaGTPlane → ℝ)
    (hsolution : ContDiffOn ℝ 2 solution costaGTOuterHalfSquare) :
    ContinuousOn (costaGTClosedSquareHessian solution) costaGTOuterHalfSquare := by
  change ContinuousOn
    (fun z => iteratedFDerivWithin ℝ (Nat.succ 1) solution costaGTOuterHalfSquare z)
    costaGTOuterHalfSquare
  exact hsolution.continuousOn_iteratedFDerivWithin (by norm_num)
    costaGTOuterHalfSquare_uniqueDiffOn

noncomputable def costaGTClosedOneSidedJets_of_contDiffOn
    (solution : CostaGTPlane → ℝ)
    (hsolution : ContDiffOn ℝ 2 solution costaGTOuterHalfSquare) :
    CostaGTClosedOneSidedJets solution where
  gradient := costaGTClosedSquareGradient solution
  hessian := costaGTClosedSquareHessian solution
  regular_interior := by
    simpa only [costaGTOuterHalfSquareInterior] using hsolution.mono interior_subset
  solution_continuous := contDiffOn_zero.mp (hsolution.of_le (by norm_num))
  gradient_continuous := costaGTClosedSquareGradient_continuous solution hsolution
  hessian_continuous := costaGTClosedSquareHessian_continuous solution hsolution
  gradient_eq_fderiv := by
    intro z hz
    have hzOuter : z ∈ costaGTOuterHalfSquare := interior_subset hz
    have hAt : ContDiffAt ℝ 2 solution z :=
      (hsolution.mono interior_subset z hz).contDiffAt
        (isOpen_interior.mem_nhds hz)
    change fderivWithin ℝ solution costaGTOuterHalfSquare z = fderiv ℝ solution z
    exact fderivWithin_eq_fderiv
      (costaGTOuterHalfSquare_uniqueDiffOn z hzOuter)
      (hAt.differentiableAt (by norm_num))
  hessian_eq_iteratedFDeriv := by
    intro z hz
    have hzOuter : z ∈ costaGTOuterHalfSquare := interior_subset hz
    have hAt : ContDiffAt ℝ 2 solution z :=
      (hsolution.mono interior_subset z hz).contDiffAt
        (isOpen_interior.mem_nhds hz)
    exact iteratedFDerivWithin_eq_iteratedFDeriv
      costaGTOuterHalfSquare_uniqueDiffOn hAt hzOuter

/-- A scaled flattened-coordinate point, returned to the actual physical
article chart. -/
def costaGTPhysicalArticleMap
    (γ : ℝ → ℂ) (t₀ ε ρ : ℝ) (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (p : CostaGTPlane) : ℂ :=
  costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega
    (ρ * p.1, ρ * p.2 + c.graphFunction (ρ * p.1))

/-- The normalized actual Costa source in the fixed GT coordinates. -/
def costaActualGTWeightedSourceLocalSolution
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (γ : ℝ → ℂ) (t₀ ρ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀) : CostaGTPlane → ℝ :=
  fun p => ε⁻¹ * openLiftReading (costaPhysicalHoleClosedLift ε)
    (costaPhysicalHoleClosedReading ε)
    (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
    (costaGTPhysicalArticleMap γ t₀ ε ρ c p)

/-- Pull the actual derivative-compatible Costa source to a fixed GT
half-square. The two collar hypotheses distinguish the physical closed domain
from its open interior, so boundary values come from the actual weighted
source jets and no extension across the boundary is used. -/
theorem costaActualGTWeightedSource_contDiffOn
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (γ : ℝ → ℂ) (t₀ ρ δ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hρeq : ρ = 16 * δ)
    (hδsmall : δ ≤ 1 / 128)
    (hclosed : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε ≤ (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r ≤ c.graphFunction x))
    (hinterior : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε < (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r < c.graphFunction x)) :
    ContDiffOn ℝ 2
      (costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c)
      costaGTOuterHalfSquare := by
  let S : Set CostaGTPlane := costaGTOuterHalfSquareInterior
  let V : Set CostaGTPlane :=
    (fun p : CostaGTPlane => ρ * p.1) ⁻¹' c.parameterChart.target
  let A : CostaGTPlane → ℂ :=
    costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega
  let ψ : CostaGTPlane → ℂ := costaGTPhysicalArticleMap γ t₀ ε ρ c
  have houterClosed : IsClosed costaGTOuterHalfSquare :=
    isClosed_Icc.prod isClosed_Icc
  have hclosure : closure S ⊆ costaGTOuterHalfSquare := by
    exact closure_minimal (by
      intro p hp
      exact interior_subset hp) houterClosed
  have hρle : ρ ≤ 1 / 8 := by
    rw [hρeq]
    nlinarith [hδsmall]
  have hV : IsOpen V := by
    apply c.parameterChart.open_target.preimage
    fun_prop
  have hSV : closure S ⊆ V := by
    intro p hp
    have hpOuter := hclosure hp
    rcases hpOuter with ⟨hx, hy⟩
    have hxabs : |p.1| ≤ 1 / 32 := abs_le.mpr hx
    have hxscaled : |ρ * p.1| ≤ 1 / 32 := by
      rw [abs_mul, abs_of_pos hρ]
      calc
        ρ * |p.1| ≤ (1 / 8) * (1 / 32) :=
          mul_le_mul hρle hxabs (by norm_num) (by norm_num)
        _ ≤ 1 / 32 := by norm_num
    have hxTarget : ρ * p.1 ∈ Metric.closedBall 0 (1 / 32 : ℝ) := by
      simpa [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs] using hxscaled
    exact c.target_uniform_radius hxTarget
  have hA : ContDiff ℝ ∞ A := by
    let γ' := γ
    let v : ℝ := ‖deriv γ' t₀‖
    let u' : ℂ := v⁻¹ • deriv γ' t₀
    let n : ℂ := Complex.I * u'
    let K : CostaGTPlane →L[ℝ] ℂ :=
      (ε / Real.pi) • costaArticleGraphFrameLinearMap v u' n
    change ContDiff ℝ ∞
      ((fun _ : CostaGTPlane => omega + (ε / Real.pi) • γ' t₀) + fun p => K p)
    exact contDiff_const.add K.contDiff
  have hxi : ContDiffOn ℝ ∞ (fun p : CostaGTPlane => ρ * p.1) V := by
    fun_prop
  have hgraph : ContDiffOn ℝ ∞
      (fun p : CostaGTPlane => c.graphFunction (ρ * p.1)) V := by
    apply c.graph_smooth.comp hxi
    intro p hp
    exact hp
  have heta0 : ContDiffOn ℝ ∞ (fun p : CostaGTPlane => ρ * p.2) V := by
    fun_prop
  have heta : ContDiffOn ℝ ∞
      (fun p : CostaGTPlane => ρ * p.2 + c.graphFunction (ρ * p.1)) V :=
    heta0.add hgraph
  have hcoord : ContDiffOn ℝ ∞
      (fun p : CostaGTPlane => (ρ * p.1,
        ρ * p.2 + c.graphFunction (ρ * p.1))) V := hxi.prodMk heta
  have hψ : ContDiffOn ℝ 2 ψ V := by
    change ContDiffOn ℝ 2 (A ∘ fun p : CostaGTPlane =>
      (ρ * p.1, ρ * p.2 + c.graphFunction (ρ * p.1))) V
    exact ((contDiffOn_univ.mpr hA).of_le (by norm_num)).comp
      (hcoord.of_le (by norm_num))
      (by intro p hp; trivial)
  have hscaleBounds (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare) :
      ρ * p.1 ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) := by
    rcases hp with ⟨hx, hy⟩
    have hxabs : |p.1| ≤ 1 / 32 := abs_le.mpr hx
    have hxscaled : |ρ * p.1| ≤ 1 / 32 := by
      rw [abs_mul, abs_of_pos hρ]
      calc
        ρ * |p.1| ≤ (1 / 8) * (1 / 32) := by
          exact mul_le_mul hρle hxabs (by norm_num) (by norm_num)
        _ ≤ 1 / 32 := by norm_num
    exact abs_le.mp hxscaled
  have hstrip (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare) :
      |(ρ * p.2 + c.graphFunction (ρ * p.1)) -
        c.graphFunction (ρ * p.1)| ≤ δ := by
    rcases hp with ⟨hx, hy⟩
    have hyabs : |p.2| ≤ 1 / 32 :=
      abs_le.mpr ⟨hy.1, hy.2.trans (by norm_num)⟩
    rw [show (ρ * p.2 + c.graphFunction (ρ * p.1)) -
      c.graphFunction (ρ * p.1) = ρ * p.2 by ring, abs_mul, abs_of_pos hρ]
    rw [hρeq]
    calc
      16 * δ * |p.2| ≤ 16 * δ * (1 / 32) :=
        mul_le_mul_of_nonneg_left hyabs (by positivity)
      _ ≤ δ := by nlinarith
  have hψT : MapsTo ψ (closure S) (costaPhysicalHoleClosedLift ε) := by
    intro p hp
    have hpOuter := hclosure hp
    have hx := hscaleBounds p hpOuter
    have hr := hstrip p hpOuter
    have hbelow : ρ * p.2 + c.graphFunction (ρ * p.1) ≤
        c.graphFunction (ρ * p.1) := by
      rcases hpOuter with ⟨_, hy⟩
      have hy0 : p.2 ≤ 0 := hy.2
      nlinarith [hρ]
    have hlevel := (hclosed (ρ * p.1) hx _ hr).2 hbelow
    change (costaInvariantTorusSaddleScale ∘ costaTorusProjection) (ψ p) ≥ ε
    exact hlevel
  have hψU : MapsTo ψ S (costaPhysicalHoleInteriorLift ε) := by
    intro p hp
    change p ∈ interior costaGTOuterHalfSquare at hp
    have hpOuter : p ∈ costaGTOuterHalfSquare := interior_subset hp
    have hx := hscaleBounds p hpOuter
    have hr := hstrip p hpOuter
    have hyInterior : p.2 < 0 := by
      have hp' : p ∈ interior (Icc (-(1 / 32 : ℝ)) (1 / 32) ×ˢ
          Icc (-(1 / 32 : ℝ)) (0 : ℝ)) := by
        simpa [costaGTOuterHalfSquare] using hp
      rw [interior_prod_eq, interior_Icc, interior_Icc] at hp'
      exact hp'.2.2
    have hbelow : ρ * p.2 + c.graphFunction (ρ * p.1) <
        c.graphFunction (ρ * p.1) := by nlinarith [hρ, hyInterior]
    have hlevel := (hinterior (ρ * p.1) hx _ hr).2 hbelow
    have hO : IsOpen {q : CostaParameterTorus |
        ε < costaInvariantTorusSaddleScale q} :=
      isOpen_lt continuous_const costaInvariantTorusSaddleScale_continuous
    have hOD : {q : CostaParameterTorus |
        ε < costaInvariantTorusSaddleScale q} ⊆ costaPhysicalHoleDomain ε := by
      intro q hq
      change ε < costaInvariantTorusSaddleScale q at hq
      exact hq.le
    have hinside : costaTorusProjection (ψ p) ∈
        interior (costaPhysicalHoleDomain ε) := by
      apply hO.subset_interior_iff.mpr hOD
      exact hlevel
    change costaTorusProjection (ψ p) ∈ interior (costaPhysicalHoleDomain ε)
    exact hinside
  have houterConvex : Convex ℝ costaGTOuterHalfSquare := by
    unfold costaGTOuterHalfSquare
    exact (convex_Icc _ _).prod (convex_Icc _ _)
  have hconv : Convex ℝ S := houterConvex.interior
  have hne : S.Nonempty := by
    refine ⟨(0, -(1 / 64 : ℝ)), ?_⟩
    change (0, -(1 / 64 : ℝ)) ∈
      interior (Icc (-(1 / 32 : ℝ)) (1 / 32) ×ˢ Icc (-(1 / 32 : ℝ)) (0 : ℝ))
    rw [interior_prod_eq, interior_Icc, interior_Icc]
    norm_num
  let f := localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1
  let read := openLiftReading (costaPhysicalHoleClosedLift ε)
    (costaPhysicalHoleClosedReading ε) f
  have hread := costaPhysicalHoleWeightedSource_contDiffOn_coordinate_closure
    hHM ε hε α u S V isOpen_interior hconv hne hV hSV ψ hψ hψT hψU
  have hconst : ContDiffOn ℝ 2 (fun _ : CostaGTPlane => ε⁻¹) (closure S) :=
    contDiffOn_const
  have hscaled : ContDiffOn ℝ 2 (fun p : CostaGTPlane => ε⁻¹ * read (ψ p))
      (closure S) := by
    simpa only [Function.comp_apply, f, read] using hconst.mul hread
  rw [← costaGTOuterHalfSquareInterior_closure]
  change ContDiffOn ℝ 2 (fun p : CostaGTPlane => ε⁻¹ * read (ψ p)) (closure S)
  exact hscaled


end SteklovLean.Costa


