module

public import SteklovLean.Costa.ActualGTInteriorSchauderInstantiation
public import SteklovLean.Costa.ActualGTReconstructedHessianBoundaryBall

@[expose] public section

/-! Uniform local Holder control for the actual physical Hessian on balls
whose radii scale with the true article weight. -/

noncomputable section
set_option maxHeartbeats 4000000
namespace SteklovLean.Costa

open Set Metric
open scoped NNReal Topology

theorem costaActualGTInterior_iteratedFDeriv_two_affine_smul_on
    {s : Set ℂ} (hs : IsOpen s) (f : ℂ → ℝ)
    (hf : ContDiffOn ℝ 2 f s) (a : ℂ) (c : ℝ) (y : ℂ)
    (hy : a + c • y ∈ s) :
    iteratedFDeriv ℝ 2 (fun z : ℂ => f (a + c • z)) y =
      c ^ 2 • iteratedFDeriv ℝ 2 f (a + c • y) := by
  let s' : Set ℂ := {z | a + z ∈ s}
  let g : ℂ → ℝ := fun z => f (a + z)
  have hs' : IsOpen s' := by
    dsimp [s']
    exact hs.preimage (continuous_const.add continuous_id)
  have hg : ContDiffOn ℝ 2 g s' := by
    dsimp [g, s']
    apply hf.comp (contDiff_const.add contDiff_id).contDiffOn
    intro z hz
    exact hz
  let A : ℂ →L[ℝ] ℂ := c • ContinuousLinearMap.id ℝ ℂ
  let t : Set ℂ := A ⁻¹' s'
  have ht : IsOpen t := hs'.preimage A.continuous
  have hy' : y ∈ t := by
    change a + A y ∈ s
    simpa [A] using hy
  have hgAt : ContDiffAt ℝ 2 g (A y) :=
    (hg (A y) hy').contDiffAt (hs'.mem_nhds hy')
  have hcompAt : ContDiffAt ℝ 2 (g ∘ A) y :=
    hgAt.comp y A.contDiff.contDiffAt
  have hcomp : iteratedFDeriv ℝ 2 (g ∘ A) y =
      (iteratedFDeriv ℝ 2 g (A y)).compContinuousLinearMap (fun _ => A) := by
    calc
      _ = iteratedFDerivWithin ℝ 2 (g ∘ A) t y :=
        (iteratedFDerivWithin_eq_iteratedFDeriv ht.uniqueDiffOn hcompAt hy').symm
      _ = (iteratedFDerivWithin ℝ 2 g s' (A y)).compContinuousLinearMap
          (fun _ => A) :=
        A.iteratedFDerivWithin_comp_right hg hs'.uniqueDiffOn ht.uniqueDiffOn hy'
          (i := 2) (by norm_num)
      _ = (iteratedFDeriv ℝ 2 g (A y)).compContinuousLinearMap (fun _ => A) := by
        rw [iteratedFDerivWithin_eq_iteratedFDeriv hs'.uniqueDiffOn hgAt hy']
  have hshift (x : ℂ) : iteratedFDeriv ℝ 2 g x =
      iteratedFDeriv ℝ 2 f (a + x) := by
    dsimp [g]
    rw [iteratedFDeriv_comp_add_left]
  have hlinear (D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℂ) ℝ) :
      D.compContinuousLinearMap (fun _ => A) = c ^ 2 • D := by
    ext m
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have hargs : (fun i : Fin 2 => A (m i)) = fun i => c • m i := by
      funext i
      simp [A]
    rw [hargs, D.map_smul_univ]
    simp
  have hread : g ∘ A = fun z : ℂ => f (a + c • z) := by
    funext z
    simp [g, A]
  rw [← hread, hcomp, hshift, hlinear]
  have hpoint : A y = c • y := by simp [A]
  rw [hpoint]

/-- Exact second-derivative identity for the center-weight-normalized
interior chart solution. It identifies the normalized Euclidean Hessian with
the actual weighted-source physical Hessian on the quotient carrier. -/
theorem costaActualGTInteriorChart_normalized_hessian_formula_of_weight_ratio
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hε : 0 < ε) (hεscale : ε < costaArticleScaleRadius hHM)
    (hερ : ε < costaWeightedSourceValueHolderRadius hHM)
    (α : ℝ≥0) (hα : α ≤ 1)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleCarrier ε)
    (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hweightRatio : (1 + η) * ε ≤ costaPhysicalHoleWeight hHM ε q)
    (chart : Metric.ball (0 : ℂ) 1 → Metric.ball q
      (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
        costaPhysicalHoleWeight hHM ε q))
    (hchartFormula : ∀ y,
      ((chart y).val : CostaParameterTorus) = costaTorusProjection
        (Quotient.out q.val +
          (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
            costaPhysicalHoleWeight hHM ε q) • (y : ℂ))) :
    ∀ y : Metric.ball (0 : ℂ) 1, ∀ v v' : ℂ,
      iteratedFDeriv ℝ 2
          (fun z : ℂ => (costaPhysicalHoleWeight hHM ε q)⁻¹ *
            openLiftReading (costaPhysicalHoleInteriorLift ε)
              (costaPhysicalHoleInteriorReading ε)
              (localWeightedHolderScalarMultiplier
                (costaPhysicalHoleWeight hHM ε) u.val.1)
              (Quotient.out q.val +
                (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
                  costaPhysicalHoleWeight hHM ε q) • z))
          (y : ℂ) ![v, v'] =
        (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η ^ 2 *
          costaPhysicalHoleWeight hHM ε q) *
          costaActualGTPhysicalHessianCarrierField hHM ε hε α u
            (chart y).val v v' := by
  let w := costaPhysicalHoleWeight hHM ε
  let δ := costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η
  let r := δ * w q
  let z₀ := Quotient.out q.val
  let S := costaPhysicalHoleInteriorLift ε
  let π := costaPhysicalHoleInteriorReading ε
  let f := openLiftReading S π (localWeightedHolderScalarMultiplier w u.val.1)
  let H := costaActualGTPhysicalHessianCarrierField hHM ε hε α u
  let g : ℂ → ℝ := fun z => (w q)⁻¹ * f (z₀ + r • z)
  have hwq : 0 < w q := costaPhysicalHoleWeight_pos hHM ε hε q
  have hf : ContDiffOn ℝ 2 f S := by
    dsimp [f, S, π, w]
    exact costaPhysicalHoleWeightedSource_contDiffOn hHM ε hε α u
  intro y v v'
  have hyLift : z₀ + r • (y : ℂ) ∈ S := by
    change costaTorusProjection (z₀ + r • (y : ℂ)) ∈
      interior (costaPhysicalHoleDomain ε)
    rw [← hchartFormula y]
    exact (costaWeightedHoleJacobi_unit_scale_holder_bound_of_weight_ratio
      hHM ε hε hεscale hερ α hα u q (chart y).val (chart y).val
      η hη hη1 hweightRatio
      (by simpa only [Metric.mem_ball] using (chart y).property)
      (by simpa only [Metric.mem_ball] using (chart y).property)).1
  have hread : (chart y).val = π ⟨z₀ + r • (y : ℂ), hyLift⟩ := by
    apply Subtype.ext
    change (chart y).val.val = costaTorusProjection (z₀ + r • (y : ℂ))
    exact hchartFormula y
  have hderiv := weightedOpenC2Graph_second_fderiv α w
    (costaPhysicalHoleWeight_pos hHM ε hε) S
    (costaPhysicalHoleInteriorLift_isOpen ε) π u
    ⟨z₀ + r • (y : ℂ), hyLift⟩
  have hderiv' : fderiv ℝ (fderiv ℝ f) (z₀ + r • (y : ℂ)) = H (chart y).val := by
    simpa [f, H, S, π, w, costaActualGTPhysicalHessianCarrierField, hread] using hderiv
  have hfAt : ContDiffAt ℝ 2 f (z₀ + r • (y : ℂ)) :=
    (hf _ hyLift).contDiffAt
      (costaPhysicalHoleInteriorLift_isOpen ε |>.mem_nhds hyLift)
  have hsourceSlice := hessian_slice_eq_iteratedFDeriv_two hfAt v v'
  have hfderiv : DifferentiableAt ℝ (fun z : ℂ => fderiv ℝ f z)
      (z₀ + r • (y : ℂ)) := by
    exact (hfAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsliceEval :
      fderiv ℝ (fun z : ℂ => fderiv ℝ f z v') (z₀ + r • (y : ℂ)) v =
        (fderiv ℝ (fderiv ℝ f) (z₀ + r • (y : ℂ))) v v' := by
    have hclm := fderiv_clm_apply hfderiv (differentiableAt_const v')
    have hEval := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) hclm
    simpa using hEval
  have hsourceHessian :
      iteratedFDeriv ℝ 2 f (z₀ + r • (y : ℂ)) ![v, v'] = H (chart y).val v v' := by
    calc
      _ = fderiv ℝ (fun z : ℂ => fderiv ℝ f z v')
            (z₀ + r • (y : ℂ)) v := hsourceSlice.symm
      _ = (fderiv ℝ (fderiv ℝ f) (z₀ + r • (y : ℂ))) v v' := hsliceEval
      _ = H (chart y).val v v' := by
        simpa using congrArg
          (fun L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ => L v v') hderiv'
  have haffine := costaActualGTInterior_iteratedFDeriv_two_affine_smul_on
    (s := S) (costaPhysicalHoleInteriorLift_isOpen ε) f
    (by dsimp [f, S, π, w]; exact costaPhysicalHoleWeightedSource_contDiffOn hHM ε hε α u)
    z₀ r (y : ℂ) hyLift
  have hscaleAt : ContDiffAt ℝ 2 (fun z : ℂ => f (z₀ + r • z)) (y : ℂ) := by
    exact (hfAt.comp (y : ℂ)
      ((contDiff_const.add (r • ContinuousLinearMap.id ℝ ℂ).contDiff).contDiffAt))
  have hsmul := iteratedFDeriv_const_smul_apply'
    (𝕜 := ℝ) (i := 2) (a := (w q)⁻¹) hscaleAt
  have hpoint := congrArg (fun D : ContinuousMultilinearMap ℝ
    (fun _ : Fin 2 => ℂ) ℝ => D ![v, v']) hsmul
  calc
    iteratedFDeriv ℝ 2 g (y : ℂ) ![v, v'] =
        (w q)⁻¹ * iteratedFDeriv ℝ 2 (fun z : ℂ => f (z₀ + r • z))
          (y : ℂ) ![v, v'] := by
      simpa [g, smul_eq_mul] using hpoint
    _ = (w q)⁻¹ * (r ^ 2 *
          iteratedFDeriv ℝ 2 f (z₀ + r • (y : ℂ)) ![v, v']) := by
      congr 1
      simpa only [smul_apply, smul_eq_mul] using congrArg
        (fun D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℂ) ℝ => D ![v, v']) haffine
    _ = (δ ^ 2 * w q) * H (chart y).val v v' := by
      rw [hsourceHessian]
      dsimp [r]
      field_simp [hwq.ne']

/-- The exact similarity chart has a reciprocal-Lipschitz inverse from the
physical half-radius ball into the normalized half disk. This geometric
adapter is separated from the Schauder data so the source-independent chart
argument can be checked without unfolding the PDE estimate. -/
theorem costaActualGTInteriorChart_inverse_halfball_lipschitz
    (q : CostaPhysicalHoleCarrier ε) (scale : ℝ) (hscale : 0 < scale)
    (chart : Metric.ball (0 : ℂ) 1 → Metric.ball q scale)
    (hchartSurj : Function.Surjective chart)
    (hchartDistance : ∀ y z, dist (chart y) (chart z) = scale * dist y z)
    (hcenter : chart (0 : Metric.ball (0 : ℂ) 1) =
      ⟨q, Metric.mem_ball_self hscale⟩) :
    let U := Metric.ball (0 : ℂ) 1
    let Uhalf := Metric.ball (0 : ℂ) (1 / 2 : ℝ)
    let P := Metric.ball q (scale / 2)
    ∃ inverse : P → Uhalf,
      (∀ p, chart (⟨(inverse p : ℂ), by
        have hy : dist (inverse p : ℂ) 0 < (1 / 2 : ℝ) := (inverse p).property
        exact lt_trans hy (by norm_num)⟩ : U) =
          ⟨p, by
            have hp : dist (p : CostaPhysicalHoleCarrier ε) q < scale / 2 := p.property
            have hh : scale / 2 < scale := by nlinarith [hscale]
            exact lt_trans hp hh⟩) ∧
      LipschitzWith (Real.toNNReal (scale⁻¹)) inverse := by
  let U : Set ℂ := Metric.ball (0 : ℂ) 1
  let Uhalf : Set ℂ := Metric.ball (0 : ℂ) (1 / 2 : ℝ)
  let P : Set (CostaPhysicalHoleCarrier ε) := Metric.ball q (scale / 2)
  let B : Set (CostaPhysicalHoleCarrier ε) := Metric.ball q scale
  let toUnit : Uhalf → U := fun y => ⟨y, by
    have hy : dist (y : ℂ) 0 < (1 / 2 : ℝ) := by
      simpa [Uhalf, Metric.mem_ball] using y.property
    exact lt_trans hy (by norm_num)⟩
  let toOuter : P → B := fun p => ⟨p, by
    have hp : dist (p : CostaPhysicalHoleCarrier ε) q < scale / 2 := p.property
    exact lt_trans hp (by nlinarith [hscale])⟩
  have hInvUnit (p : P) :
      ((Function.invFun chart (toOuter p) : U) : ℂ) ∈ Uhalf := by
    have happly : chart (Function.invFun chart (toOuter p)) = toOuter p :=
      Function.invFun_eq (hchartSurj (toOuter p))
    have hd := hchartDistance (Function.invFun chart (toOuter p)) 0
    rw [happly, hcenter] at hd
    have hp : dist (toOuter p : CostaPhysicalHoleCarrier ε) q < scale / 2 := by
      change dist (p : CostaPhysicalHoleCarrier ε) q < scale / 2
      exact p.property
    have hdist : dist (toOuter p : CostaPhysicalHoleCarrier ε) q =
        scale * dist ((Function.invFun chart (toOuter p) : U) : ℂ) 0 := by
      simpa [Subtype.dist_eq] using hd
    have hy : dist ((Function.invFun chart (toOuter p) : U) : ℂ) 0 < 1 / 2 := by
      nlinarith only [hdist, hp, hscale]
    simpa [Uhalf, Metric.mem_ball] using hy
  let inverse : P → Uhalf := fun p =>
    ⟨((Function.invFun chart (toOuter p) : U) : ℂ), hInvUnit p⟩
  have hInvChart (p : P) : chart (toUnit (inverse p)) = toOuter p := by
    change chart (Function.invFun chart (toOuter p)) = toOuter p
    exact Function.invFun_eq (hchartSurj (toOuter p))
  have hInvLip : LipschitzWith (Real.toNNReal (scale⁻¹)) inverse := by
    apply LipschitzWith.of_dist_le_mul
    intro p t
    have hd := hchartDistance (toUnit (inverse p)) (toUnit (inverse t))
    rw [hInvChart p, hInvChart t] at hd
    have hd' : dist p t = scale * dist (inverse p) (inverse t) := by
      calc
        dist p t = dist (toOuter p) (toOuter t) := by
          simp [toOuter, Subtype.dist_eq]
        _ = scale * dist (toUnit (inverse p)) (toUnit (inverse t)) := hd
        _ = scale * dist (inverse p) (inverse t) := by rfl
    have hcoeff : (Real.toNNReal (scale⁻¹) : ℝ) = scale⁻¹ :=
      Real.coe_toNNReal _ (inv_nonneg.mpr hscale.le)
    rw [hcoeff]
    have hdi : dist (inverse p) (inverse t) = dist p t / scale := by
      rw [hd']
      field_simp [hscale.ne']
    rw [hdi, div_eq_mul_inv]
    exact le_of_eq (mul_comm (dist p t) (scale⁻¹))
  refine ⟨inverse, ?_, hInvLip⟩
  intro p
  exact hInvChart p

/-- Holder transfer for an operator-valued Hessian along the inverse of the
exact interior similarity chart. The analytic input is only the disk Holder
bound and the proved pointwise field identity; the scale factors are retained
explicitly. -/
theorem costaActualGTInteriorChart_transfer_hessian_holderOnWith
    (q : CostaPhysicalHoleCarrier ε) (scale : ℝ)
    (α K Cpost : ℝ≥0)
    (inverse : Metric.ball q (scale / 2) → Metric.ball (0 : ℂ) (1 / 2 : ℝ))
    (hInvLip : LipschitzWith (Real.toNNReal (scale⁻¹)) inverse)
    (D : Metric.ball (0 : ℂ) (1 / 2 : ℝ) →
      ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℂ) ℝ)
    (H : CostaPhysicalHoleCarrier ε → ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
    (post : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℂ) ℝ →
      ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
    (hD : HolderWith K α D)
    (hPostLip : LipschitzWith Cpost post)
    (hField : ∀ p, post (D (inverse p)) = H p) :
    HolderOnWith
      (Cpost * (K * (Real.toNNReal (scale⁻¹)) ^ (α : ℝ))) α H
      (Metric.ball q (scale / 2)) := by
  let P := Metric.ball q (scale / 2)
  let L := Real.toNNReal (scale⁻¹)
  change HolderOnWith (Cpost * (K * L ^ (α : ℝ))) α H P
  have hDinv : HolderWith (K * L ^ (α : ℝ)) α (D ∘ inverse) := by
    simpa [L, Function.comp_def] using
      (hD.holderOnWith Set.univ).comp_holderWith hInvLip.holderWith
        (fun _ => Set.mem_univ _)
  have hComposed : HolderWith (Cpost * (K * L ^ (α : ℝ))) α
      (fun p : P => H p) := by
    have hPost := (hPostLip.holderWith.holderOnWith Set.univ).comp_holderWith
      hDinv (fun _ => Set.mem_univ _)
    have hEq : post ∘ (D ∘ inverse) = fun p : P => H p := by
      funext p
      exact hField p
    rw [hEq] at hPost
    simpa [Function.comp_def] using hPost
  intro p hp t ht
  simpa only [edist_dist, Subtype.dist_eq] using
    hComposed ⟨p, hp⟩ ⟨t, ht⟩

/-- Convert a normalized bilinear Hessian into the physical operator-valued
Hessian by exact scalar rescaling and operator-norm-preserving currying. -/
noncomputable def costaActualGTInteriorChartHessianPost (factor : ℝ)
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℂ) ℝ) :
    ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  factor⁻¹ • costaGTFin2HessianCurry D

theorem costaActualGTInteriorChartHessianPost_lipschitz (factor : ℝ) :
    LipschitzWith (Real.toNNReal ‖factor⁻¹‖)
      (costaActualGTInteriorChartHessianPost factor) := by
  apply LipschitzWith.of_dist_le_mul
  intro D E
  have hsub : costaActualGTInteriorChartHessianPost factor D -
      costaActualGTInteriorChartHessianPost factor E =
      costaActualGTInteriorChartHessianPost factor (D - E) := by
    apply ContinuousLinearMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro y
    simp only [costaActualGTInteriorChartHessianPost,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      costaGTFin2HessianCurry_apply]
    ring
  have hnorm (D E : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℂ) ℝ) :
      ‖costaActualGTInteriorChartHessianPost factor (D - E)‖ ≤
        ‖factor⁻¹‖ * ‖D - E‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro y
    simp only [costaActualGTInteriorChartHessianPost,
      ContinuousLinearMap.smul_apply, costaGTFin2HessianCurry_apply]
    have hmult : ‖(D - E) ![x, y]‖ ≤ ‖D - E‖ * ‖x‖ * ‖y‖ := by
      simpa [Fin.prod_univ_two, mul_assoc] using
        (ContinuousMultilinearMap.le_opNorm (D - E) ![x, y])
    calc
      ‖factor⁻¹ • (D - E) ![x, y]‖ =
          ‖factor⁻¹‖ * ‖(D - E) ![x, y]‖ := norm_smul _ _
      _ ≤ ‖factor⁻¹‖ * (‖D - E‖ * ‖x‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left hmult (norm_nonneg _)
      _ = (‖factor⁻¹‖ * ‖D - E‖ * ‖x‖) * ‖y‖ := by ring
  rw [dist_eq_norm, dist_eq_norm, hsub]
  have hcoeff : (Real.toNNReal ‖factor⁻¹‖ : ℝ) = ‖factor⁻¹‖ :=
    Real.coe_toNNReal _ (norm_nonneg _)
  rw [hcoeff]
  exact hnorm D E

/-- The normalized half disk sits inside the unit disk by the canonical
inclusion used by the interior GT estimate. -/
def costaActualGTInteriorHalfDiskToUnit
    (y : Metric.ball (0 : ℂ) (1 / 2 : ℝ)) : Metric.ball (0 : ℂ) 1 :=
  ⟨y, by
      have hy : dist (y : ℂ) 0 < (1 / 2 : ℝ) := by
        simpa only [Metric.mem_ball] using y.property
      have hhalf : (1 / 2 : ℝ) < 1 := by norm_num
      exact lt_trans hy hhalf⟩


/-- The GT-normalized Holder Hessian transfers to the physical carrier once
the exact pointwise Hessian formula and similarity chart are supplied. The
chart inverse, both scale losses, and the norm of the scalar reconstruction
map remain explicit. -/
theorem costaActualGTInteriorChart_physical_hessian_holderOnWith_of_formula
    (q : CostaPhysicalHoleCarrier ε) (scale factor : ℝ)
    (hscale : 0 < scale) (hfactor : 0 < factor)
    (α K : ℝ≥0)
    (chart : Metric.ball (0 : ℂ) 1 → Metric.ball q scale)
    (hchartSurj : Function.Surjective chart)
    (hchartDistance : ∀ y z, dist (chart y) (chart z) = scale * dist y z)
    (hcenter : chart (0 : Metric.ball (0 : ℂ) 1) =
      ⟨q, Metric.mem_ball_self hscale⟩)
    (D : Metric.ball (0 : ℂ) (1 / 2 : ℝ) →
      ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℂ) ℝ)
    (H : CostaPhysicalHoleCarrier ε → ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
    (hD : HolderWith K α D)
    (hformula : ∀ y v v',
      D y ![v, v'] = factor *
        H (chart (costaActualGTInteriorHalfDiskToUnit y)).val v v') :
    HolderOnWith
      (Real.toNNReal ‖factor⁻¹‖ *
        (K * (Real.toNNReal (scale⁻¹)) ^ (α : ℝ))) α H
      (Metric.ball q (scale / 2)) := by
  obtain ⟨inverse, hInvChart, hInvLip⟩ :=
    costaActualGTInteriorChart_inverse_halfball_lipschitz
      q scale hscale chart hchartSurj hchartDistance hcenter
  let post := costaActualGTInteriorChartHessianPost factor
  have hPostLip : LipschitzWith (Real.toNNReal ‖factor⁻¹‖) post :=
    costaActualGTInteriorChartHessianPost_lipschitz factor
  have hField : ∀ p : Metric.ball q (scale / 2),
      post (D (inverse p)) = H p := by
    intro p
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro v'
    have hchartValue :
        (chart (costaActualGTInteriorHalfDiskToUnit (inverse p))).val = p := by
      simpa [costaActualGTInteriorHalfDiskToUnit] using
        congrArg Subtype.val (hInvChart p)
    change factor⁻¹ *
        costaGTFin2HessianCurry (D (inverse p)) v v' = H p v v'
    rw [costaGTFin2HessianCurry_apply, hformula (inverse p) v v',
      hchartValue]
    simp [hfactor.ne']
  exact costaActualGTInteriorChart_transfer_hessian_holderOnWith
    q scale α K (Real.toNNReal ‖factor⁻¹‖) inverse hInvLip D H post
    hD hPostLip hField

/-- The normalized interior-GT Hessian bound for an actual weighted Costa
source transfers to its single physical-carrier Hessian field on the physical
half-radius ball. The actual chart, source lift, article weight, and both
similarity scale losses are retained. -/
theorem costaActualGTInteriorChart_actual_source_hessian_holderOnWith
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε < costaArticleScaleRadius hHM)
    (hερ : ε < costaWeightedSourceValueHolderRadius hHM)
    (α : ℝ≥0) (hα : α ≤ 1)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleCarrier ε)
    (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hweightRatio : (1 + η) * ε ≤ costaPhysicalHoleWeight hHM ε q)
    (K : ℝ≥0)
    (chart : Metric.ball (0 : ℂ) 1 → Metric.ball q
      (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
        costaPhysicalHoleWeight hHM ε q))
    (hchartSurj : Function.Surjective chart)
    (hchartDistance : ∀ y z, dist (chart y) (chart z) =
      (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
        costaPhysicalHoleWeight hHM ε q) * dist y z)
    (hchartFormula : ∀ y,
      ((chart y).val : CostaParameterTorus) = costaTorusProjection
        (Quotient.out q.val +
          (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
            costaPhysicalHoleWeight hHM ε q) • (y : ℂ)))
    (hD : HolderWith K α
      (fun y : Metric.ball (0 : ℂ) (1 / 2 : ℝ) =>
        iteratedFDeriv ℝ 2
          (fun z : ℂ => (costaPhysicalHoleWeight hHM ε q)⁻¹ *
            openLiftReading (costaPhysicalHoleInteriorLift ε)
              (costaPhysicalHoleInteriorReading ε)
              (localWeightedHolderScalarMultiplier
                (costaPhysicalHoleWeight hHM ε) u.val.1)
              (Quotient.out q.val +
                (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
                  costaPhysicalHoleWeight hHM ε q) • z))
          (y : ℂ))) :
    HolderOnWith
      (Real.toNNReal ‖(costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η ^ 2 *
          costaPhysicalHoleWeight hHM ε q)⁻¹‖ *
        (K * (Real.toNNReal
          ((costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
            costaPhysicalHoleWeight hHM ε q)⁻¹)) ^ (α : ℝ))) α
      (costaActualGTPhysicalHessianCarrierField hHM ε hε α u)
      (Metric.ball q
        ((costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
          costaPhysicalHoleWeight hHM ε q) / 2)) := by
  let δ := costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η
  let w := costaPhysicalHoleWeight hHM ε
  let scale := δ * w q
  let factor := δ ^ 2 * w q
  let g : ℂ → ℝ := fun z => (w q)⁻¹ *
    openLiftReading (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε)
      (localWeightedHolderScalarMultiplier w u.val.1)
      (Quotient.out q.val + scale • z)
  let D : Metric.ball (0 : ℂ) (1 / 2 : ℝ) →
      ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℂ) ℝ :=
    fun y => iteratedFDeriv ℝ 2 g (y : ℂ)
  let H := costaActualGTPhysicalHessianCarrierField hHM ε hε α u
  have hδ : 0 < δ := by
    have hden : 0 < 1 + η := by linarith
    have hS : 0 < costaActualGTInteriorWeightBallScale hHM := by
      dsimp [costaActualGTInteriorWeightBallScale]
      positivity [costaArticleScaleRadius_pos hHM]
    have hfrac : 0 < η / (1 + η) := div_pos hη hden
    dsimp [δ, costaActualGTInteriorJacobiBallScaleOfWeightRatio]
    apply lt_min
    · exact mul_pos (mul_pos (by norm_num) hS) hfrac
    · positivity
  have hwq : 0 < w q := costaPhysicalHoleWeight_pos hHM ε hε q
  have hscale : 0 < scale := mul_pos hδ hwq
  have hfactor : 0 < factor := mul_pos (sq_pos_of_pos hδ) hwq
  have hcenter : chart (0 : Metric.ball (0 : ℂ) 1) =
      ⟨q, Metric.mem_ball_self hscale⟩ := by
    apply Subtype.ext
    apply Subtype.ext
    rw [hchartFormula 0]
    change costaTorusProjection
        (Quotient.out q.val +
          (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
            costaPhysicalHoleWeight hHM ε q) • (0 : ℂ)) = q.val
    rw [smul_zero, add_zero]
    exact Quotient.out_eq q.val
  have hnormalized :=
    costaActualGTInteriorChart_normalized_hessian_formula_of_weight_ratio
      hHM ε hε hεscale hερ α hα u q η hη hη1 hweightRatio chart hchartFormula
  have hformula : ∀ y v v',
      D y ![v, v'] = factor *
        H (chart (costaActualGTInteriorHalfDiskToUnit y)).val v v' := by
    intro y v v'
    simpa [D, H, g, factor, scale, w, δ,
      costaActualGTInteriorHalfDiskToUnit] using
      hnormalized (costaActualGTInteriorHalfDiskToUnit y) v v'
  simpa [H, factor, scale, w, δ] using
    (costaActualGTInteriorChart_physical_hessian_holderOnWith_of_formula
      q scale factor hscale hfactor α K chart hchartSurj
      (by simpa [scale, w, δ] using hchartDistance) hcenter D H hD hformula)

/-- The full actual interior Schauder conclusion supplies the normalized
Hessian Holder input needed by the physical-carrier transfer. This adapter
keeps the actual normalized source and the chart's quotient-lift formula in
the conclusion, so no independent Holder hypothesis on that Hessian is
needed. -/
theorem costaActualGTInteriorChart_actual_source_hessian_holderOnWith_of_schauderConclusion
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε < costaArticleScaleRadius hHM)
    (hερ : ε < costaWeightedSourceValueHolderRadius hHM)
    (α : ℝ≥0) (hα : α ≤ 1)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleCarrier ε)
    (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hweightRatio : (1 + η) * ε ≤ costaPhysicalHoleWeight hHM ε q)
    (C uSup sourceSup sourceHolder : ℝ≥0)
    (chart : Metric.ball (0 : ℂ) 1 → Metric.ball q
      (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
        costaPhysicalHoleWeight hHM ε q))
    (hchartSurj : Function.Surjective chart)
    (hchartDistance : ∀ y z, dist (chart y) (chart z) =
      (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
        costaPhysicalHoleWeight hHM ε q) * dist y z)
    (hchartFormula : ∀ y,
      ((chart y).val : CostaParameterTorus) = costaTorusProjection
        (Quotient.out q.val +
          (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
            costaPhysicalHoleWeight hHM ε q) • (y : ℂ)))
    (hConclusion : costaGTInteriorSchauderConclusion α C uSup sourceSup
      sourceHolder (fun z : ℂ => (costaPhysicalHoleWeight hHM ε q)⁻¹ *
        openLiftReading (costaPhysicalHoleInteriorLift ε)
          (costaPhysicalHoleInteriorReading ε)
          (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
            u.val.1)
          (Quotient.out q.val +
            (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
              costaPhysicalHoleWeight hHM ε q) • z))) :
    HolderOnWith
      (Real.toNNReal ‖(costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η ^ 2 *
          costaPhysicalHoleWeight hHM ε q)⁻¹‖ *
        (C * (uSup + sourceSup + sourceHolder) * (Real.toNNReal
          ((costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
            costaPhysicalHoleWeight hHM ε q)⁻¹)) ^ (α : ℝ))) α
      (costaActualGTPhysicalHessianCarrierField hHM ε hε α u)
      (Metric.ball q
        ((costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
          costaPhysicalHoleWeight hHM ε q) / 2)) := by
  have hD : HolderWith (C * (uSup + sourceSup + sourceHolder)) α
      (fun y : Metric.ball (0 : ℂ) (1 / 2 : ℝ) =>
        iteratedFDeriv ℝ 2
          (fun z : ℂ => (costaPhysicalHoleWeight hHM ε q)⁻¹ *
            openLiftReading (costaPhysicalHoleInteriorLift ε)
              (costaPhysicalHoleInteriorReading ε)
              (localWeightedHolderScalarMultiplier
                (costaPhysicalHoleWeight hHM ε) u.val.1)
              (Quotient.out q.val +
                (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
                  costaPhysicalHoleWeight hHM ε q) • z))
          (y : ℂ)) := by
    change _ ∧ HolderWith (C * (uSup + sourceSup + sourceHolder)) α _ at hConclusion
    exact hConclusion.2
  simpa [mul_assoc] using
    (costaActualGTInteriorChart_actual_source_hessian_holderOnWith
      hHM ε hε hεscale hερ α hα u q η hη hη1 hweightRatio
      (C * (uSup + sourceSup + sourceHolder)) chart hchartSurj
      hchartDistance hchartFormula hD)

/-- Interior part of the paper's Step 1 estimate for the physical Hessian.
For centers with any fixed positive relative clearance `eta`, one fixed
interior Schauder constant gives a Holder modulus proportional to the actual
source value-component supremum and weighted Jacobi-target norm. The physical
weight and chart-scale losses cancel to the explicit factor
`weight(q)^(1 + alpha)`; the constants may depend on `eta`, but not on the
center, source, or hole size. -/
theorem costaActualGTInteriorChart_step1_hessian_holder
    (hGT : GilbargTrudinger1983InteriorSchauder)
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (α : ℝ≥0) (hα : α ≤ 1) (hαpos : 0 < α) (hαlt1 : α < 1)
    (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ A : ℝ, 0 < A ∧
      ∀ ε : ℝ, (hε : 0 < ε) →
        (hεscale : ε < costaArticleScaleRadius hHM) →
        (hερ : ε < costaWeightedSourceValueHolderRadius hHM) →
        ∀ u : CostaPhysicalHoleWeightedSource hHM ε hε α,
        ∀ q : CostaPhysicalHoleCarrier ε,
          (1 + η) * ε ≤ costaPhysicalHoleWeight hHM ε q →
          ∃ chart : Metric.ball (0 : ℂ) 1 → Metric.ball q
            (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
              costaPhysicalHoleWeight hHM ε q),
            Function.Surjective chart ∧
            (∀ y z, dist (chart y) (chart z) =
              (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
                costaPhysicalHoleWeight hHM ε q) * dist y z) ∧
            (∀ y, ((chart y).val : CostaParameterTorus) = costaTorusProjection
              (Quotient.out q.val +
                (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
                  costaPhysicalHoleWeight hHM ε q) • (y : ℂ))) ∧
            HolderOnWith
              (Real.toNNReal
                (A * (‖u.val.1‖ +
                  ‖costaWeightedHoleJacobi hHM ε hε hερ α hα u‖) /
                  (costaPhysicalHoleWeight hHM ε q) ^ (1 + (α : ℝ))))
              α (costaActualGTPhysicalHessianCarrierField hHM ε hε α u)
              (Metric.ball q
                ((costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
                  costaPhysicalHoleWeight hHM ε q) / 2)) := by
  obtain ⟨C, hC, hSchauder⟩ :=
    costaActualGT_interior_chart_schauder_of_weight_ratio
      hGT hHM α hα hαpos hαlt1
  let δ : ℝ := costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η
  let b : ℝ := (8 / 7 : ℝ) ^ (1 + (α : ℝ)) * δ ^ (α : ℝ) * δ ^ 2
  let B : ℝ := (9 / 8 : ℝ) + δ ^ 2 * (8 / 7 : ℝ) + b
  let A : ℝ := (C : ℝ) * B / δ ^ (2 + (α : ℝ))
  have hδ : 0 < δ := by
    dsimp [δ, costaActualGTInteriorJacobiBallScaleOfWeightRatio]
    apply lt_min
    · dsimp [costaActualGTInteriorWeightBallScale]
      positivity [costaArticleScaleRadius_pos hHM]
    · positivity
  have hδpow : 0 < δ ^ (2 + (α : ℝ)) := Real.rpow_pos_of_pos hδ _
  have hCpos : 0 < (C : ℝ) := by exact_mod_cast hC
  have hBpos : 0 < B := by
    dsimp [B, b]
    positivity [hδ]
  have hA : 0 < A := by
    dsimp [A]
    exact div_pos (mul_pos hCpos hBpos) hδpow
  refine ⟨A, hA, ?_⟩
  intro ε hε hεscale hερ u q hseparated
  let w := costaPhysicalHoleWeight hHM ε q
  have hw : 0 < w := costaPhysicalHoleWeight_pos hHM ε hε q
  let target := costaWeightedHoleJacobi hHM ε hε hερ α hα u
  let U : ℝ := ‖u.val.1‖
  let T : ℝ := ‖target‖
  let uSup : ℝ≥0 := Real.toNNReal ((9 / 8 : ℝ) * U)
  let sourceSup : ℝ≥0 := Real.toNNReal (δ ^ 2 * ((8 / 7 : ℝ) * T))
  let sourceHolder : ℝ≥0 :=
    Real.toNNReal ((8 / 7 : ℝ) ^ (1 + (α : ℝ)) * T * δ ^ (α : ℝ)) *
      ‖δ ^ 2‖₊
  have hweightRatio : (1 + η) * ε ≤ w := by
    dsimp [w]
    exact hseparated
  obtain ⟨chart, hchartSurj, hchartDistance, hchartFormula, hConclusion⟩ :=
    hSchauder ε hε hεscale hερ u q η hη hη1 hweightRatio
  have hConclusion' : costaGTInteriorSchauderConclusion α C uSup sourceSup
      sourceHolder (fun z : ℂ => (costaPhysicalHoleWeight hHM ε q)⁻¹ *
        openLiftReading (costaPhysicalHoleInteriorLift ε)
          (costaPhysicalHoleInteriorReading ε)
          (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
            u.val.1)
          (Quotient.out q.val +
              (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
                costaPhysicalHoleWeight hHM ε q) • z)) := by
    simpa [uSup, sourceSup, sourceHolder, δ, target, w, U, T] using hConclusion
  let KGT : ℝ≥0 := C * (uSup + sourceSup + sourceHolder)
  have hphysical :=
    costaActualGTInteriorChart_actual_source_hessian_holderOnWith_of_schauderConclusion
      hHM ε hε hεscale hερ α hα u q η hη hη1
      hweightRatio C uSup sourceSup sourceHolder chart hchartSurj
      hchartDistance hchartFormula hConclusion'
  have hrescale :
      Real.toNNReal ‖(δ ^ 2 * w)⁻¹‖ *
        (KGT * (Real.toNNReal ((δ * w)⁻¹)) ^ (α : ℝ)) ≤
      Real.toNNReal
        ((KGT : ℝ) / (δ ^ (2 + (α : ℝ)) * w ^ (1 + (α : ℝ))) : ℝ) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_rpow]
    have hδ2w : 0 < δ ^ 2 * w := mul_pos (sq_pos_of_pos hδ) hw
    have hδw : 0 < δ * w := mul_pos hδ hw
    rw [Real.coe_toNNReal _ (norm_nonneg _)]
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hδw.le)]
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ2w)]
    rw [Real.inv_rpow hδw.le, Real.mul_rpow hδ.le hw.le]
    rw [Real.rpow_add hδ 2 (α : ℝ), Real.rpow_add hw 1 (α : ℝ)]
    rw [Real.coe_toNNReal _ (div_nonneg (NNReal.coe_nonneg KGT) (by positivity))]
    field_simp
    ring_nf
    simp
  have huSup : (uSup : ℝ) = (9 / 8 : ℝ) * U := by
    dsimp [uSup]
    apply Real.coe_toNNReal
    positivity
  have hsourceSup : (sourceSup : ℝ) = δ ^ 2 * ((8 / 7 : ℝ) * T) := by
    dsimp [sourceSup]
    apply Real.coe_toNNReal
    positivity
  have hsourceHolder : (sourceHolder : ℝ) = b * T := by
    dsimp [sourceHolder, b]
    rw [max_eq_left (by positivity), abs_of_pos (sq_pos_of_pos hδ)]
    · ring
  have hvalueNonneg : 0 ≤ U := by dsimp [U]; positivity
  have htargetNonneg : 0 ≤ T := by dsimp [T, target]; positivity
  have hbNonneg : 0 ≤ δ ^ 2 * (8 / 7 : ℝ) + b := by
    dsimp [b]
    positivity [hδ]
  have hdata :
      ((uSup + sourceSup + sourceHolder : ℝ≥0) : ℝ) ≤
        B * (U + T) := by
    rw [NNReal.coe_add, NNReal.coe_add, huSup, hsourceSup, hsourceHolder]
    dsimp [B]
    nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 8) htargetNonneg,
      mul_nonneg hbNonneg hvalueNonneg]
  have hnum : (C : ℝ) * (uSup + sourceSup + sourceHolder : ℝ≥0) ≤
      (C : ℝ) * B * (U + T) := by
    calc
      _ ≤ (C : ℝ) * (B * (U + T)) :=
        mul_le_mul_of_nonneg_left hdata (NNReal.coe_nonneg C)
      _ = (C : ℝ) * B * (U + T) := by ring
  have hδscale : 0 < δ ^ (2 + (α : ℝ)) :=
    Real.rpow_pos_of_pos hδ _
  have hwscale : 0 < w ^ (1 + (α : ℝ)) := Real.rpow_pos_of_pos hw _
  have hscaledData :
      ((C * (uSup + sourceSup + sourceHolder) : ℝ≥0) : ℝ) /
          (δ ^ (2 + (α : ℝ)) * w ^ (1 + (α : ℝ))) ≤
        A * (U + T) / w ^ (1 + (α : ℝ)) := by
    calc
      _ ≤ ((C : ℝ) * B * (U + T)) /
          (δ ^ (2 + (α : ℝ)) * w ^ (1 + (α : ℝ))) := by
        apply div_le_div_of_nonneg_right hnum
        positivity
      _ = A * (U + T) / w ^ (1 + (α : ℝ)) := by
        dsimp [A]
        field_simp [ne_of_gt hδscale, ne_of_gt hwscale]
  have hconstant :
      Real.toNNReal
          (((C * (uSup + sourceSup + sourceHolder) : ℝ≥0) : ℝ) /
            (δ ^ (2 + (α : ℝ)) * w ^ (1 + (α : ℝ)))) ≤
      Real.toNNReal (A * (U + T) / w ^ (1 + (α : ℝ))) :=
    Real.toNNReal_le_toNNReal hscaledData
  have hphysicalNormalized := hphysical.mono_const hrescale
  have hphysicalFinal := hphysicalNormalized.mono_const hconstant
  refine ⟨chart, hchartSurj, ?_, ?_, ?_⟩
  · simpa [δ, w] using hchartDistance
  · simpa [δ, w] using hchartFormula
  · simpa [δ, w, U, T, target] using hphysicalFinal


/-- On every center separated from the boundary by a fixed relative weight,
the actual interior Schauder chart bounds the weighted pointwise Hessian at
its center by the article value and Jacobi-target data. The chart's normalized
Hessian supremum is converted back using the exact second-derivative formula;
the epsilon and center weight cancel. -/
theorem costaActualGTInteriorChart_step1_hessian_weighted_pointwise_bound
    (hGT : GilbargTrudinger1983InteriorSchauder)
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (α : ℝ≥0) (hα : α ≤ 1) (hαpos : 0 < α) (hαlt1 : α < 1)
    (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ A : ℝ, 0 < A ∧
      ∀ ε : ℝ, (hε : 0 < ε) →
        (hεscale : ε < costaArticleScaleRadius hHM) →
        (hερ : ε < costaWeightedSourceValueHolderRadius hHM) →
        ∀ u : CostaPhysicalHoleWeightedSource hHM ε hε α,
        ∀ q : CostaPhysicalHoleCarrier ε,
          (1 + η) * ε ≤ costaPhysicalHoleWeight hHM ε q →
          costaPhysicalHoleWeight hHM ε q *
              ‖costaActualGTPhysicalHessianCarrierField hHM ε hε α u q‖ ≤
            A * (‖u.val.1‖ +
              ‖costaWeightedHoleJacobi hHM ε hε hερ α hα u‖) := by
  obtain ⟨C, hC, hSchauder⟩ :=
    costaActualGT_interior_chart_schauder_of_weight_ratio
      hGT hHM α hα hαpos hαlt1
  let δ : ℝ := costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η
  let b : ℝ := (8 / 7 : ℝ) ^ (1 + (α : ℝ)) * δ ^ (α : ℝ) * δ ^ 2
  let B : ℝ := (9 / 8 : ℝ) + δ ^ 2 * (8 / 7 : ℝ) + b
  let A : ℝ := (C : ℝ) * B / δ ^ 2
  have hδ : 0 < δ := by
    dsimp [δ, costaActualGTInteriorJacobiBallScaleOfWeightRatio]
    apply lt_min
    · dsimp [costaActualGTInteriorWeightBallScale]
      positivity [costaArticleScaleRadius_pos hHM]
    · positivity
  have hCpos : 0 < (C : ℝ) := by exact_mod_cast hC
  have hBpos : 0 < B := by
    dsimp [B, b]
    positivity [hδ]
  have hA : 0 < A := by
    dsimp [A]
    exact div_pos (mul_pos hCpos hBpos) (sq_pos_of_pos hδ)
  refine ⟨A, hA, ?_⟩
  intro ε hε hεscale hερ u q hseparated
  let w := costaPhysicalHoleWeight hHM ε
  let target := costaWeightedHoleJacobi hHM ε hε hερ α hα u
  let U : ℝ := ‖u.val.1‖
  let T : ℝ := ‖target‖
  let uSup : ℝ≥0 := Real.toNNReal ((9 / 8 : ℝ) * U)
  let sourceSup : ℝ≥0 := Real.toNNReal (δ ^ 2 * ((8 / 7 : ℝ) * T))
  let sourceHolder : ℝ≥0 :=
    Real.toNNReal ((8 / 7 : ℝ) ^ (1 + (α : ℝ)) * T * δ ^ (α : ℝ)) *
      ‖δ ^ 2‖₊
  have hw : 0 < w q := costaPhysicalHoleWeight_pos hHM ε hε q
  have hweightRatio : (1 + η) * ε ≤ w q := by
    dsimp [w]
    exact hseparated
  obtain ⟨chart, _hchartSurj, _hchartDistance, hchartFormula, hConclusion⟩ :=
    hSchauder ε hε hεscale hερ u q η hη hη1 hweightRatio
  let g : ℂ → ℝ := fun z => (w q)⁻¹ *
    openLiftReading (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε)
      (localWeightedHolderScalarMultiplier w u.val.1)
      (Quotient.out q.val + (δ * w q) • z)
  have hConclusion' : costaGTInteriorSchauderConclusion α C uSup sourceSup
      sourceHolder g := by
    simpa [g, uSup, sourceSup, sourceHolder, δ, target, w, U, T] using hConclusion
  let KGT : ℝ≥0 := C * (uSup + sourceSup + sourceHolder)
  have hSecond : ∀ y : Metric.ball (0 : ℂ) (1 / 2 : ℝ),
      ‖iteratedFDeriv ℝ 2 g (y : ℂ)‖ ≤ (KGT : ℝ) := by
    change (∀ y : Metric.ball (0 : ℂ) (1 / 2 : ℝ),
        ‖g y‖ ≤ (KGT : ℝ) ∧
          ‖fderiv ℝ g y‖ ≤ (KGT : ℝ) ∧
            ‖iteratedFDeriv ℝ 2 g (y : ℂ)‖ ≤ (KGT : ℝ)) ∧ _ at hConclusion'
    intro y
    exact (hConclusion'.1 y).2.2
  have huSup : (uSup : ℝ) = (9 / 8 : ℝ) * U := by
    dsimp [uSup]
    apply Real.coe_toNNReal
    positivity
  have hsourceSup : (sourceSup : ℝ) = δ ^ 2 * ((8 / 7 : ℝ) * T) := by
    dsimp [sourceSup]
    apply Real.coe_toNNReal
    positivity
  have hsourceHolder : (sourceHolder : ℝ) = b * T := by
    dsimp [sourceHolder, b]
    rw [max_eq_left (by positivity), abs_of_pos (sq_pos_of_pos hδ)]
    ring
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hT : 0 ≤ T := by dsimp [T, target]; positivity
  have hb : 0 ≤ δ ^ 2 * (8 / 7 : ℝ) + b := by
    dsimp [b]
    positivity [hδ]
  have hdata :
      ((uSup + sourceSup + sourceHolder : ℝ≥0) : ℝ) ≤ B * (U + T) := by
    rw [NNReal.coe_add, NNReal.coe_add, huSup, hsourceSup, hsourceHolder]
    dsimp [B]
    nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 8) hT,
      mul_nonneg hb hU]
  have hcenter : (chart (0 : Metric.ball (0 : ℂ) 1)).val = q := by
    apply Subtype.ext
    change ((chart (0 : Metric.ball (0 : ℂ) 1)).val : CostaParameterTorus) = q.val
    calc
      _ = costaTorusProjection
          (Quotient.out q.val +
            (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η * w q) •
              (0 : ℂ)) := hchartFormula 0
      _ = costaTorusProjection (Quotient.out q.val) := by simp
      _ = q.val := Quotient.out_eq q.val
  have hformula :=
    costaActualGTInteriorChart_normalized_hessian_formula_of_weight_ratio
      hHM ε hε hεscale hερ α hα u q η hη hη1 hweightRatio
      chart hchartFormula
  let D : Metric.ball (0 : ℂ) (1 / 2 : ℝ) →
      ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℂ) ℝ :=
    fun y => iteratedFDeriv ℝ 2 g (y : ℂ)
  let H := costaActualGTPhysicalHessianCarrierField hHM ε hε α u
  let y₀ : Metric.ball (0 : ℂ) (1 / 2 : ℝ) :=
    ⟨0, Metric.mem_ball_self (by norm_num : (0 : ℝ) < (1 / 2 : ℝ))⟩
  have hformulaCenter (x y : ℂ) :
      (D y₀) ![x, y] = (δ ^ 2 * w q) * H q x y := by
    have h := hformula (0 : Metric.ball (0 : ℂ) 1) x y
    simpa [D, y₀, H, g, δ, w, hcenter, mul_assoc] using h
  have hDnorm : ‖D y₀‖ ≤ (KGT : ℝ) := by
    simpa [D, y₀] using hSecond y₀
  have hfactor : 0 < δ ^ 2 * w q := mul_pos (sq_pos_of_pos hδ) hw
  have hEval (x y : ℂ) :
      ‖D y₀ ![x, y]‖ ≤ (KGT : ℝ) * ‖x‖ * ‖y‖ := by
    calc
      ‖D y₀ ![x, y]‖ ≤ ‖D y₀‖ * ‖x‖ * ‖y‖ := by
        simpa [Fin.prod_univ_two, mul_assoc] using
          (ContinuousMultilinearMap.le_opNorm (D y₀) ![x, y])
      _ ≤ (KGT : ℝ) * ‖x‖ * ‖y‖ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hDnorm (norm_nonneg x)) (norm_nonneg y)
  have hHnorm : ‖H q‖ ≤ (KGT : ℝ) / (δ ^ 2 * w q) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro y
    have hvalue : ‖H q x y‖ = ‖D y₀ ![x, y]‖ / (δ ^ 2 * w q) := by
      calc
        ‖H q x y‖ = ((δ ^ 2 * w q) * ‖H q x y‖) / (δ ^ 2 * w q) := by
          field_simp [ne_of_gt hfactor]
        _ = ‖(δ ^ 2 * w q) * H q x y‖ / (δ ^ 2 * w q) := by
          rw [norm_mul, Real.norm_of_nonneg hfactor.le]
        _ = ‖D y₀ ![x, y]‖ / (δ ^ 2 * w q) := by
          rw [← hformulaCenter x y]
    calc
      ‖H q x y‖ = ‖D y₀ ![x, y]‖ / (δ ^ 2 * w q) := hvalue
      _ ≤ ((KGT : ℝ) * ‖x‖ * ‖y‖) / (δ ^ 2 * w q) :=
        div_le_div_of_nonneg_right (hEval x y) hfactor.le
      _ = ((KGT : ℝ) / (δ ^ 2 * w q)) * ‖x‖ * ‖y‖ := by ring
  have hweightScaled : w q * ‖H q‖ ≤ (KGT : ℝ) / δ ^ 2 := by
    calc
      w q * ‖H q‖ ≤ w q * ((KGT : ℝ) / (δ ^ 2 * w q)) :=
        mul_le_mul_of_nonneg_left hHnorm hw.le
      _ = (KGT : ℝ) / δ ^ 2 := by field_simp [ne_of_gt hw, ne_of_gt hδ]
  have hKbound : (KGT : ℝ) ≤ (C : ℝ) * B * (U + T) := by
    dsimp [KGT]
    calc
      (C : ℝ) * (uSup + sourceSup + sourceHolder : ℝ≥0) ≤
          (C : ℝ) * (B * (U + T)) :=
        mul_le_mul_of_nonneg_left hdata (NNReal.coe_nonneg C)
      _ = (C : ℝ) * B * (U + T) := by ring
  have hden : 0 ≤ δ ^ 2 := sq_nonneg δ
  calc
    w q * ‖costaActualGTPhysicalHessianCarrierField hHM ε hε α u q‖ =
        w q * ‖H q‖ := by rfl
    _ ≤ (KGT : ℝ) / δ ^ 2 := hweightScaled
    _ ≤ ((C : ℝ) * B * (U + T)) / δ ^ 2 :=
      div_le_div_of_nonneg_right hKbound hden
    _ = A * (‖u.val.1‖ +
        ‖costaWeightedHoleJacobi hHM ε hε hερ α hα u‖) := by
      dsimp [A, U, T, target]
      field_simp [ne_of_gt (sq_pos_of_pos hδ)]

end SteklovLean.Costa
