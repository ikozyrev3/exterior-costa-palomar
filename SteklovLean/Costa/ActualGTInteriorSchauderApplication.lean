module

public import SteklovLean.Costa.ActualGTInteriorJacobiHolder
public import SteklovLean.Costa.HessianComposition

@[expose] public section

/-! Transfer of the actual weighted source Hessian to the normalized
unit-disk solution used by the interior Schauder estimate. -/

noncomputable section
set_option maxHeartbeats 4000000
namespace SteklovLean.Costa

open Metric Complex
open scoped NNReal Topology

theorem costa_iteratedFDeriv_two_affine_smul_on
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
  have hshift (x : ℂ) : iteratedFDeriv ℝ 2 g x = iteratedFDeriv ℝ 2 f (a + x) := by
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
  have hread : (g ∘ A) = fun z : ℂ => f (a + c • z) := by
    funext z
    simp [g, A]
  rw [← hread, hcomp, hshift, hlinear]
  have hpoint : A y = c • y := by simp [A]
  rw [hpoint]

theorem costaActualGT_normalized_chart_hessian_holder_of_weight_ratio
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hε : 0 < ε) (hεscale : ε < costaArticleScaleRadius hHM)
    (hερ : ε < costaWeightedSourceValueHolderRadius hHM)
    (α : ℝ≥0) (hα : α ≤ 1)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleCarrier ε)
    (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hweightRatio : (1 + η) * ε ≤ costaPhysicalHoleWeight hHM ε q)
    (chart : Metric.ball (0 : ℂ) 1 → Metric.ball q
      (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η * costaPhysicalHoleWeight hHM ε q))
    (hchartDistance : ∀ y z,
      dist (chart y) (chart z) =
        (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
          costaPhysicalHoleWeight hHM ε q) * dist y z)
    (hchartFormula : ∀ y,
      ((chart y).val : CostaParameterTorus) = costaTorusProjection
        (Quotient.out q.val +
          (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
            costaPhysicalHoleWeight hHM ε q) • (y : ℂ))) :
    HolderWith (Real.toNNReal
      ((8 / 7 : ℝ) ^ (1 + (α : ℝ)) * ‖u‖ *
        (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η) ^ (2 + (α : ℝ)))) α
      (fun y : Metric.ball (0 : ℂ) 1 =>
        iteratedFDeriv ℝ 2
          (fun z : ℂ =>
            (costaPhysicalHoleWeight hHM ε q)⁻¹ *
              openLiftReading (costaPhysicalHoleInteriorLift ε)
                (costaPhysicalHoleInteriorReading ε)
                (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
                  u.val.1)
                (Quotient.out q.val +
                  (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
                    costaPhysicalHoleWeight hHM ε q) • z))
          (y : ℂ)) := by
  let w := costaPhysicalHoleWeight hHM ε
  let δ := costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η
  let r := δ * w q
  let z₀ := Quotient.out q.val
  let S := costaPhysicalHoleInteriorLift ε
  let π := costaPhysicalHoleInteriorReading ε
  let f := openLiftReading S π (localWeightedHolderScalarMultiplier w u.val.1)
  let H := scaledLocalHolderToContinuous α w
    (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2
  let g : ℂ → ℝ := fun z => (w q)⁻¹ * f (z₀ + r • z)
  have hwq : 0 < w q := costaPhysicalHoleWeight_pos hHM ε hε q
  have hδ : 0 < δ := by
    have hden : 0 < 1 + η := by linarith
    have hscale : 0 < costaActualGTInteriorWeightBallScale hHM := by
      dsimp [costaActualGTInteriorWeightBallScale]
      positivity [costaArticleScaleRadius_pos hHM]
    have hfrac : 0 < η / (1 + η) := div_pos hη hden
    dsimp [δ, costaActualGTInteriorJacobiBallScaleOfWeightRatio]
    apply lt_min
    · exact mul_pos (mul_pos (by norm_num) hscale) hfrac
    · positivity
  have hr : 0 < r := mul_pos hδ hwq
  have hf : ContDiffOn ℝ 2 f S := by
    dsimp [f, S, π, w]
    exact costaPhysicalHoleWeightedSource_contDiffOn hHM ε hε α u
  have hweightControls := (weightedOpenC2Graph_norm_iff α w
    (costaPhysicalHoleWeight_pos hHM ε hε) S π u ‖u‖ (norm_nonneg u)).mp le_rfl
  have hHpair : ∀ p : LocalWeightedHolderPairs (CostaPhysicalHoleCarrier ε)
      (fun x => w x / (8 * Real.pi)),
      ‖localWeightedHolderDifference α
        (fun x => w x ^ (1 + (α : ℝ)))
        (fun x => w x / (8 * Real.pi)) H p‖ ≤ ‖u‖ := hweightControls.2.2.2
  have hδUpper : δ ≤ 1 / (64 * Real.pi) := by
    dsimp [δ, costaActualGTInteriorJacobiBallScale]
    exact min_le_right _ _
  have hδwUpper : δ * w q ≤ w q / (64 * Real.pi) := by
    calc
      δ * w q ≤ (1 / (64 * Real.pi)) * w q :=
        mul_le_mul_of_nonneg_right hδUpper hwq.le
      _ = w q / (64 * Real.pi) := by ring
  have hweightAt (y : Metric.ball (0 : ℂ) 1) :
      (7 / 8 : ℝ) * w q ≤ w (chart y).val ∧
        w (chart y).val ≤ (9 / 8 : ℝ) * w q := by
    have hdist : dist (chart y).val q < δ * w q := by
      simpa [w, δ] using Metric.mem_ball.mp (chart y).property
    simpa [w, δ] using
      costaActualGTInteriorJacobiBallOfWeightRatio_weight_bounds
        hHM ε hε η hη hη1 q (chart y).val hdist
  have hpointFormula (y : Metric.ball (0 : ℂ) 1) (v v' : ℂ) :
      iteratedFDeriv ℝ 2 g (y : ℂ) ![v, v'] =
        (δ ^ 2 * w q) * H (chart y).val v v' := by
    have hinside := costaWeightedHoleJacobi_unit_scale_holder_bound_of_weight_ratio
      hHM ε hε hεscale hερ α hα u q (chart y).val (chart y).val
      η hη hη1 hweightRatio
      (by simpa only [Metric.mem_ball] using (chart y).property)
      (by simpa only [Metric.mem_ball] using (chart y).property)
    have hyLift : z₀ + r • (y : ℂ) ∈ S := by
      change costaTorusProjection (z₀ + r • (y : ℂ)) ∈
        interior (costaPhysicalHoleDomain ε)
      rw [← hchartFormula y]
      exact hinside.1
    have hread : (chart y).val = π ⟨z₀ + r • (y : ℂ), hyLift⟩ := by
      apply Subtype.ext
      change (chart y).val.val = costaTorusProjection (z₀ + r • (y : ℂ))
      exact hchartFormula y
    have hderiv := weightedOpenC2Graph_second_fderiv α w
      (costaPhysicalHoleWeight_pos hHM ε hε) S
      (costaPhysicalHoleInteriorLift_isOpen ε) π u
      ⟨z₀ + r • (y : ℂ), hyLift⟩
    have hderiv' : fderiv ℝ (fderiv ℝ f) (z₀ + r • (y : ℂ)) = H (chart y).val := by
      simpa [f, H, S, π, hread] using hderiv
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
        iteratedFDeriv ℝ 2 f (z₀ + r • (y : ℂ)) ![v, v'] =
          H (chart y).val v v' := by
      calc
        _ = fderiv ℝ (fun z : ℂ => fderiv ℝ f z v')
              (z₀ + r • (y : ℂ)) v := hsourceSlice.symm
        _ = (fderiv ℝ (fderiv ℝ f) (z₀ + r • (y : ℂ))) v v' := hsliceEval
        _ = H (chart y).val v v' := by
          simpa using congrArg
            (fun L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ => L v v') hderiv'
    have haffine := costa_iteratedFDeriv_two_affine_smul_on
      (s := S) (costaPhysicalHoleInteriorLift_isOpen ε) f hf z₀ r (y : ℂ) hyLift
    have hscaleAt : ContDiffAt ℝ 2 (fun z : ℂ => f (z₀ + r • z)) (y : ℂ) := by
      exact (hfAt.comp (y : ℂ)
        ((contDiff_const.add (r • ContinuousLinearMap.id ℝ ℂ).contDiff).contDiffAt))
    have hsmul := iteratedFDeriv_const_smul_apply'
      (𝕜 := ℝ) (i := 2) (a := (w q)⁻¹) hscaleAt
    have hpoint := congrArg (fun D : ContinuousMultilinearMap ℝ
      (fun _ : Fin 2 => ℂ) ℝ => D ![v, v']) hsmul
    calc
      iteratedFDeriv ℝ 2 g (y : ℂ) ![v, v'] =
          (w q)⁻¹ *
            iteratedFDeriv ℝ 2 (fun z : ℂ => f (z₀ + r • z)) (y : ℂ) ![v, v'] := by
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
  change HolderWith (Real.toNNReal
    ((8 / 7 : ℝ) ^ (1 + (α : ℝ)) * ‖u‖ * δ ^ (2 + (α : ℝ)))) α
      (fun y : Metric.ball (0 : ℂ) 1 => iteratedFDeriv ℝ 2 g (y : ℂ))
  apply compactHolderWith_of_dist_bound α
    (Real.toNNReal ((8 / 7 : ℝ) ^ (1 + (α : ℝ)) * ‖u‖ *
      δ ^ (2 + (α : ℝ))))
  intro y z
  by_cases hyz : y = z
  · subst z
    simp only [dist_self]
    exact mul_nonneg (by positivity)
      (Real.rpow_nonneg (by norm_num : 0 ≤ (0 : ℝ)) _)
  · let p := (chart y).val
    let t := (chart z).val
    let d := dist y z
    let D := dist p t
    have hD : D = r * d := by
      dsimp [D, d, p, t, r, w, δ]
      exact hchartDistance y z
    have hdpos : 0 < d := dist_pos.mpr hyz
    have hDpos : 0 < D := by rw [hD]; exact mul_pos hr hdpos
    have hpball : dist p q < δ * w q := by
      simpa [p, δ, w] using Metric.mem_ball.mp (chart y).property
    have htball : dist t q < δ * w q := by
      simpa [t, δ, w] using Metric.mem_ball.mp (chart z).property
    have hweights : (7 / 8 : ℝ) * w q ≤ w p := by
      simpa [p, w, δ] using
        (costaActualGTInteriorJacobiBallOfWeightRatio_weight_bounds
          hHM ε hε η hη hη1 q p hpball).1
    have hpPos : 0 < w p := (costaPhysicalHoleWeight_pos hHM ε hε p)
    have hclose : dist p t < w p / (8 * Real.pi) := by
      have htriangle : dist p t ≤ dist p q + dist q t := dist_triangle p q t
      have hsmall : dist p q + dist q t < w q / (32 * Real.pi) := by
        have hsum := add_lt_add hpball (by simpa [dist_comm] using htball)
        have hπ : 0 < Real.pi := Real.pi_pos
        rw [show δ * w q + δ * w q = (2 * δ) * w q by ring] at hsum
        have htwice : 2 * δ ≤ 1 / (32 * Real.pi) := by
          calc
            2 * δ ≤ 2 * (1 / (64 * Real.pi)) :=
              mul_le_mul_of_nonneg_left hδUpper (by norm_num)
            _ = 1 / (32 * Real.pi) := by ring
        have hsum' : dist p q + dist q t < (1 / (32 * Real.pi)) * w q :=
          hsum.trans_le (mul_le_mul_of_nonneg_right htwice hwq.le)
        simpa [div_eq_mul_inv, mul_comm] using hsum'
      have hcompare : w q / (32 * Real.pi) ≤ w p / (8 * Real.pi) := by
        have hπ : 0 < Real.pi := Real.pi_pos
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact htriangle.trans_lt (hsmall.trans_le hcompare)
    let hpair : LocalWeightedHolderPairs (CostaPhysicalHoleCarrier ε)
        (fun x => w x / (8 * Real.pi)) :=
      ⟨(p, (p, t)), ⟨by
          intro hpt
          have : D = 0 := by simpa [D, p, t, hpt]
          exact (ne_of_gt hDpos) this,
        by simpa using (div_pos hpPos (by positivity : 0 < 8 * Real.pi)),
        by simpa [dist_comm] using hclose⟩⟩
    have hpairBound := hHpair hpair
    have hpairNorm := localWeightedHolderDifference_norm α
      (fun x : CostaPhysicalHoleCarrier ε => w x ^ (1 + (α : ℝ)))
      (fun x => w x / (8 * Real.pi))
      (by
        intro x
        exact Real.rpow_nonneg (costaPhysicalHoleWeight_pos hHM ε hε x).le _) H hpair
    rw [hpairNorm] at hpairBound
    have hpairBound' : w p ^ (1 + (α : ℝ)) * ‖H p - H t‖ /
        D ^ (α : ℝ) ≤ ‖u‖ := by
      simpa [hpair, p, t, D] using hpairBound
    have hDpow : 0 < D ^ (α : ℝ) := Real.rpow_pos_of_pos hDpos _
    have hpPow : 0 < w p ^ (1 + (α : ℝ)) := Real.rpow_pos_of_pos hpPos _
    have hweighted : w p ^ (1 + (α : ℝ)) * ‖H p - H t‖ ≤
        ‖u‖ * D ^ (α : ℝ) := (div_le_iff₀ hDpow).mp hpairBound'
    have hratio : w q / w p ≤ 8 / 7 := by
      rw [div_le_iff₀ hpPos]
      nlinarith
    have hratioPow : (w q / w p) ^ (1 + (α : ℝ)) ≤
        (8 / 7 : ℝ) ^ (1 + (α : ℝ)) :=
      Real.rpow_le_rpow (div_nonneg hwq.le hpPos.le) hratio
        (by positivity)
    have hscale : (δ ^ 2 * w q) / w p ^ (1 + (α : ℝ)) *
        D ^ (α : ℝ) ≤
        (8 / 7 : ℝ) ^ (1 + (α : ℝ)) * δ ^ (2 + (α : ℝ)) *
          d ^ (α : ℝ) := by
      have hpowδ : δ ^ 2 * δ ^ (α : ℝ) = δ ^ (2 + (α : ℝ)) := by
        rw [← Real.rpow_natCast δ 2]
        exact (Real.rpow_add hδ (2 : ℝ) (α : ℝ)).symm
      have hpoww : w q * w q ^ (α : ℝ) = w q ^ (1 + (α : ℝ)) := by
        rw [Real.rpow_add hwq 1 (α : ℝ), Real.rpow_one]
      have hratioPowEq : w q ^ (1 + (α : ℝ)) /
          w p ^ (1 + (α : ℝ)) = (w q / w p) ^ (1 + (α : ℝ)) :=
        (Real.div_rpow hwq.le hpPos.le (1 + (α : ℝ))).symm
      calc
        _ = δ ^ (2 + (α : ℝ)) * (w q / w p) ^ (1 + (α : ℝ)) *
            d ^ (α : ℝ) := by
          rw [hD, show r = δ * w q by rfl]
          rw [Real.mul_rpow (mul_nonneg hδ.le hwq.le) hdpos.le,
            Real.mul_rpow hδ.le hwq.le]
          calc
            δ ^ 2 * w q / w p ^ (1 + (α : ℝ)) *
                (δ ^ (α : ℝ) * w q ^ (α : ℝ) * d ^ (α : ℝ)) =
              (δ ^ 2 * δ ^ (α : ℝ)) *
                (w q * w q ^ (α : ℝ)) / w p ^ (1 + (α : ℝ)) *
                  d ^ (α : ℝ) := by ring
            _ = δ ^ (2 + (α : ℝ)) *
                (w q ^ (1 + (α : ℝ)) / w p ^ (1 + (α : ℝ))) *
                  d ^ (α : ℝ) := by
              rw [hpowδ, hpoww]
              ring
            _ = δ ^ (2 + (α : ℝ)) * (w q / w p) ^ (1 + (α : ℝ)) *
                d ^ (α : ℝ) := by rw [hratioPowEq]
        _ ≤ (8 / 7 : ℝ) ^ (1 + (α : ℝ)) *
            δ ^ (2 + (α : ℝ)) * d ^ (α : ℝ) := by
          calc
            δ ^ (2 + (α : ℝ)) * (w q / w p) ^ (1 + (α : ℝ)) *
                d ^ (α : ℝ) ≤
              δ ^ (2 + (α : ℝ)) * (8 / 7 : ℝ) ^ (1 + (α : ℝ)) *
                d ^ (α : ℝ) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hratioPow
                  (Real.rpow_nonneg hδ.le _))
                (Real.rpow_nonneg hdpos.le _)
            _ = _ := by ring
    have hfactor : 0 ≤ δ ^ 2 * w q / w p ^ (1 + (α : ℝ)) := by positivity
    have hscaledHessian :
        (δ ^ 2 * w q) * ‖H p - H t‖ ≤
          ((8 / 7 : ℝ) ^ (1 + (α : ℝ)) * ‖u‖ *
            δ ^ (2 + (α : ℝ))) * d ^ (α : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hweighted hfactor
      have hcancel :
          (δ ^ 2 * w q) / w p ^ (1 + (α : ℝ)) *
              (w p ^ (1 + (α : ℝ)) * ‖H p - H t‖) =
            (δ ^ 2 * w q) * ‖H p - H t‖ := by
        field_simp [hpPow.ne']
      rw [hcancel] at hmul
      calc
        _ ≤ ((δ ^ 2 * w q) / w p ^ (1 + (α : ℝ))) *
              (‖u‖ * D ^ (α : ℝ)) := hmul
        _ ≤ ‖u‖ * ((8 / 7 : ℝ) ^ (1 + (α : ℝ)) *
              δ ^ (2 + (α : ℝ)) * d ^ (α : ℝ)) := by
          calc
            _ = ‖u‖ * (((δ ^ 2 * w q) /
                w p ^ (1 + (α : ℝ))) * D ^ (α : ℝ)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hscale (norm_nonneg u)
        _ = _ := by ring
    change dist (iteratedFDeriv ℝ 2 g (y : ℂ))
      (iteratedFDeriv ℝ 2 g (z : ℂ)) ≤ _
    rw [dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro m
    have hm : ![m 0, m 1] = m := by
      ext i
      fin_cases i <;> simp
    have hfy := hpointFormula y (m 0) (m 1)
    have hfz := hpointFormula z (m 0) (m 1)
    rw [hm] at hfy hfz
    have hfy' : (iteratedFDeriv ℝ 2 g (y : ℂ)) m =
        (δ ^ 2 * w q) * H p (m 0) (m 1) := by simpa [p] using hfy
    have hfz' : (iteratedFDeriv ℝ 2 g (z : ℂ)) m =
        (δ ^ 2 * w q) * H t (m 0) (m 1) := by simpa [t] using hfz
    simp only [sub_apply]
    rw [hfy', hfz', show (δ ^ 2 * w q) * H p (m 0) (m 1) -
      (δ ^ 2 * w q) * H t (m 0) (m 1) =
        (δ ^ 2 * w q) * (H p - H t) (m 0) (m 1) by simp; ring]
    calc
      ‖(δ ^ 2 * w q) * (H p - H t) (m 0) (m 1)‖ ≤
          (δ ^ 2 * w q) * ‖H p - H t‖ * ‖m 0‖ * ‖m 1‖ := by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hEval : ‖(H p - H t) (m 0) (m 1)‖ ≤
            ‖H p - H t‖ * ‖m 0‖ * ‖m 1‖ := by
          calc
            _ ≤ ‖(H p - H t) (m 0)‖ * ‖m 1‖ :=
              ContinuousLinearMap.le_opNorm _ _
            _ ≤ ‖H p - H t‖ * ‖m 0‖ * ‖m 1‖ := by
              exact mul_le_mul_of_nonneg_right
                (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left hEval
          (mul_nonneg (sq_nonneg δ) hwq.le)
      _ ≤ ((8 / 7 : ℝ) ^ (1 + (α : ℝ)) * ‖u‖ *
            δ ^ (2 + (α : ℝ))) * d ^ (α : ℝ) *
              (‖m 0‖ * ‖m 1‖) := by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right hscaledHessian
          (mul_nonneg (norm_nonneg (m 0)) (norm_nonneg (m 1)))
      _ = _ := by
        simp only [Fin.prod_univ_two]
        ring


end SteklovLean.Costa
