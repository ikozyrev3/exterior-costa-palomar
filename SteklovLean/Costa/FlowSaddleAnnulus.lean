module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Liouville
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Basic.Real.Sign
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Complex
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Costa.ActualGTArticlePairWeight
public import SteklovLean.Costa.ArticleWeightLipschitz
public import SteklovLean.Costa.Statement.Challenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Metric Set
open scoped Topology NNReal

variable (H : HoffmanMeeks1985CostaEmbeddedness)

theorem costaArticleWeight_small_lift :
    ∃ s > 0, ∀ x : CostaParameterTorus, costaArticleSaddleWeight H x < s →
      ∃ z ∈ ball omega (1/4), costaTorusProjection z = x ∧ z ∈ costaRegularParameters ∧
        costaArticleSaddleWeight H x = ‖costaEuclideanCover z‖ ∧
        ‖z - omega‖ ≤ costaArticleSaddleWeight H x ∧
        costaArticleSaddleWeight H x ≤ 6 * ‖z - omega‖ := by
  obtain ⟨r,hr,hg⟩ := Metric.mem_nhds_iff.mp (costaArticleSaddleWeight_eq_position_germ H)
  let a := min r (min (1/4) (2*costaSaddleScaleRadius))
  have ha : 0 < a := by unfold a; positivity [costaSaddleScaleRadius_pos]
  let T := (ball (costaTorusProjection omega) a)ᶜ
  have hsmall : ∃ s > 0, ∀ x, costaArticleSaddleWeight H x < s →
      dist x (costaTorusProjection omega) < a := by
    by_cases ht : T.Nonempty
    · obtain ⟨q,hq,hm⟩ := isOpen_ball.isClosed_compl.isCompact.exists_isMinOn ht
        (costaArticleSaddleWeight_continuous H).continuousOn
      refine ⟨_,costaArticleSaddleWeight_pos H q (fun he => hq (he ▸ mem_ball_self ha)),?_⟩
      intro x hx
      by_contra hn
      exact (hm (show x ∈ T from hn)).not_gt hx
    · exact ⟨1,one_pos,fun x _ => by by_contra hn; exact ht ⟨x,hn⟩⟩
  obtain ⟨s,hs,h⟩ := hsmall
  refine ⟨s,hs,?_⟩
  intro x hx
  have hd := h x hx
  obtain ⟨z,hz,hz'⟩ := costaTorusProjection_exists_lift_in_ball x omega hd
  obtain ⟨hz₁,hz₂⟩ := lt_min_iff.mp (lt_min_iff.mp hz').2
  obtain ⟨hreg,hl,hu⟩ := costaSaddleScaleRadius_control z (mem_closedBall.mpr hz₂.le)
  have he : costaArticleSaddleWeight H x = ‖costaEuclideanCover z‖ :=
    (show costaArticleSaddleWeight H x = costaTorusPositionNorm x from
      hg (mem_ball.mpr (hd.trans_le (min_le_left _ _)))).trans
      (by rw [← hz]; exact costaTorusPositionNorm_coe hreg)
  refine ⟨z,hz₁,hz,hreg,he,?_⟩
  rw [he]
  exact ⟨(le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.pi_gt_three])).trans hl,
    hu.trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (norm_nonneg _))⟩

def costaSaddleAnnulus : Set ℂ := {z | 1/12 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}

theorem costaSaddleAnnulus_compact : IsCompact costaSaddleAnnulus := by
  have he : costaSaddleAnnulus = {z : ℂ | 1/12 ≤ ‖z‖} ∩ closedBall 0 2 := by
    ext z
    simp [costaSaddleAnnulus]
  rw [he]
  exact (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_norm)

theorem costaSaddleAnnulus_avoids : 0 ∉ costaSaddleAnnulus := by
  norm_num [costaSaddleAnnulus]

theorem costaSaddleAnnulus_lift (D : CostaBackground) :
    ∃ c > 0, ∀ ε : ℝ, 0 < ε → ∀ p : CostaPhysicalHoleCarrier ε,
      let W := costaPhysicalHoleWeight H ε
      let t := W p
      t < c → ∀ x ∈ ball p (t / (8 * Real.pi)),
        ∃ z ∈ costaSaddleAnnulus, let a := omega + t • z
        costaTorusProjection a = x.val ∧ a ∈ ball omega (1/4) ∧
        a ∈ costaRegularParameters ∧ costaEuclideanCover a ≠ 0 ∧
        ‖costaEuclideanCover a‖ < 2 * D.radius ∧ W x ≤ (1 + (nnHolderNorm 1 (costaArticleSaddleWeightCMap H) : ℝ))*t := by
  obtain ⟨s,hs,h⟩ := costaArticleWeight_small_lift H
  let L : ℝ := nnHolderNorm 1 (costaArticleSaddleWeightCMap H)
  have hl : 0 ≤ L := NNReal.coe_nonneg _
  refine ⟨min s (2*D.radius) / (1+L),div_pos (lt_min hs (by positivity [D.radius_pos])) (by positivity),?_⟩
  intro ε hε p W t ht x hx
  have hp : 0 < t := costaPhysicalHoleWeight_pos H ε hε p
  have hd : dist x p ≤ t := (mem_ball.mp hx).le.trans (div_le_self hp.le (by linarith [Real.pi_gt_three]))
  have ht' := lt_min_iff.mp ((lt_div_iff₀ (by positivity : 0 < 1+L)).mp ht)
  have hupper : W x ≤ (1+L)*t := by
    have he := (costaPhysicalHoleWeight_lipschitzWith H ε).dist_le_mul x p
    rw [Real.dist_eq] at he
    have hh : W x - t ≤ L * t := ((le_abs_self _).trans he).trans (mul_le_mul_of_nonneg_left hd hl)
    linarith
  have hu : W x < s := hupper.trans_lt (by linarith [ht'.1])
  obtain ⟨a,ha,ha',hr,he,hl₁,hu₁⟩ := h x.val hu
  obtain ⟨b,hb,hb',_,_,hl₂,_⟩ := h p.val (by
    change t < s
    exact (le_mul_of_one_le_right hp.le (by linarith : 1 ≤ 1+L)).trans_lt ht'.1)
  have hd' : dist a b < t / (8*Real.pi) := by
    rw [← costaTorusProjection_dist_eq_on_quarter_ball omega ha hb,ha',hb']
    exact hx
  have hb₀ : ‖a-omega‖ ≤ 2*t := by
    rw [← dist_eq_norm]
    have hh : dist b omega ≤ t := by rw [dist_eq_norm]; exact hl₂
    exact (dist_triangle a b omega).trans (by
      linarith [hd'.le.trans (div_le_self hp.le (by linarith [Real.pi_gt_three]))])
  have hl₀ : t ≤ 2 * W x := costaPhysicalHole_weight_le_two_of_article_holder_ball H ε hε p x hx
  refine ⟨t⁻¹ • (a-omega),?_,?_⟩
  · simp only [costaSaddleAnnulus,mem_ofPred_eq,norm_smul,norm_inv,Real.norm_of_nonneg hp.le,
      inv_mul_eq_div,le_div_iff₀ hp,div_le_iff₀ hp]
    change t ≤ 2 * costaArticleSaddleWeight H x.val at hl₀
    constructor <;> linarith
  · dsimp only
    rw [smul_inv_smul₀ hp.ne',add_sub_cancel]
    refine ⟨ha',ha,hr,norm_pos_iff.mp (by rw [← he]; exact costaPhysicalHoleWeight_pos H ε hε x),?_,hupper⟩
    rw [← he]
    exact hupper.trans_lt (by linarith [ht'.2])

theorem costaSaddleAnnulus_distance {ε : ℝ} (hε : 0 < ε) (p x y : CostaPhysicalHoleCarrier ε)
    (z v : ℂ) (α : ℝ≥0) (hα : α ≤ 1)
    (hx : x ∈ ball p (costaPhysicalHoleWeight H ε p / (8 * Real.pi)))
    (hy : y ∈ ball p (costaPhysicalHoleWeight H ε p / (8 * Real.pi))) :
    let t := costaPhysicalHoleWeight H ε p
    costaTorusProjection (omega + t • z) = x.val → omega + t • z ∈ ball omega (1/4) →
    costaTorusProjection (omega + t • v) = y.val → omega + t • v ∈ ball omega (1/4) →
    ‖z-v‖ = dist x y / t ∧ ‖z-v‖ ≤ (dist x y / t) ^ (α : ℝ) := by
  intro t hz hz' hv hv'
  have ht : 0 < t := costaPhysicalHoleWeight_pos H ε hε p
  have he := costaTorusProjection_dist_eq_on_quarter_ball omega hz' hv'
  rw [hz,hv,dist_eq_norm (omega + t • z),add_sub_add_left_eq_sub,← smul_sub,norm_smul,
    Real.norm_of_nonneg ht.le] at he
  have heq : ‖z-v‖ = dist x y / t := (eq_div_iff ht.ne').mpr ((mul_comm _ _).trans he.symm)
  refine ⟨heq,?_⟩
  rw [heq]
  have hh : t / (8 * Real.pi) ≤ t/2 := div_le_div_of_nonneg_left ht.le
    (by norm_num) (by linarith [Real.pi_gt_three])
  have hd : dist x y ≤ t := (dist_triangle_right x y p).trans ((add_le_add
    ((mem_ball.mp hx).le.trans hh) ((mem_ball.mp hy).le.trans hh)).trans (by linarith))
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h | h
  · rw [← h,zero_div]; positivity
  simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos h ht)
    ((div_le_one ht).mpr hd) (show (α : ℝ) ≤ 1 by exact_mod_cast hα)

end SteklovLean.Costa
