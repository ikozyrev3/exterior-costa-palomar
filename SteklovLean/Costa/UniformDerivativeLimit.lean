module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Liouville
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Basic.Real.Sign
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Complex
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Costa.MovingJetLimit

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set Topology
open scoped ContDiff NNReal
set_option maxHeartbeats 1600000

variable {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι} {x : E}
    {f : ι → E → F} {α M : ℝ≥0} {S : Set E}

/-- A common Hölder modulus for the derivatives upgrades local uniform
convergence to zero to joint convergence of the derivatives. -/
theorem costaUniformDerivative_limit (hp : 0 < α) (hS : S ∈ 𝓝 x)
    (hd : ∀ᶠ i in l, (∀ z ∈ S, DifferentiableAt ℝ (f i) z) ∧
      HolderOnWith M α (fderiv ℝ (f i)) S)
    (hf : ∀ z ∈ S, Tendsto (fun p : ι × E => f p.1 p.2) (l ×ˢ 𝓝 z) (𝓝 0)) :
    Tendsto (fun p : ι × E => fderiv ℝ (f p.1) p.2) (l ×ˢ 𝓝 x) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R,hR,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hS
  have hpow : ContinuousAt (fun t : ℝ => (M:ℝ) * t ^ (α:ℝ)) 0 :=
    continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr α.coe_nonneg))
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, (M:ℝ)*t^(α:ℝ) < ε/4 :=
    (hpow.eventually (gt_mem_nhds (by
      simp only [Real.zero_rpow (show (α:ℝ) ≠ 0 by exact_mod_cast hp.ne'),mul_zero]
      positivity))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,hMt⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 R from
    Ioo_mem_nhdsGT hR).and hsmall).exists
  have ht0 := ht.1
  have hmem : {p : ι × E | ‖f p.1 p.2‖ < ε*t/8} ∈ l ×ˢ 𝓝ˢ (closedBall x R) := by
    apply (isCompact_closedBall x R).mem_prod_nhdsSet_of_forall
    intro z hz
    exact (hf z (hsub hz)).norm.eventually (gt_mem_nhds (by rw [norm_zero]; positivity))
  obtain ⟨A,hA,B,hB,hprod⟩ := mem_prod_iff.mp hmem
  have hb : closedBall x R ⊆ B := subset_of_mem_nhdsSet hB
  filter_upwards [prod_mem_prod (inter_mem hA hd) (closedBall_mem_nhds x ht0)]
    with p h
  obtain ⟨⟨hi,hdi,hhi⟩,hy⟩ := h
  have htR := closedBall_subset_closedBall (x := x) ht.2.le
  have hm (z : E) (hz : z ∈ closedBall x t) : ‖f p.1 z‖ < ε*t/8 :=
    hprod (show (p.1,z) ∈ A ×ˢ B from ⟨hi,hb (htR hz)⟩)
  have hdiff (z : E) (hz : z ∈ closedBall x t) :
      ‖fderiv ℝ (f p.1) z - fderiv ℝ (f p.1) x‖ ≤ ε/4 := by
    rw [← dist_eq_norm]
    exact (hhi.dist_le (hsub (htR hz)) (mem_of_mem_nhds hS)).trans
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (mem_closedBall.mp hz)
        α.coe_nonneg) M.coe_nonneg).trans hMt.le)
  have hx : x ∈ closedBall x t := mem_closedBall_self ht0.le
  have hnorm : ‖fderiv ℝ (f p.1) x‖ ≤ ε/2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro v hv
    have he : ‖x + t • v - x‖ = t := by
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht0,hv,mul_one]
    have hv' : x + t • v ∈ closedBall x t := by rw [mem_closedBall,dist_eq_norm,he]
    have hh := (convex_closedBall x t).norm_image_sub_le_of_norm_fderiv_le'
      (fun z hz => hdi _ (hsub (htR hz))) hdiff hx hv'
    rw [he,add_sub_cancel_left,map_smul] at hh
    have hu := norm_sub_le (f p.1 (x+t • v)) (f p.1 x)
    have hu' := norm_sub_le (f p.1 (x+t • v) - f p.1 x)
      (f p.1 (x+t • v) - f p.1 x - t • fderiv ℝ (f p.1) x v)
    rw [sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos ht0] at hu'
    apply le_of_mul_le_mul_left _ ht0
    linarith only [hu,hu',hh,hm _ hv',hm _ hx]
  rw [dist_zero_right]
  exact lt_of_le_of_lt (norm_le_norm_sub_add _ (fderiv ℝ (f p.1) x))
    (by linarith only [hε,hnorm,hdiff _ hy])

/-- Gain one order in a moving jet using a common local modulus at the next order. -/
theorem costaUniformJet_succ {n : ℕ} (hp : 0 < α) (hS : S ∈ 𝓝 x)
    (hd : ∀ᶠ i in l, (∀ z ∈ S, ContDiffAt ℝ ∞ (f i) z) ∧
      HolderOnWith M α (iteratedFDeriv ℝ (n+1) (f i)) S)
    (hf : ∀ z ∈ S, CostaMovingJet (l ×ˢ 𝓝 z) Prod.snd z n
      (fun p => f p.1) (fun _ => 0)) :
    CostaMovingJet (l ×ˢ 𝓝 x) Prod.snd x (n+1) (fun p => f p.1) (fun _ => 0) := by
  have h := hf x (mem_of_mem_nhds hS)
  refine ⟨h.1,h.2.1,fun k hk => ?_⟩
  rcases Nat.eq_or_lt_of_le hk with rfl | hlt
  · let e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F).symm
    have hz (j : ℕ) (z : E) : iteratedFDeriv ℝ j (fun _ : E => (0:F)) z = 0 := by
      cases j with
      | zero => simp
      | succ j => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]; rfl
    have ht : Tendsto (fun p : ι × E => fderiv ℝ (iteratedFDeriv ℝ n (f p.1)) p.2)
        (l ×ˢ 𝓝 x) (𝓝 0) := by
      apply costaUniformDerivative_limit (f := fun i => iteratedFDeriv ℝ n (f i))
        (M := M) hp hS
      · filter_upwards [hd] with i hi
        refine ⟨fun z hz => (hi.1 z hz).differentiableAt_iteratedFDeriv (m := n) (by norm_cast; exact WithTop.coe_lt_top _),?_⟩
        intro a ha b hb
        have hh := hi.2 a ha b hb
        rw [iteratedFDeriv_succ_eq_comp_left] at hh
        exact (e.isometry.edist_eq (fderiv ℝ (iteratedFDeriv ℝ n (f i)) a) (fderiv ℝ (iteratedFDeriv ℝ n (f i)) b)).symm.le.trans hh
      · intro z hmem
        simpa only [hz] using (hf z hmem).2.2 n le_rfl
    rw [hz]
    have hzero : e 0 = 0 := e.map_zero
    simpa only [Function.comp_def,iteratedFDeriv_succ_eq_comp_left, hzero] using
      e.continuous.continuousAt.tendsto.comp ht
  · exact h.2.2 k (Nat.le_of_lt_succ hlt)

/-- Local estimates may use different neighborhoods and constants at each order. -/
theorem costaUniformJet_all {m : ℕ} (hp : 0 < α) (hs : IsOpen S)
    (hf : ∀ z ∈ S, CostaMovingJet (l ×ˢ 𝓝 z) Prod.snd z m
      (fun p => f p.1) (fun _ => 0))
    (hb : ∀ n ≥ m, ∀ z ∈ S, ∃ U ∈ 𝓝 z, ∃ L : ℝ≥0,
      ∀ᶠ i in l, HolderOnWith L α (iteratedFDeriv ℝ (n+1) (f i)) U)
    (k : ℕ) : ∀ z ∈ S, CostaMovingJet (l ×ˢ 𝓝 z) Prod.snd z k
      (fun p => f p.1) (fun _ => 0) := by
  by_cases h : k ≤ m
  · exact fun z hz => (hf z hz).mono h
  have hk := Nat.le_of_not_ge h
  clear h
  induction k, hk using Nat.le_induction with
  | base => exact hf
  | succ n hn ih =>
    intro z hz
    obtain ⟨U,hU,L,hL⟩ := hb n hn z hz
    obtain ⟨A,hA,B,hB,hAB⟩ := mem_prod_iff.mp (hf z hz).2.1
    apply costaUniformJet_succ (M := L) hp (inter_mem (hs.mem_nhds hz) (inter_mem hU hB))
    · filter_upwards [hA,hL] with i hi hhi
      exact ⟨fun y hy => hAB (show (i,y) ∈ A ×ˢ B from ⟨hi,hy.2.2⟩),
        hhi.mono (fun _ hy => hy.2.1)⟩
    · exact fun y hy => ih y hy.1

end SteklovLean.Costa
