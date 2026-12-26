module

public import SteklovLean.Costa.ChallengeFlowRegularity
public import SteklovLean.Costa.TrajectoryComposition

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Filter Metric CostaChallenge
open scoped ContDiff Topology unitInterval

variable (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)

theorem costaChallenge_field_localize (x : Space) (hx : x ≠ 0) :
    ∃ f : C(Space,Space), ContDiff ℝ ∞ f ∧ ∀ y, dist y x < ‖x‖ / 3 → f y = D.field y := by
  have hn := norm_pos_iff.mpr hx
  let b : ContDiffBump x := ⟨‖x‖/3, ‖x‖/2, by positivity, by linarith⟩
  let g := fun y => b y • D.field y
  have hg : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y = 0
    · subst y
      apply (contDiffAt_const (c := (0:Space))).congr_of_eventuallyEq
      have h : b.rOut < dist 0 x := by simp [b,hx]
      filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually_const_lt h]
        with z hz
      change b.rOut < dist z x at hz
      simp [g,b.zero_of_le_dist hz.le]
    · exact b.contDiff.contDiffAt.smul (D.field_smooth.contDiffAt
        (eventually_ne_nhds hy))
  refine ⟨⟨g,hg.continuous⟩,hg,fun y hy => ?_⟩
  change b y • D.field y = _
  rw [b.one_of_mem_closedBall (mem_closedBall.mpr hy.le),one_smul]

include ha in
theorem costaChallengeJointFlow_smooth (p : Space × ℝ) (hp : p.1 ≠ 0) :
    ContDiffAt ℝ ∞ (costaChallengeJointFlow D) p := by
  apply costaChallengeJointFlow_of_zero D ha _ p hp
  intro x hx
  obtain ⟨f,hf,he⟩ := costaChallenge_field_localize D x hx
  let w : C((Space × ℝ) × I,Space) :=
    ⟨fun q => D.flow (q.2.val * q.1.2) q.1.1, by
      rw [ha.2.2.2.2.2.2.1]
      exact costaArticleCutoffFlowAmbientMap_continuous_variable_time (X := (Space × ℝ) × I) _ _ _ _ _ _
        (fun q => q.1.1) (fun q => q.2.val * q.1.2) (by fun_prop) (by fun_prop)⟩
  let u := w.curry
  have hsmall := u.continuous.continuousAt.preimage_mem_nhds
    (ball_mem_nhds (u (x,0)) (show 0 < ‖x‖/3 by exact div_pos (norm_pos_iff.mpr hx) (by norm_num)))
  have hs : ContDiffAt ℝ ∞ (fun q => u q 1) (x,0) := by
    apply costaTrajectory_solution_smooth f hf x u u.continuous.continuousAt
    filter_upwards [hsmall, continuous_fst.continuousAt.eventually_ne hx] with q hq hq0
    intro s
    let r := Set.projIcc (0:ℝ) 1 zero_le_one
    have hc : Continuous (fun t => q.2 • f (u q (r t))) :=
      (continuous_const (y := q.2)).smul (f.continuous.comp ((u q).continuous.comp (show Continuous r from continuous_projIcc)))
    have hd (t : ℝ) (ht : t ∈ Set.uIcc 0 s.val) :
        HasDerivAt (fun z => D.flow (z * q.2) q.1) (q.2 • f (u q (r t))) t := by
      rw [Set.uIcc_of_le s.property.1] at ht
      have ht' : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans s.property.2⟩
      have hh : dist (u q (r t)) x < ‖x‖/3 := by
        have h0 : u (x,0) (r t) = x := by
          change D.flow ((r t).val * 0) x = x
          rw [mul_zero,D.flow_zero x hx]
        conv_lhs => rhs; rw [← h0]
        rw [dist_eq_norm_sub]
        exact ((u q - u (x,0)).norm_coe_le_norm (r t)).trans_lt
          (by simpa only [Set.mem_preimage,mem_ball,dist_eq_norm_sub] using hq)
      rw [he _ hh,show r t = ⟨t,ht'⟩ from Set.projIcc_of_mem _ ht']
      have hm : HasDerivAt (fun z : ℝ => z * q.2) q.2 t := by
        simpa using (hasDerivAt_id' t).mul_const q.2
      exact (D.flow_ode q.1 hq0 (t*q.2)).scomp t hm
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
    rw [intervalIntegral.integral_smul,zero_mul,D.flow_zero q.1 hq0] at hi
    exact (eq_add_of_sub_eq' hi.symm)
  unfold costaChallengeJointFlow
  simpa [u,w] using hs

open Manifold
open scoped Manifold NNReal


end SteklovLean.Costa
