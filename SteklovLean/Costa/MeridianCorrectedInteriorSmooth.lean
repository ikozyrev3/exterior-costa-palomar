module

public import SteklovLean.Costa.FlowHeightAllOrderCoefficients
public import SteklovLean.Costa.FlowHeightDirectionalSecondHolder
public import SteklovLean.Costa.FlowHeightFourthHolder
public import SteklovLean.Costa.FlowHeightSourceAllOrders
public import SteklovLean.Costa.MeridianCorrectedInteriorThirdHolder
public import SteklovLean.Costa.MeridianCorrectedLinearThirdRegularity
public import SteklovLean.Costa.PlaneDirectionalRegularity

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric Set
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
local instance costaCorrectedAllOrdersInstance1 : NormedAddCommGroup (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance costaCorrectedAllOrdersInstance2 : NormedSpace ℝ (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance costaCorrectedAllOrdersInstance3 : NormedAddCommGroup (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance costaCorrectedAllOrdersInstance4 : NormedSpace ℝ (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

theorem costaLinearSolution_C1holder_gain_three_corrected (q : ℂ → ℝ × ℝ × ℝ) (F u : ℂ → ℝ)
    (x : ℂ) (α : ℝ≥0) (hα : α ≤ 1) (M c C : ℝ) (B : ℝ≥0)
    (hM : 0 < M) (hc : 0 < c) (hC : 0 < C)
    (hq : ContDiffAt ℝ 2 q x) (hF : ContDiffAt ℝ 1 F x)
    (S : Set ℂ) (hS : S ∈ 𝓝 x) (hqLip : LipschitzOnWith B q S)
    (hqbound : ∀ y ∈ S, ‖q y‖ ≤ M)
    (hellip : ∀ y ∈ S, ∀ ξ : ℝ × ℝ,
      c * (ξ.1^2+ξ.2^2) ≤ (q y).1*ξ.1^2+2*(q y).2.1*ξ.1*ξ.2+(q y).2.2*ξ.2^2 ∧
      (q y).1*ξ.1^2+2*(q y).2.1*ξ.1*ξ.2+(q y).2.2*ξ.2^2 ≤ C*(ξ.1^2+ξ.2^2))
    (he : ∀ y ∈ S, ContDiffAt ℝ 2 u y ∧
      costaLinearOperator q F y (fderiv ℝ (fderiv ℝ u) y) = 0)
    (KU KF : ℝ≥0) (hU : HolderOnWith KU α (fderiv ℝ (fderiv ℝ u)) S)
    (hFh : HolderOnWith KF α (iteratedFDeriv ℝ 1 F) S)
    (hαpos : 0 < α) (hα1 : (α:ℝ) < 1)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) :
    ContDiffAt ℝ 3 u x ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∃ L : ℝ≥0,
      HolderOnWith L α (iteratedFDeriv ℝ 3 u) (ball x ρ) := by
  have hgrad : HolderOnWith KF α (fderiv ℝ F) S := by
    have h := costaIteratedFDeriv_fderiv_holder F 0 α KF S hFh
    intro y hy z hz
    have hh := h y hy z hz
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      (continuousMultilinearCurryFin0 ℝ ℂ (ℂ →L[ℝ] ℝ)).symm.isometry.edist_eq] using hh
  have hU' : ∀ y ∈ S, ∀ z ∈ S,
      dist (fderiv ℝ (fderiv ℝ u) y) (fderiv ℝ (fderiv ℝ u) z) ≤ (KU:ℝ) * dist y z ^ (α:ℝ) :=
    fun y hy z hz => hU.dist_le hy hz
  have hF' : ∀ y ∈ S, ∀ z ∈ S,
      dist (fderiv ℝ F y) (fderiv ℝ F z) ≤ (KF:ℝ) * dist y z ^ (α:ℝ) :=
    fun y hy z hz => hgrad.dist_le hy hz
  exact ⟨costaLinearSolution_contDiffAt_three_corrected q F u x α hα KU KF M c C B
    KU.coe_nonneg KF.coe_nonneg hM hc hC hq hF S hS hqLip hqbound hellip he hU' hF' hαpos hα1 O,
    costaLinearSolution_third_holder_corrected q F u x α hα KU KF M c C B
    KU.coe_nonneg KF.coe_nonneg hM hc hC hq hF S hS hqLip hqbound hellip he hU' hF' hαpos hα1 O⟩

/-- Local Schauder bootstrap statement at a finite order. -/

def costaLinearBootstrapClaim_corrected (n : ℕ) : Prop :=
  ∀ (q : ℂ → ℝ × ℝ × ℝ) (F u : ℂ → ℝ) (x : ℂ) (α : ℝ≥0), α ≤ 1 →
  ∀ (M c C : ℝ) (B : ℝ≥0), 0 < M → 0 < c → 0 < C →
  ContDiffAt ℝ (n+2) q x → ContDiffAt ℝ (n+1) F x →
  ∀ (S : Set ℂ), S ∈ 𝓝 x → LipschitzOnWith B q S →
  (∀ y ∈ S, ‖q y‖ ≤ M) →
  (∀ y ∈ S, ∀ ξ : ℝ × ℝ,
      c * (ξ.1^2+ξ.2^2) ≤ (q y).1*ξ.1^2+2*(q y).2.1*ξ.1*ξ.2+(q y).2.2*ξ.2^2 ∧
      (q y).1*ξ.1^2+2*(q y).2.1*ξ.1*ξ.2+(q y).2.2*ξ.2^2 ≤ C*(ξ.1^2+ξ.2^2)) →
  (∀ y ∈ S, ContDiffAt ℝ 2 u y ∧ costaLinearOperator q F y (fderiv ℝ (fderiv ℝ u) y) = 0) →
  ∀ KU KF : ℝ≥0, HolderOnWith KU α (fderiv ℝ (fderiv ℝ u)) S →
  HolderOnWith KF α (iteratedFDeriv ℝ (n+1) F) S →
  0 < α → (α:ℝ) < 1 → GilbargTrudinger1983FlatObliqueSchauderHolder →
  ContDiffAt ℝ (n+3) u x ∧ ∃ r : ℝ, 0 < r ∧ ∃ L : ℝ≥0,
    HolderOnWith L α (iteratedFDeriv ℝ (n+3) u) (ball x r)


theorem costaLinearBootstrapClaim_zero_corrected : costaLinearBootstrapClaim_corrected 0 := by
  intro q F u x α hα M c C B hM hc hC hq hF S hS hqLip hqbound hellip he KU KF hU hFh hαpos hα1 O
  exact costaLinearSolution_C1holder_gain_three_corrected q F u x α hα M c C B hM hc hC hq hF
    S hS hqLip hqbound hellip he KU KF hU hFh hαpos hα1 O


theorem costaLinearBootstrapClaim_succ_corrected (n : ℕ) (ih : costaLinearBootstrapClaim_corrected n) :
    costaLinearBootstrapClaim_corrected (n+1) := by
  intro q F u x α hα M c C B hM hc hC hq hF S hS hqLip hqbound hellip he KU KF hU hFh hαpos hα1 O
  have hq₀ : ContDiffAt ℝ (n+2) q x := hq.of_le (by exact_mod_cast (show n+2 ≤ (n+1)+2 by omega))
  have hF₀ : ContDiffAt ℝ (n+1) F x := hF.of_le (by exact_mod_cast (show n+1 ≤ (n+1)+1 by omega))
  obtain ⟨rF,hrF,hallF⟩ := costaIteratedFDeriv_local_holder_all F x (n+2)
    (hF.of_le (by exact_mod_cast (show n+2 ≤ (n+1)+1 by omega))) α hα S hS KF (by simpa [Nat.add_assoc] using hFh)
  obtain ⟨KF0,hKF0⟩ := hallF (n+1) (by omega)
  let S₀ := S ∩ ball x rF
  have hS₀ : S₀ ∈ 𝓝 x := inter_mem hS (ball_mem_nhds _ hrF)
  have hS₀S : S₀ ⊆ S := inter_subset_left
  have hU0 := hU.mono hS₀S
  have hF0 : HolderOnWith KF0 α (iteratedFDeriv ℝ (n+1) F) S₀ := hKF0.mono inter_subset_right
  have hprev := ih q F u x α hα M c C B hM hc hC hq₀ hF₀ S₀ hS₀ (hqLip.mono hS₀S)
    (fun y hy => hqbound y (hS₀S hy)) (fun y hy => hellip y (hS₀S hy))
    (fun y hy => he y (hS₀S hy)) KU KF0 hU0 hF0 hαpos hα1 O
  obtain ⟨rU,hrU,KU',hU'⟩ := hprev.2
  let T := S ∩ ball x rU
  have hT : T ∈ 𝓝 x := inter_mem hS (ball_mem_nhds _ hrU)
  have hTS : T ⊆ S := inter_subset_left
  have hUT : HolderOnWith KU' α (iteratedFDeriv ℝ (n+3) u) T := hU'.mono inter_subset_right
  have hFT : HolderOnWith KF α (iteratedFDeriv ℝ (n+2) F) T := by
    simpa [Nat.add_assoc] using hFh.mono hTS
  have hq' : ContDiffAt ℝ (n+3) q x := hq.of_le (by exact_mod_cast (show n+3 ≤ (n+1)+2 by omega))
  have hF' : ContDiffAt ℝ (n+2) F x := hF.of_le (by exact_mod_cast (show n+2 ≤ (n+1)+1 by omega))
  have hdir (v : ℂ) : ContDiffAt ℝ (n+3) (fun y => fderiv ℝ u y v) x ∧
      ∃ r : ℝ, 0 < r ∧ ∃ L : ℝ≥0,
        HolderOnWith L α (iteratedFDeriv ℝ (n+3) (fun y => fderiv ℝ u y v)) (ball x r) := by
    let w := fun y => fderiv ℝ u y v
    let G := costaLinearDifferentiatedSource q F u v
    obtain ⟨rG,hrG,KG,hGHolder⟩ := costaLinearDifferentiatedSource_local_holder_all_orders
      (n+1) α hα q F u v x (hq'.of_le (by exact_mod_cast (show (n+1)+2 ≤ n+3 by omega)))
      (hF'.of_le (by exact_mod_cast (show (n+1)+1 ≤ n+2 by omega)))
      (hprev.1.of_le (by exact_mod_cast (show (n+1)+2 ≤ n+3 by omega)))
      T hT KU' KF hFT (by simpa [Nat.add_assoc] using hUT)
    obtain ⟨rD,hrD,hallU⟩ := costaIteratedFDeriv_local_holder_all u x (n+3)
      hprev.1 α hα T hT KU' hUT
    obtain ⟨K3,hK3⟩ := hallU 3 (by omega)
    have hG : ContDiffAt ℝ (n+1) G x := costaLinearDifferentiatedSource_contDiffAt (n+1) q F u v x
      (hq'.of_le (by exact_mod_cast (show (n+1)+1 ≤ n+3 by omega)))
      (hF'.of_le (by exact_mod_cast (show (n+1)+1 ≤ n+2 by omega)))
      (hprev.1.of_le (by exact_mod_cast (show (n+1)+2 ≤ n+3 by omega)))
    have hreg : {y | ContDiffAt ℝ 1 q y ∧ ContDiffAt ℝ 3 u y} ∈ 𝓝 x := by
      filter_upwards [(hq'.of_le (show (1:ℕ∞ω) ≤ n+3 by exact_mod_cast (show 1 ≤ n+3 by omega))).eventually (by norm_num),
        (hprev.1.of_le (show (3:ℕ∞ω) ≤ n+3 by exact_mod_cast (show 3 ≤ n+3 by omega))).eventually (by norm_num)] with y hqy huy
      exact ⟨hqy,huy⟩
    have hR : ((T ∩ ball x rG) ∩ ball x rD) ∩
        {y | ContDiffAt ℝ 1 q y ∧ ContDiffAt ℝ 3 u y} ∈ 𝓝 x :=
      inter_mem (inter_mem (inter_mem hT (ball_mem_nhds _ hrG)) (ball_mem_nhds _ hrD)) hreg
    obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp hR
    let R := ball x r
    have hRmem : R ∈ 𝓝 x := ball_mem_nhds _ hr
    have hRT : R ⊆ T := fun y hy => (hsub hy).1.1.1
    have hRS : R ⊆ S := fun y hy => hTS (hRT hy)
    have hu3 (y) (hy : y ∈ R) : ContDiffAt ℝ 3 u y := (hsub hy).2.2
    have hq1 (y) (hy : y ∈ R) : ContDiffAt ℝ 1 q y := (hsub hy).2.1
    have hw2 (y) (hy : y ∈ R) : ContDiffAt ℝ 2 w y :=
      ((hu3 y hy).fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
    have he' (y) (hy : y ∈ R) : costaLinearOperator q G y (fderiv ℝ (fderiv ℝ w) y) = 0 := by
      have hlocal : ∀ᶠ z in 𝓝 y,
          costaLinearPrincipal (q z) (fderiv ℝ (fderiv ℝ u) z) = F z := by
        filter_upwards [isOpen_ball.mem_nhds hy] with z hz
        exact sub_eq_zero.mp (he z (hRS hz)).2
      exact sub_eq_zero.mpr (costaLinear_differentiated_equation q F u y v (hq1 y hy) (hu3 y hy) hlocal)
    obtain ⟨LH,hH⟩ := costaHeight_directional_hessian_holder u v R α K3 hu3
      (hK3.mono (fun y hy => (hsub hy).1.2))
    have hGHolder' : HolderOnWith KG α (iteratedFDeriv ℝ (n+1) G) R :=
      hGHolder.mono (fun y hy => (hsub hy).1.1.2)
    exact ih q G w x α hα M c C B hM hc hC hq₀ hG R hRmem (hqLip.mono hRS)
      (fun y hy => hqbound y (hRS hy)) (fun y hy => hellip y (hRS hy))
      (fun y hy => ⟨hw2 y hy,he' y hy⟩) LH KG hH hGHolder' hαpos hα1 O
  have h1 := hdir 1
  have hI := hdir I
  have hfinal : ContDiffAt ℝ ((n+3)+1) u x :=
    costaHeight_succ_contDiffAt_of_directional (n+3) u x
      (hprev.1.of_le (by exact_mod_cast (show 1 ≤ n+3 by omega))) h1.1 hI.1
  obtain ⟨r1,hr1,K1,hK1⟩ := h1.2
  obtain ⟨r2,hr2,K2,hK2⟩ := hI.2
  have hfinalNat : ContDiffAt ℝ ((n+4 : ℕ) : ℕ∞ω) u x :=
    hfinal.of_le (by exact_mod_cast (show n+4 ≤ (n+3)+1 by omega))
  have hreg : {y | ContDiffAt ℝ ((n+3)+1) u y} ∈ 𝓝 x := by
    filter_upwards [hfinalNat.eventually (by
      change ((((n+4 : ℕ) : ℕ∞) : ℕ∞ω) ≠ ((⊤ : ℕ∞) : ℕ∞ω))
      exact fun h => ENat.natCast_ne_top (n+4) (WithTop.coe_inj.mp h))] with y hy
    exact hy.of_le (by exact_mod_cast (show (n+3)+1 ≤ n+4 by omega))
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (inter_mem (ball_mem_nhds _ hr1) (inter_mem (ball_mem_nhds _ hr2) hreg))
  obtain ⟨L,hL⟩ := costaHeight_succ_holder_of_directional (n+3) u (ball x r) α K1 K2
    (fun y hy => (hsub hy).2.2) (hK1.mono (fun y hy => (hsub hy).1))
    (hK2.mono (fun y hy => (hsub hy).2.1))
  constructor
  · exact hfinal.of_le (by exact_mod_cast (show (n+1)+3 ≤ (n+3)+1 by omega))
  · refine ⟨r,hr,L,?_⟩
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hL

/-- Interior Schauder bootstrap at every finite order. -/

theorem costaLinearBootstrapClaim_all_corrected (n : ℕ) : costaLinearBootstrapClaim_corrected n := by
  induction n with
  | zero => exact costaLinearBootstrapClaim_zero_corrected
  | succ n ih => exact costaLinearBootstrapClaim_succ_corrected n ih

/-- Smooth coefficients and source give an interior smooth solution, starting
from the stated C² and Hölder-Hessian hypotheses and the explicit Schauder input. -/

theorem costaHeight_interior_gain_order_corrected (n : ℕ) (K : ℂ × ℝ → Space) (u : ℂ → ℝ)
    (x : ℂ) (α : ℝ≥0) (hα : α ≤ 1) (M c C : ℝ) (B : ℝ≥0)
    (hM : 0 < M) (hc : 0 < c) (hC : 0 < C) (hu : ContDiffAt ℝ (n+3) u x)
    (S : Set ℂ) (hS : S ∈ 𝓝 x)
    (hgeom : ∀ y ∈ S, ContDiffAt ℝ ∞ K (y,u y) ∧ Function.Injective (fderiv ℝ K (y,u y)))
    (hqLip : LipschitzOnWith B (costaHeightCoefficients K u) S)
    (hqbound : ∀ y ∈ S, ‖costaHeightCoefficients K u y‖ ≤ M)
    (hellip : ∀ y ∈ S, ∀ ξ : ℝ × ℝ,
      let q := costaHeightCoefficients K u y
      c * (ξ.1^2+ξ.2^2) ≤ q.1*ξ.1^2+2*q.2.1*ξ.1*ξ.2+q.2.2*ξ.2^2 ∧
      q.1*ξ.1^2+2*q.2.1*ξ.1*ξ.2+q.2.2*ξ.2^2 ≤ C*(ξ.1^2+ξ.2^2))
    (he : ∀ y ∈ S, costaHeightOperator K (y,u y) (fderiv ℝ u y) (fderiv ℝ (fderiv ℝ u) y) = 0)
    (KU : ℝ≥0) (hU : HolderOnWith KU α (iteratedFDeriv ℝ (n+3) u) S)
    (hαpos : 0 < α) (hα1 : (α:ℝ) < 1)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) :
    ContDiffAt ℝ ((n+3)+1) u x ∧ ∃ r : ℝ, 0 < r ∧ ∃ L : ℝ≥0,
      HolderOnWith L α (iteratedFDeriv ℝ ((n+3)+1) u) (ball x r) := by
  let q := costaHeightCoefficients K u
  have hx : x ∈ S := mem_of_mem_nhds hS
  have hk := (hgeom x hx).1
  have hi := (hgeom x hx).2
  have hq : ContDiffAt ℝ (n+2) q x := costaHeightCoefficients_regular_order (n+2) K u x hk
    (hu.of_le (by exact_mod_cast (show (n+2)+1 ≤ n+3 by omega)))
  obtain ⟨rD,hrD,hall⟩ := costaIteratedFDeriv_local_holder_all u x (n+3) hu α hα S hS KU hU
  obtain ⟨K3,hK3⟩ := hall 3 (by omega)
  have hu3 : ContDiffAt ℝ 3 u x := hu.of_le (by exact_mod_cast (show 3 ≤ n+3 by omega))
  have hreg : {y | ContDiffAt ℝ 3 u y} ∈ 𝓝 x := hu3.eventually (by norm_num)
  have hdir (v : ℂ) : ContDiffAt ℝ (n+3) (fun y => fderiv ℝ u y v) x ∧
      ∃ r : ℝ, 0 < r ∧ ∃ L : ℝ≥0,
        HolderOnWith L α (iteratedFDeriv ℝ (n+3) (fun y => fderiv ℝ u y v)) (ball x r) := by
    let w := fun y => fderiv ℝ u y v
    let F := costaHeightLinearizedSource K u v
    have hF : ContDiffAt ℝ (n+1) F x := costaHeightLinearizedSource_regular_order (n+1) K u x v hk hi
      (hu.of_le (by exact_mod_cast (show (n+1)+2 ≤ n+3 by omega)))
    obtain ⟨rF,hrF,KF,hFHolder⟩ := costaHeightLinearizedSource_local_holder_all_orders (n+1) K u x v α hα hk hi
      (hu.of_le (by exact_mod_cast (show (n+1)+2 ≤ n+3 by omega))) S hS KU
      (by simpa [Nat.add_assoc] using hU)
    have hR : (S ∩ ball x rD ∩ ball x rF) ∩ {y | ContDiffAt ℝ 3 u y} ∈ 𝓝 x :=
      inter_mem (inter_mem (inter_mem hS (ball_mem_nhds _ hrD)) (ball_mem_nhds _ hrF)) hreg
    obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp hR
    let R := ball x r
    have hRmem : R ∈ 𝓝 x := ball_mem_nhds _ hr
    have hRS : R ⊆ S := fun y hy => (hsub hy).1.1.1
    have huR (y) (hy : y ∈ R) : ContDiffAt ℝ 3 u y := (hsub hy).2
    have hw2 (y) (hy : y ∈ R) : ContDiffAt ℝ 2 w y :=
      ((huR y hy).fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
    have he' (y) (hy : y ∈ R) : costaLinearOperator q F y (fderiv ℝ (fderiv ℝ w) y) = 0 := by
      have hlocal : ∀ᶠ z in 𝓝 y,
          costaHeightOperator K (z,u z) (fderiv ℝ u z) (fderiv ℝ (fderiv ℝ u) z) = 0 := by
        filter_upwards [isOpen_ball.mem_nhds hy] with z hz
        exact he z (hRS hz)
      have hh := costaHeightLinearizedSource_equation K u y v (hgeom y (hRS hy)).1
        (hgeom y (hRS hy)).2 (huR y hy) hlocal
      change costaLinearPrincipal (costaHeightCoefficients K u y) (fderiv ℝ (fderiv ℝ w) y) - F y = 0
      rw [costaLinearPrincipal_height,hh,sub_self]
    obtain ⟨LH,hH⟩ := costaHeight_directional_hessian_holder u v R α K3 huR
      (hK3.mono (fun y hy => (hsub hy).1.1.2))
    have hFH : HolderOnWith KF α (iteratedFDeriv ℝ (n+1) F) R :=
      hFHolder.mono (fun y hy => (hsub hy).1.2)
    exact costaLinearBootstrapClaim_all_corrected n q F w x α hα M c C B hM hc hC hq hF R hRmem
      (hqLip.mono hRS) (fun y hy => hqbound y (hRS hy)) (fun y hy => hellip y (hRS hy))
      (fun y hy => ⟨hw2 y hy,he' y hy⟩) LH KF hH hFH hαpos hα1 O
  have h1 := hdir 1
  have hI := hdir I
  have hfinal : ContDiffAt ℝ ((n+3)+1) u x :=
    costaHeight_succ_contDiffAt_of_directional (n+3) u x (hu.of_le (by exact_mod_cast (show 1 ≤ n+3 by omega))) h1.1 hI.1
  obtain ⟨r1,hr1,C1,hC1⟩ := h1.2
  obtain ⟨r2,hr2,C2,hC2⟩ := hI.2
  have hfinalNat : ContDiffAt ℝ ((n+4 : ℕ) : ℕ∞ω) u x :=
    hfinal.of_le (by exact_mod_cast (show n+4 ≤ (n+3)+1 by omega))
  have hreg' : {y | ContDiffAt ℝ ((n+3)+1) u y} ∈ 𝓝 x := by
    filter_upwards [hfinalNat.eventually (by
      change ((((n+4 : ℕ) : ℕ∞) : ℕ∞ω) ≠ ((⊤ : ℕ∞) : ℕ∞ω))
      exact fun h => ENat.natCast_ne_top (n+4) (WithTop.coe_inj.mp h))] with y hy
    exact hy.of_le (by exact_mod_cast (show (n+3)+1 ≤ n+4 by omega))
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (inter_mem (ball_mem_nhds _ hr1) (inter_mem (ball_mem_nhds _ hr2) hreg'))
  obtain ⟨L,hL⟩ := costaHeight_succ_holder_of_directional (n+3) u (ball x r) α C1 C2
    (fun y hy => (hsub hy).2.2) (hC1.mono (fun y hy => (hsub hy).1))
    (hC2.mono (fun y hy => (hsub hy).2.1))
  exact ⟨hfinal,r,hr,L,hL⟩

/-- A C³,α solution of the geometric height equation is smooth in the interior,
under the displayed local geometry, ellipticity, and explicit Schauder hypotheses. -/

theorem costaHeight_smooth_interior_corrected (K : ℂ × ℝ → Space) (u : ℂ → ℝ)
    (x : ℂ) (α : ℝ≥0) (hα : α ≤ 1) (M c C : ℝ) (B : ℝ≥0)
    (hM : 0 < M) (hc : 0 < c) (hC : 0 < C) (hu : ContDiffAt ℝ 3 u x)
    (S : Set ℂ) (hS : S ∈ 𝓝 x)
    (hgeom : ∀ y ∈ S, ContDiffAt ℝ ∞ K (y,u y) ∧ Function.Injective (fderiv ℝ K (y,u y)))
    (hqLip : LipschitzOnWith B (costaHeightCoefficients K u) S)
    (hqbound : ∀ y ∈ S, ‖costaHeightCoefficients K u y‖ ≤ M)
    (hellip : ∀ y ∈ S, ∀ ξ : ℝ × ℝ,
      let q := costaHeightCoefficients K u y
      c * (ξ.1^2+ξ.2^2) ≤ q.1*ξ.1^2+2*q.2.1*ξ.1*ξ.2+q.2.2*ξ.2^2 ∧
      q.1*ξ.1^2+2*q.2.1*ξ.1*ξ.2+q.2.2*ξ.2^2 ≤ C*(ξ.1^2+ξ.2^2))
    (he : ∀ y ∈ S, costaHeightOperator K (y,u y) (fderiv ℝ u y) (fderiv ℝ (fderiv ℝ u) y) = 0)
    (KU : ℝ≥0) (hU : HolderOnWith KU α (iteratedFDeriv ℝ 3 u) S)
    (hαpos : 0 < α) (hα1 : (α:ℝ) < 1)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) : ContDiffAt ℝ ∞ u x := by
  have hall (n : ℕ) : ContDiffAt ℝ (n+3) u x ∧ ∃ r : ℝ, 0 < r ∧ ∃ L : ℝ≥0,
      HolderOnWith L α (iteratedFDeriv ℝ (n+3) u) (ball x r) := by
    induction n with
    | zero =>
      obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp hS
      exact ⟨hu,r,hr,KU,hU.mono hsub⟩
    | succ n ih =>
      obtain ⟨r,hr,L,hL⟩ := ih.2
      let T := S ∩ ball x r
      have hT : T ∈ 𝓝 x := inter_mem hS (ball_mem_nhds _ hr)
      have hTS : T ⊆ S := inter_subset_left
      have hh := costaHeight_interior_gain_order_corrected n K u x α hα M c C B hM hc hC ih.1 T hT
        (fun y hy => hgeom y (hTS hy)) (hqLip.mono hTS)
        (fun y hy => hqbound y (hTS hy)) (fun y hy => hellip y (hTS hy))
        (fun y hy => he y (hTS hy)) L (hL.mono inter_subset_right) hαpos hα1 O
      constructor
      · exact hh.1.of_le (by exact_mod_cast (show (n+1)+3 ≤ (n+3)+1 by omega))
      · obtain ⟨ρ,hρ,L',hL'⟩ := hh.2
        refine ⟨ρ,hρ,L',?_⟩
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hL'
  apply contDiffAt_infty.mpr
  intro n
  exact (hall n).1.of_le (by exact_mod_cast (show n ≤ n+3 by omega))

/-- The actual small Costa height solution is smooth at every regular interior
point, with the Schauder estimates, embeddedness and the absence of an equivariant kernel as premises. -/

theorem costaMeridian_height_smooth_interior_corrected (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (H : HoffmanMeeks1985CostaEmbeddedness)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (α : ℝ≥0) (hα : 0 < α) (hα1 : (α:ℝ) < 1) :
    ∃ s > 0, ∀ ε (hε : 0 < ε) (u : CostaPhysicalHoleWeightedSource H ε hε α),
      ‖u‖ < s →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε α u x.val +
          costaRegularCarrierResidual D H ε hε α u x = 0) →
      ∀ x : costaPhysicalHoleInteriorLift ε, x.val ∈ costaRegularParameters →
        ContDiffAt ℝ ∞ (costaTimeReading H ε hε α u) x.val := by
  obtain ⟨s1,hs1,hc3⟩ := costaMeridian_height_contDiffAt_three_corrected D ha H O α hα hα1
  obtain ⟨s2,hs2,hthird⟩ := costaMeridian_height_third_holder_corrected D ha H O α hα hα1
  obtain ⟨s3,hs3,heq⟩ := costaMeridian_height_equation D ha H α
  let s := min s1 (min s2 s3)
  have hs : 0 < s := by dsimp [s]; positivity
  refine ⟨s,hs,?_⟩
  intro ε hε u hu he x hx
  have h1 : ‖u‖ < s1 := hu.trans_le (min_le_left _ _)
  have h2 : ‖u‖ < s2 := hu.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : ‖u‖ < s3 := hu.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let f := costaTimeReading H ε hε α u
  let K := costaArticleSectionKernel D
  have hf := hc3 ε hε u h1 he x hx
  obtain ⟨r1,hr1,L,hL⟩ := hthird ε hε u h2 he x hx
  obtain ⟨r2,M,c,C,B,hr2,hM,hc,hC,hbounds⟩ := costaArticle_height_coefficients D ha H ε hε α u x hx
  have hb := hbounds 0 (by simpa using hr2.le)
  let S := ball x.val r1 ∩ closedBall x.val r2 ∩ costaPhysicalHoleInteriorLift ε ∩ costaRegularParameters
  have hS : S ∈ 𝓝 x.val :=
    inter_mem (inter_mem (inter_mem (ball_mem_nhds _ hr1) (closedBall_mem_nhds _ hr2))
      ((costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds x.property))
      (isOpen_costaRegularParameters.mem_nhds hx)
  have hgeom (y) (hy : y ∈ S) : ContDiffAt ℝ ∞ K (y,f y) ∧ Function.Injective (fderiv ℝ K (y,f y)) := by
    have hn := costaMeridian_lift_nonzero D ha H ε hε ⟨y,hy.1.2⟩ hy.2
    exact ⟨costaArticleSectionKernel_smooth D ha hy.2 hn _,
      costaArticleSectionKernel_injective D ha hy.2 hn _⟩
  have hqLip : LipschitzOnWith B (costaHeightCoefficients K f) S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    simpa using hb.1.dist_le_mul y hy.1.1.2 z hz.1.1.2
  have hqbound (y) (hy : y ∈ S) : ‖costaHeightCoefficients K f y‖ ≤ M := by
    simpa using (hb.2 y hy.1.1.2).1
  have hellip (y) (hy : y ∈ S) (ξ : ℝ × ℝ) :
      let q := costaHeightCoefficients K f y
      c*(ξ.1^2+ξ.2^2) ≤ q.1*ξ.1^2+2*q.2.1*ξ.1*ξ.2+q.2.2*ξ.2^2 ∧
      q.1*ξ.1^2+2*q.2.1*ξ.1*ξ.2+q.2.2*ξ.2^2 ≤ C*(ξ.1^2+ξ.2^2) := by
    simpa using (hb.2 y hy.1.1.2).2 ξ
  have hsolution (y) (hy : y ∈ S) :
      costaHeightOperator K (y,f y) (fderiv ℝ f y) (fderiv ℝ (fderiv ℝ f) y) = 0 :=
    (heq ε hε u h3 he y hy.1.2 hy.2).2
  have hαle : α ≤ 1 := by exact_mod_cast hα1.le
  exact costaHeight_smooth_interior_corrected K f x.val α hαle M c C B hM hc hC hf S hS hgeom hqLip
    hqbound hellip hsolution L (hL.mono (fun y hy => hy.1.1.1)) hα hα1 O


end SteklovLean.Costa
