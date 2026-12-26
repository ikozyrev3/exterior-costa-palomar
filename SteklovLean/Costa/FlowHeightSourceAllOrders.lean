module

public import SteklovLean.Costa.FlowHeightLinearizedSource
public import SteklovLean.Costa.FlowHolderProduct

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric Set
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1500000
local notation "Grad" => (ℂ →L[ℝ] ℝ)
local notation "Hess" => (ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
local notation "Jet" => ((ℂ × ℝ) × Grad × Hess)
local instance localInstance_c7c445a3_1 : NormedAddCommGroup Grad := ContinuousLinearMap.toNormedAddCommGroup
local instance localInstance_c7c445a3_2 : NormedSpace ℝ Grad := ContinuousLinearMap.toNormedSpace
local instance localInstance_c7c445a3_3 : NormedAddCommGroup Hess := ContinuousLinearMap.toNormedAddCommGroup
local instance localInstance_c7c445a3_4 : NormedSpace ℝ Hess := ContinuousLinearMap.toNormedSpace

/-- The differentiated source of a smooth geometric height operator inherits
local two-point Hölder estimates at arbitrary finite order from the height jet. -/
theorem costaHeightLinearizedSource_local_holder_all_orders
    (n : ℕ) (K : ℂ × ℝ → Space) (u : ℂ → ℝ) (x v : ℂ)
    (α : ℝ≥0) (hα : α ≤ 1) (hk : ContDiffAt ℝ ∞ K (x,u x))
    (hi : Function.Injective (fderiv ℝ K (x,u x)))
    (hu : ContDiffAt ℝ (n+2) u x) (S : Set ℂ) (hS : S ∈ 𝓝 x) (C : ℝ≥0)
    (hU : HolderOnWith C α (iteratedFDeriv ℝ (n+2) u) S) :
    ∃ r : ℝ, 0 < r ∧ ∃ L : ℝ≥0,
      HolderOnWith L α (iteratedFDeriv ℝ n (costaHeightLinearizedSource K u v)) (ball x r) := by
  obtain ⟨rU,hrU,hall⟩ := costaIteratedFDeriv_local_holder_all u x (n+2) hu α hα S hS C hU
  obtain ⟨C0,h0⟩ := hall n (by omega)
  obtain ⟨C1,h1⟩ := hall (n+1) (by omega)
  obtain ⟨rI,hrI,CI,hI⟩ := costaIteratedFDeriv_lower_local_holder (id : ℂ → ℂ) x (n+1) n
    (by omega) (by fun_prop) α hα
  have huNat : ContDiffAt ℝ ((n+2 : ℕ) : ℕ∞ω) u x :=
    hu.of_le (by exact_mod_cast (show n+2 ≤ n+2 by omega))
  have hreg : {y | ContDiffAt ℝ ((n+2 : ℕ) : ℕ∞ω) u y} ∈ 𝓝 x :=
    huNat.eventually (by
      change ((((n+2 : ℕ) : ℕ∞) : ℕ∞ω) ≠ ((⊤ : ℕ∞) : ℕ∞ω))
      exact fun h => ENat.natCast_ne_top (n+2) (WithTop.coe_inj.mp h))
  let R := S ∩ ball x rU ∩ ball x rI ∩ {y | ContDiffAt ℝ ((n+2 : ℕ) : ℕ∞ω) u y}
  have hR : R ∈ 𝓝 x := inter_mem (inter_mem (inter_mem hS (ball_mem_nhds _ hrU))
    (ball_mem_nhds _ hrI)) hreg
  have hRS : R ⊆ S := fun y hy => hy.1.1.1
  have hRU : R ⊆ ball x rU := fun y hy => hy.1.1.2
  have hRI : R ⊆ ball x rI := fun y hy => hy.1.2
  have huR (y) (hy : y ∈ R) : ContDiffAt ℝ (n+2) u y :=
    (show ContDiffAt ℝ ((n+2 : ℕ) : ℕ∞ω) u y from hy.2).of_le (by exact_mod_cast (show n+2 ≤ n+2 by omega))
  have hgR (y) (hy : y ∈ R) : ContDiffAt ℝ n (fderiv ℝ u) y :=
    ((huR y hy).fderiv_right (m := n+1)
      (by push_cast; simp [add_assoc, show (2:ℕ∞ω) = 1+1 by norm_num])).of_le (by simp)
  have hhR (y) (hy : y ∈ R) : ContDiffAt ℝ n (fderiv ℝ (fderiv ℝ u)) y :=
    ((huR y hy).fderiv_right (m := n+1)
      (by push_cast; simp [add_assoc, show (2:ℕ∞ω) = 1+1 by norm_num])).fderiv_right (m := n) (by simp)
  have hgHolder : HolderOnWith C1 α (iteratedFDeriv ℝ n (fderiv ℝ u)) R :=
    costaIteratedFDeriv_fderiv_holder u n α C1 R (h1.mono hRU)
  have hh1 : HolderOnWith C α (iteratedFDeriv ℝ (n+1) (fderiv ℝ u)) R := by
    apply costaIteratedFDeriv_fderiv_holder u (n+1) α C R
    simpa [Nat.add_assoc] using hU.mono hRS
  have hhHolder : HolderOnWith C α (iteratedFDeriv ℝ n (fderiv ℝ (fderiv ℝ u))) R :=
    costaIteratedFDeriv_fderiv_holder (fderiv ℝ u) n α C R hh1
  let J : ℂ → Jet := fun y => ((y,u y),fderiv ℝ u y,fderiv ℝ (fderiv ℝ u) y)
  have hJ : ContDiffAt ℝ n J x := (contDiffAt_id.prodMk (hu.of_le (by simp))).prodMk
    (((hu.fderiv_right (m := n+1)
      (by push_cast; simp [add_assoc, show (2:ℕ∞ω) = 1+1 by norm_num])).of_le (by simp)).prodMk
      ((hu.fderiv_right (m := n+1)
      (by push_cast; simp [add_assoc, show (2:ℕ∞ω) = 1+1 by norm_num])).fderiv_right (m := n) (by simp)))
  have hJHolder : HolderOnWith (max (max CI C0) (max C1 C)) α (iteratedFDeriv ℝ n J) R := by
    apply costaIteratedFDeriv_prod_holder (fun y => (y,u y))
      (fun y => (fderiv ℝ u y,fderiv ℝ (fderiv ℝ u) y)) n α (max CI C0) (max C1 C) R
      (fun y hy => contDiffAt_id.prodMk ((huR y hy).of_le (by simp)))
      (fun y hy => (hgR y hy).prodMk (hhR y hy))
    · exact costaIteratedFDeriv_prod_holder id u n α CI C0 R (fun _ _ => contDiffAt_id)
        (fun y hy => (huR y hy).of_le (by simp)) (hI.mono hRI) (h0.mono hRU)
    · exact costaIteratedFDeriv_prod_holder (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u)) n α C1 C R
        hgR hhR hgHolder hhHolder
  let W : Jet → Jet := fun p => ((v,p.2.1 v),p.2.2 v,0)
  let Ψ : Jet → ℝ := fun p => -(fderiv ℝ (costaHeightJetOperator K) p (W p))
  have hW : ContDiffAt ℝ (n+1) W (J x) := by dsimp [W]; fun_prop
  have hD : ContDiffAt ℝ (n+1) (fderiv ℝ (costaHeightJetOperator K)) (J x) :=
    (costaHeight_smooth K x (u x) (fderiv ℝ u x) (fderiv ℝ (fderiv ℝ u) x) hk hi).fderiv_right
      (m := n+1) (by simp)
  have hΨ : ContDiffAt ℝ (n+1) Ψ (J x) := (hD.clm_apply hW).neg
  obtain ⟨r,hr,L,hL⟩ := costaIteratedFDeriv_smooth_comp_local_holder J Ψ x n α hα hJ hΨ
    R hR (max (max CI C0) (max C1 C)) hJHolder
  have heq : Ψ ∘ J = costaHeightLinearizedSource K u v := by funext y; rfl
  rw [← heq]
  exact ⟨r,hr,L,hL⟩

end SteklovLean.Costa
