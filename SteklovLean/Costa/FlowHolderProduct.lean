module

public import SteklovLean.Costa.FlowHeightDirectionalAllOrders
public import SteklovLean.Costa.FlowHolderAllOrders
public import SteklovLean.Costa.FlowLinearDifferentiated

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Complex Filter Metric Set
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 300000

/-- Product jets retain a common Hölder estimate. -/
theorem costaIteratedFDeriv_prod_holder {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E → F) (g : E → G) (n : ℕ) (α K L : ℝ≥0) (S : Set E)
    (hf : ∀ x ∈ S, ContDiffAt ℝ n f x) (hg : ∀ x ∈ S, ContDiffAt ℝ n g x)
    (hF : HolderOnWith K α (iteratedFDeriv ℝ n f) S)
    (hG : HolderOnWith L α (iteratedFDeriv ℝ n g) S) :
    HolderOnWith (max K L) α (iteratedFDeriv ℝ n (fun x => (f x,g x))) S := by
  let P : (E [×n]→L[ℝ] F) × (E [×n]→L[ℝ] G) ≃ₗᵢ[ℝ] (E [×n]→L[ℝ] (F × G)) :=
    ContinuousMultilinearMap.prodL ℝ (fun _ : Fin n => E) F G
  have hj : HolderOnWith (max K L) α (fun x => (iteratedFDeriv ℝ n f x,iteratedFDeriv ℝ n g x)) S :=
    costaHolderOnWith_prod S α K L _ _ hF hG
  intro x hx y hy
  have hx' := iteratedFDeriv_prodMk (hf x hx) (hg x hx) (i := n) le_rfl
  have hy' := iteratedFDeriv_prodMk (hf y hy) (hg y hy) (i := n) le_rfl
  rw [hx',hy']
  change edist (P (iteratedFDeriv ℝ n f x,iteratedFDeriv ℝ n g x))
    (P (iteratedFDeriv ℝ n f y,iteratedFDeriv ℝ n g y)) ≤ _
  rw [P.isometry.edist_eq]
  exact hj x hx y hy

local instance localInstance_1e4b0227_1 : NormedAddCommGroup (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance localInstance_1e4b0227_2 : NormedSpace ℝ (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance localInstance_1e4b0227_3 : NormedAddCommGroup (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance localInstance_1e4b0227_4 : NormedSpace ℝ (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

/-- At any finite order the differentiated source has a local two-point Hölder
estimate, assuming Hölder control of the corresponding solution derivative. -/
theorem costaLinearDifferentiatedSource_local_holder_all_orders
    (n : ℕ) (α : ℝ≥0) (hα : α ≤ 1)
    (q : ℂ → ℝ × ℝ × ℝ) (F u : ℂ → ℝ) (v x : ℂ)
    (hq : ContDiffAt ℝ (n+2) q x) (hF : ContDiffAt ℝ (n+1) F x)
    (hu : ContDiffAt ℝ (n+2) u x) (S : Set ℂ) (hS : S ∈ 𝓝 x) (K KF : ℝ≥0)
    (hFHolder : HolderOnWith KF α (iteratedFDeriv ℝ (n+1) F) S)
    (hU : HolderOnWith K α (iteratedFDeriv ℝ (n+2) u) S) :
    ∃ r : ℝ, 0 < r ∧ ∃ L : ℝ≥0,
      HolderOnWith L α (iteratedFDeriv ℝ n (costaLinearDifferentiatedSource q F u v)) (ball x r) := by
  let A : ℂ → ℝ := fun y => fderiv ℝ F y v
  let B : ℂ → (ℝ × ℝ × ℝ) := fun y => fderiv ℝ q y v
  let C : ℂ → (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := fderiv ℝ (fderiv ℝ u)
  have hA : ContDiffAt ℝ n A x :=
    (hF.fderiv_right (m := n) (by simp)).clm_apply contDiffAt_const
  have hB1 : ContDiffAt ℝ (n+1) B x :=
    (hq.fderiv_right (m := n+1) (by push_cast; simp [add_assoc, show (2:ℕ∞ω) = 1+1 by norm_num])).clm_apply contDiffAt_const
  have hC : ContDiffAt ℝ n C x :=
    (hu.fderiv_right (m := n+1) (by push_cast; simp [add_assoc, show (2:ℕ∞ω) = 1+1 by norm_num])).fderiv_right (m := n) (by simp)
  obtain ⟨rB,hrB,KB,hKB⟩ := costaIteratedFDeriv_lower_local_holder B x (n+1) n (by omega) hB1 α hα
  have hC1 : HolderOnWith K α (iteratedFDeriv ℝ (n+1) (fderiv ℝ u)) S := by
    apply costaIteratedFDeriv_fderiv_holder u (n+1) α K S
    simpa [Nat.add_assoc] using hU
  have hCh : HolderOnWith K α (iteratedFDeriv ℝ n C) S :=
    costaIteratedFDeriv_fderiv_holder (fderiv ℝ u) n α K S hC1
  have hB : ContDiffAt ℝ n B x := hB1.of_le (by exact_mod_cast Nat.le_succ n)
  let R := S ∩ ball x rB ∩
    {y | ContDiffAt ℝ (n+1) F y ∧ ContDiffAt ℝ n A y ∧ ContDiffAt ℝ n B y ∧ ContDiffAt ℝ n C y}
  have hR : R ∈ 𝓝 x := by
    apply inter_mem (inter_mem hS (ball_mem_nhds _ hrB))
    filter_upwards [hF.eventually (by simp),hA.eventually (by simp),hB.eventually (by simp),hC.eventually (by simp)] with y hf ha hb hc
    exact ⟨hf,ha,hb,hc⟩
  have hRB : R ⊆ ball x rB := fun y hy => hy.1.2
  have hRS : R ⊆ S := fun y hy => hy.1.1
  have hregF : ∀ y ∈ R, ContDiffAt ℝ (n+1) F y := fun y hy => hy.2.1
  have hregA : ∀ y ∈ R, ContDiffAt ℝ n A y := fun y hy => hy.2.2.1
  have hregB : ∀ y ∈ R, ContDiffAt ℝ n B y := fun y hy => hy.2.2.2.1
  have hregC : ∀ y ∈ R, ContDiffAt ℝ n C y := fun y hy => hy.2.2.2.2
  obtain ⟨KA,hKA⟩ := costaHeight_directional_iterated_holder n F v R α KF hregF (hFHolder.mono hRS)
  let P := fun y => (A y,(B y,C y))
  have hBC : ContDiffAt ℝ n (fun y => (B y,C y)) x := hB.prodMk hC
  have hP : ContDiffAt ℝ n P x := hA.prodMk hBC
  have hPHolder : HolderOnWith (max KA (max KB K)) α (iteratedFDeriv ℝ n P) R := by
    apply costaIteratedFDeriv_prod_holder A (fun y => (B y,C y)) n α KA (max KB K) R hregA
      (fun y hy => (hregB y hy).prodMk (hregC y hy)) hKA
    exact costaIteratedFDeriv_prod_holder B C n α KB K R hregB hregC (hKB.mono hRB) (hCh.mono hRS)
  let Ψ : ℝ × ((ℝ × ℝ × ℝ) × (ℂ →L[ℝ] ℂ →L[ℝ] ℝ)) → ℝ :=
    fun p => p.1 - costaLinearPrincipal p.2.1 p.2.2
  have hΨ : ContDiff ℝ ∞ Ψ := by
    have hp : ContDiff ℝ ∞ (fun p : ℝ × ((ℝ × ℝ × ℝ) × (ℂ →L[ℝ] ℂ →L[ℝ] ℝ)) =>
        costaLinearPrincipal p.2.1 p.2.2) :=
      costaLinearPrincipal_smooth.comp (by fun_prop)
    exact contDiff_fst.sub hp
  obtain ⟨r,hr,L,hL⟩ := costaIteratedFDeriv_smooth_comp_local_holder P Ψ x n α hα hP
    (hΨ.contDiffAt.of_le (by simp)) R hR (max KA (max KB K)) hPHolder
  have heq : Ψ ∘ P = costaLinearDifferentiatedSource q F u v := by
    funext y
    rfl
  rw [← heq]
  exact ⟨r,hr,L,hL⟩

end SteklovLean.Costa
