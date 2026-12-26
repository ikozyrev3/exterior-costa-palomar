module

public import SteklovLean.Costa.FlowHeightFlatHolder
public import SteklovLean.Costa.FlowLinearSmoothSource

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Complex Filter Metric Set Asymptotics
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1500000

/-- Every derivative below the differentiability order is locally Hölder, for every
exponent in `[0,1]`. -/
theorem costaIteratedFDeriv_lower_local_holder {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : E → F) (x : E) (n k : ℕ) (hk : k < n) (hu : ContDiffAt ℝ n u x)
    (α : ℝ≥0) (hα : α ≤ 1) :
    ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ≥0,
      HolderOnWith K α (iteratedFDeriv ℝ k u) (ball x r) := by
  obtain ⟨r,hr,K,hK⟩ := costaIteratedFDeriv_lower_local_lipschitz u x n k hk hu
  let S := closedBall x r ∩ ball x (1/2)
  have hS : S ∈ 𝓝 x := inter_mem (closedBall_mem_nhds _ hr) (ball_mem_nhds _ (by norm_num))
  obtain ⟨ρ,hρ,hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp hS
  have hdiam : ∀ y ∈ ball x ρ, ∀ z ∈ ball x ρ, edist y z ≤ ((1:ℝ≥0):ENNReal) := by
    intro y hy z hz
    have hy' := mem_ball.mp (hsub hy).2
    have hz' := mem_ball.mp (hsub hz).2
    have h := dist_triangle y x z
    rw [dist_comm x z] at h
    rw [edist_dist]
    exact_mod_cast (ENNReal.ofReal_le_ofReal (show dist y z ≤ 1 by linarith))
  have hLip := hK.mono (fun y hy => (hsub hy).1)
  refine ⟨ρ,hρ,K,?_⟩
  simpa using hLip.holderOnWith.of_le (D := 1) hdiam hα

/-- A single neighborhood controls all derivatives up to a finite order. -/
theorem costaIteratedFDeriv_local_holder_all {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : E → F) (x : E) (n : ℕ) (hu : ContDiffAt ℝ n u x)
    (α : ℝ≥0) (hα : α ≤ 1) (S : Set E) (hS : S ∈ 𝓝 x) (K : ℝ≥0)
    (hU : HolderOnWith K α (iteratedFDeriv ℝ n u) S) :
    ∃ r : ℝ, 0 < r ∧ ∀ k ≤ n, ∃ L : ℝ≥0,
      HolderOnWith L α (iteratedFDeriv ℝ k u) (ball x r) := by
  have h (k : Fin (n+1)) : ∃ T : Set E, T ∈ 𝓝 x ∧ ∃ L : ℝ≥0,
      HolderOnWith L α (iteratedFDeriv ℝ k.val u) T := by
    by_cases hk : k.val = n
    · rw [hk]
      exact ⟨S,hS,K,hU⟩
    · have hk' : k.val < n := by have := k.isLt; omega
      obtain ⟨r,hr,L,hL⟩ := costaIteratedFDeriv_lower_local_holder u x n k.val hk' hu α hα
      exact ⟨ball x r,ball_mem_nhds _ hr,L,hL⟩
  choose T hT L hL using h
  have hAll : ∀ᶠ y in 𝓝 x, ∀ k : Fin (n+1), y ∈ T k :=
    Filter.eventually_all.mpr hT
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp hAll
  refine ⟨r,hr,?_⟩
  intro k hk
  let j : Fin (n+1) := ⟨k, by omega⟩
  exact ⟨L j,(hL j).mono (fun y hy => hsub hy j)⟩

/-- A local two-point Hölder estimate is a uniform big-O estimate near the diagonal. -/
theorem costaHolderOnWith_pair_isBigO {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) (α : ℝ≥0) (S : Set E) (hS : S ∈ 𝓝 x) (K : ℝ≥0)
    (hf : HolderOnWith K α f S) :
    (fun p : E × E => f p.1 - f p.2) =O[𝓝 (x,x)]
      (fun p => dist p.1 p.2 ^ (α : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound (K : ℝ)
  filter_upwards [prod_mem_nhds hS hS] with p hp
  simpa [Real.norm_eq_abs, Real.abs_rpow_of_nonneg, dist_nonneg, ← dist_eq_norm] using
    hf.dist_le hp.1 hp.2

/-- A uniform big-O estimate near the diagonal yields a two-point Hölder estimate
on a neighborhood; this differs from a pointwise estimate with one endpoint fixed. -/
theorem costaHolderOnWith_of_pair_isBigO {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) (α : ℝ≥0)
    (hf : (fun p : E × E => f p.1 - f p.2) =O[𝓝 (x,x)]
      (fun p => dist p.1 p.2 ^ (α : ℝ))) :
    ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ≥0, HolderOnWith K α f (ball x r) := by
  obtain ⟨C,hC⟩ := hf.bound
  obtain ⟨U,hU,V,hV,hsub⟩ := mem_nhds_prod_iff.mp hC
  obtain ⟨r,hr,hrsub⟩ := Metric.nhds_basis_ball.mem_iff.mp (inter_mem hU hV)
  refine ⟨r,hr,Real.toNNReal C,?_⟩
  apply costaHolderOnWith_of_dist_bound (ball x r) α C f
  intro y hy z hz
  have hh := hsub (show (y,z) ∈ U ×ˢ V from ⟨(hrsub hy).1,(hrsub hz).2⟩)
  simpa [Real.norm_eq_abs, Real.abs_rpow_of_nonneg, dist_nonneg, ← dist_eq_norm] using hh

/-- The finite-order chain rule transfers uniform two-point jet bounds to the
highest derivative of a composition. The assumptions are uniform near the diagonal. -/
theorem costaIteratedFDeriv_comp_pair_holder {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E → F) (g : F → G) (x : E) (n : ℕ) (α : ℝ≥0)
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g (f x))
    (hinner : ∀ k ≤ n, (fun p : E × E => iteratedFDeriv ℝ k f p.1 -
        iteratedFDeriv ℝ k f p.2) =O[𝓝 (x,x)] (fun p => dist p.1 p.2 ^ (α:ℝ)))
    (houter : ∀ k ≤ n, (fun p : E × E => iteratedFDeriv ℝ k g (f p.1) -
        iteratedFDeriv ℝ k g (f p.2)) =O[𝓝 (x,x)] (fun p => dist p.1 p.2 ^ (α:ℝ))) :
    ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ≥0,
      HolderOnWith K α (iteratedFDeriv ℝ n (g ∘ f)) (ball x r) := by
  let p₁ : E × E → FormalMultilinearSeries ℝ F G := fun p => ftaylorSeries ℝ g (f p.1)
  let p₂ : E × E → FormalMultilinearSeries ℝ F G := fun p => ftaylorSeries ℝ g (f p.2)
  let q₁ : E × E → FormalMultilinearSeries ℝ E F := fun p => ftaylorSeries ℝ f p.1
  let q₂ : E × E → FormalMultilinearSeries ℝ E F := fun p => ftaylorSeries ℝ f p.2
  have hfst : ContinuousAt (fun p : E × E => p.1) (x,x) := continuous_fst.continuousAt
  have hsnd : ContinuousAt (fun p : E × E => p.2) (x,x) := continuous_snd.continuousAt
  have hp_bdd : ∀ k ≤ n, (𝓝 (x,x)).IsBoundedUnder (· ≤ ·) (‖p₁ · k‖) := by
    intro k hk
    exact (((hg.continuousAt_iteratedFDeriv (by exact_mod_cast hk)).comp hf.continuousAt).comp hfst).norm.isBoundedUnder_le
  have hq₁_bdd : ∀ k ≤ n, (𝓝 (x,x)).IsBoundedUnder (· ≤ ·) (‖q₁ · k‖) := by
    intro k hk
    exact ((hf.continuousAt_iteratedFDeriv (by exact_mod_cast hk)).comp hfst).norm.isBoundedUnder_le
  have hq₂_bdd : ∀ k ≤ n, (𝓝 (x,x)).IsBoundedUnder (· ≤ ·) (‖q₂ · k‖) := by
    intro k hk
    exact ((hf.continuousAt_iteratedFDeriv (by exact_mod_cast hk)).comp hsnd).norm.isBoundedUnder_le
  have hbig := FormalMultilinearSeries.taylorComp_sub_taylorComp_isBigO
    hp_bdd houter hq₁_bdd hq₂_bdd hinner
  have hreg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ n f y ∧ ContDiffAt ℝ n g (f y) := by
    filter_upwards [hf.eventually (by simp), hf.continuousAt.eventually (hg.eventually (by simp))] with y hy hy'
    exact ⟨hy,hy'⟩
  have heq : (fun p : E × E => iteratedFDeriv ℝ n (g ∘ f) p.1 -
      iteratedFDeriv ℝ n (g ∘ f) p.2) =ᶠ[𝓝 (x,x)]
      (fun p => (p₁ p).taylorComp (q₁ p) n - (p₂ p).taylorComp (q₂ p) n) := by
    filter_upwards [hfst.tendsto.eventually hreg,hsnd.tendsto.eventually hreg] with p hp hp'
    rw [iteratedFDeriv_comp hp.2 hp.1 le_rfl,iteratedFDeriv_comp hp'.2 hp'.1 le_rfl]
  exact costaHolderOnWith_of_pair_isBigO _ x α (heq.trans_isBigO hbig)

/-- A C^{n+1} outer map preserves local two-point C^{n,α} regularity. -/
theorem costaIteratedFDeriv_smooth_comp_local_holder {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E → F) (g : F → G) (x : E) (n : ℕ) (α : ℝ≥0) (hα : α ≤ 1)
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ (n+1) g (f x))
    (S : Set E) (hS : S ∈ 𝓝 x) (K : ℝ≥0)
    (hU : HolderOnWith K α (iteratedFDeriv ℝ n f) S) :
    ∃ r : ℝ, 0 < r ∧ ∃ L : ℝ≥0,
      HolderOnWith L α (iteratedFDeriv ℝ n (g ∘ f)) (ball x r) := by
  obtain ⟨r,hr,hall⟩ := costaIteratedFDeriv_local_holder_all f x n hf α hα S hS K hU
  have hinner : ∀ k ≤ n, (fun p : E × E => iteratedFDeriv ℝ k f p.1 -
      iteratedFDeriv ℝ k f p.2) =O[𝓝 (x,x)] (fun p => dist p.1 p.2 ^ (α:ℝ)) := by
    intro k hk
    obtain ⟨L,hL⟩ := hall k hk
    exact costaHolderOnWith_pair_isBigO _ x α _ (ball_mem_nhds _ hr) L hL
  obtain ⟨L0,hL0⟩ := hall 0 (Nat.zero_le n)
  have hfholder : HolderOnWith L0 α f (ball x r) := by
    have hh : HolderOnWith (Real.toNNReal (L0:ℝ)) α f (ball x r) := by
      apply costaHolderOnWith_of_dist_bound (ball x r) α (L0:ℝ) f
      intro y hy z hz
      have h := hL0.dist_le hy hz
      simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, LinearIsometryEquiv.dist_map] using h
    simpa using hh
  have houter : ∀ k ≤ n, (fun p : E × E => iteratedFDeriv ℝ k g (f p.1) -
      iteratedFDeriv ℝ k g (f p.2)) =O[𝓝 (x,x)] (fun p => dist p.1 p.2 ^ (α:ℝ)) := by
    intro k hk
    obtain ⟨t,ht,B,hB⟩ := costaIteratedFDeriv_lower_local_lipschitz g (f x) (n+1) k (by omega) hg
    let T := ball x r ∩ f ⁻¹' closedBall (f x) t
    have hT : T ∈ 𝓝 x := inter_mem (ball_mem_nhds _ hr)
      (hf.continuousAt (closedBall_mem_nhds _ ht))
    have hcomp := hB.holderOnWith.comp (hfholder.mono (show T ⊆ ball x r from inter_subset_left))
      (show MapsTo f T (closedBall (f x) t) from fun y hy => hy.2)
    have hcomp' : HolderOnWith (B * L0) α ((iteratedFDeriv ℝ k g) ∘ f) T := by
      simpa using hcomp
    exact costaHolderOnWith_pair_isBigO _ x α T hT _ hcomp'
  exact costaIteratedFDeriv_comp_pair_holder f g x n α hf (hg.of_le (by exact_mod_cast (Nat.le_succ n))) hinner houter

/-- Hölder control of the next iterated derivative is equivalent, via currying,
to control of the iterated derivative of the Fréchet derivative. -/
theorem costaIteratedFDeriv_fderiv_holder {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (n : ℕ) (α K : ℝ≥0) (S : Set E)
    (hf : HolderOnWith K α (iteratedFDeriv ℝ (n+1) f) S) :
    HolderOnWith K α (iteratedFDeriv ℝ n (fderiv ℝ f)) S := by
  intro x hx y hy
  have h := hf x hx y hy
  rw [iteratedFDeriv_succ_eq_comp_right,iteratedFDeriv_succ_eq_comp_right] at h
  simp only [Function.comp_apply, (continuousMultilinearCurryRightEquiv' ℝ n E F).symm.isometry.edist_eq] at h
  exact h


end SteklovLean.Costa
