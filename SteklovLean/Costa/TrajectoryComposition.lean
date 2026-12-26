module

public import SteklovLean.Costa.SmoothInverseCharts

@[expose] public section

/-! Smooth superposition on compact trajectory spaces for the Costa flow. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Metric
open scoped ContDiff Topology

variable {K E F : Type} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def costaTrajectoryApply :
    C(K, E →L[ℝ] F) →L[ℝ] C(K, E) →L[ℝ] C(K, F) := by
  let B : C(K, E →L[ℝ] F) →ₗ[ℝ] C(K, E) →ₗ[ℝ] C(K, F) :=
    { toFun := fun A =>
        { toFun := fun u => ⟨fun s => A s (u s), A.continuous.clm_apply u.continuous⟩
          map_add' := by intros; ext; simp
          map_smul' := by intros; ext; simp }
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
  refine LinearMap.mkContinuous₂ (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ)
    (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ)
    (E := C(K, E →L[ℝ] F)) (F := C(K, E)) (G := C(K, F)) B 1 fun A u => ?_
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro s
  exact ((A s).le_opNorm (u s)).trans (mul_le_mul (A.norm_coe_le_norm s)
    (u.norm_coe_le_norm s) (norm_nonneg _) (norm_nonneg A))

theorem costaTrajectory_hasFDerivAt (f : C(E,F)) (hf : ContDiff ℝ ∞ f) (u : C(K,E)) :
    HasFDerivAt (fun v : C(K,E) => f.comp v)
      (costaTrajectoryApply ((⟨fderiv ℝ f, hf.continuous_fderiv (by simp)⟩ :
        C(E, E →L[ℝ] F)).comp u)) u := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have h := (isCompact_range u.continuous).uniformContinuousAt_of_continuousAt
    (fderiv ℝ f) (fun _ _ => (hf.continuous_fderiv (by simp)).continuousAt)
    (dist_mem_uniformity hε)
  obtain ⟨δ,hδ,hd⟩ := mem_uniformity_dist.mp h
  filter_upwards [ball_mem_nhds u hδ] with v hv
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro s
  have hv' : v s ∈ ball (u s) δ := by
    rw [mem_ball, dist_eq_norm_sub]
    exact ((v-u).norm_coe_le_norm s).trans_lt (by rwa [mem_ball,dist_eq_norm_sub] at hv)
  have hb (z : E) (hz : z ∈ ball (u s) δ) : ‖fderiv ℝ f z - fderiv ℝ f (u s)‖ ≤ ε := by
    rw [← dist_eq_norm_sub, dist_comm]
    exact (hd (a := u s) (b := z) (by rwa [dist_comm]) ⟨s,rfl⟩).le
  exact ((convex_ball (u s) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z _ => (hf.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
    hb (mem_ball_self hδ) hv').trans (mul_le_mul_of_nonneg_left
      ((v-u).norm_coe_le_norm s) hε.le)

theorem costaTrajectory_contDiff (f : C(E,F)) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun v : C(K,E) => f.comp v) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing F with
  | zero => simpa using f.continuous_postcomp (X := K)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun u => (costaTrajectory_hasFDerivAt f hf u).differentiableAt, by simp, ?_⟩
    let g : C(E,E →L[ℝ] F) := ⟨fderiv ℝ f, hf.continuous_fderiv (by simp)⟩
    have he : fderiv ℝ (fun v : C(K,E) => f.comp v) =
        fun u => costaTrajectoryApply (g.comp u) :=
      funext fun u => (costaTrajectory_hasFDerivAt f hf u).fderiv
    rw [he]
    exact costaTrajectoryApply.contDiff.comp (ih g (hf.fderiv_right (by simp)))

/-- Continuous solution branches of the rescaled integral equation are smooth
at zero time. Centering the nonlinear term makes the chart derivative the identity. -/
theorem costaTrajectory_implicit [CompleteSpace F] (G : F → F) (hG : ContDiff ℝ ∞ G)
    (b : E → F) (hb : ContDiff ℝ ∞ b) (x : E) (u : E × ℝ → F)
    (hu : ContinuousAt u (x,0))
    (he : ∀ᶠ p in 𝓝 (x,(0:ℝ)), u p = b p.1 + p.2 • G (u p)) :
    ContDiffAt ℝ ∞ u (x,0) := by
  let a := u (x,0)
  let H := fun p : ℝ × F => (p.1, p.2 - p.1 • (G p.2 - G a))
  have hs : ContDiff ℝ ∞ H := by unfold H; fun_prop
  have hd : HasFDerivAt H (ContinuousLinearEquiv.refl ℝ (ℝ × F)).toContinuousLinearMap (0,a) := by
    have h₁ := hasFDerivAt_fst (𝕜 := ℝ) (p := ((0:ℝ),a))
    have h₂ := hasFDerivAt_snd (𝕜 := ℝ) (p := ((0:ℝ),a))
    have h := h₁.prodMk (h₂.sub (h₁.smul
      (((hG.differentiable (by simp) a).hasFDerivAt.comp ((0:ℝ),a) h₂).sub_const (G a))))
    convert h using 1 <;> try rfl
    ext p <;> simp
  obtain ⟨e,hx,heq,_,hi⟩ := exists_smooth_inverse_chart _ Set.univ isOpen_univ
    (Set.mem_univ _) hs.contDiffOn hd
  let g := fun p : E × ℝ => (p.2, b p.1 + p.2 • G a)
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have hc : ContinuousAt (fun p => (p.2,u p)) (x,(0:ℝ)) :=
    continuousAt_snd.prodMk hu
  have hh : ∀ᶠ p in 𝓝 (x,(0:ℝ)), e (p.2,u p) = g p ∧ (p.2,u p) ∈ e.source := by
    filter_upwards [he, hc.preimage_mem_nhds (e.open_source.mem_nhds hx)] with p hp hmem
    refine ⟨?_,hmem⟩
    rw [heq]
    simp only [H,g,Prod.mk.injEq,true_and,smul_sub]
    apply sub_eq_iff_eq_add.mpr
    calc
      _ = _ := hp
      _ = _ := by abel
  have ht : g (x,0) ∈ e.target := hh.self_of_nhds.1 ▸ e.map_source hx
  apply ((hi.contDiffAt (e.open_target.mem_nhds ht)).comp (x,0) hg.contDiffAt).snd.congr_of_eventuallyEq
  filter_upwards [hh] with p hp
  simp only [Function.comp_apply, ← hp.1, e.left_inv hp.2]


open scoped unitInterval
open MeasureTheory

def costaTrajectoryIntegral [CompleteSpace E] : C(I,E) →L[ℝ] C(I,E) := by
  let r := Set.projIcc (0:ℝ) 1 zero_le_one
  have hc (u : C(I,E)) : Continuous (fun t => u (r t)) :=
    u.continuous.comp continuous_projIcc
  let L : C(I,E) →ₗ[ℝ] C(I,E) :=
    { toFun := fun u => ⟨fun s => ∫ t in (0:ℝ)..s.val, u (r t), by
        have h : Continuous (fun s => ∫ t in (0:ℝ)..s, u (r t)) :=
          continuous_iff_continuousAt.mpr fun s =>
            (intervalIntegral.integral_hasDerivAt_right ((hc u).intervalIntegrable 0 s)
              ((hc u).stronglyMeasurableAtFilter _ _) (hc u).continuousAt).continuousAt
        exact h.comp continuous_subtype_val⟩
      map_add' := by
        intro u v
        ext s
        exact intervalIntegral.integral_add ((hc u).intervalIntegrable 0 s.val)
          ((hc v).intervalIntegrable 0 s.val)
      map_smul' := by
        intro c u
        ext s
        exact intervalIntegral.integral_smul c (fun t => u (r t)) }
  refine L.mkContinuous 1 fun u => ?_
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg u)).mpr
  intro s
  exact (intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := s.val) (fun t _ => u.norm_coe_le_norm (r t))).trans
    (mul_le_of_le_one_right (norm_nonneg u) (by simpa [abs_of_nonneg s.property.1] using s.property.2))

def costaTrajectoryConst : E →L[ℝ] C(I,E) :=
  { toFun := ContinuousMap.const I
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
    cont := by fun_prop }

theorem costaTrajectory_solution_smooth [CompleteSpace E] (f : C(E,E))
    (hf : ContDiff ℝ ∞ f) (x : E) (u : E × ℝ → C(I,E))
    (hu : ContinuousAt u (x,0))
    (he : ∀ᶠ p in 𝓝 (x,(0:ℝ)), ∀ s : I, u p s = p.1 + p.2 •
      ∫ t in (0:ℝ)..s.val, f (u p (Set.projIcc 0 1 zero_le_one t))) :
    ContDiffAt ℝ ∞ (fun p => u p 1) (x,0) := by
  have h := costaTrajectory_implicit (fun v : C(I,E) => costaTrajectoryIntegral (f.comp v))
    (costaTrajectoryIntegral.contDiff.comp (costaTrajectory_contDiff f hf))
    costaTrajectoryConst (costaTrajectoryConst (E := E)).contDiff x u hu
    (he.mono fun _ hp => ContinuousMap.ext hp)
  exact (ContinuousMap.evalCLM (M := E) ℝ (1:I)).contDiff.contDiffAt.comp (x,0) h

end SteklovLean.Costa
