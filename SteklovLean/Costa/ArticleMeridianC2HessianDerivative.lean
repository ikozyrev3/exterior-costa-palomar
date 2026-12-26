module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import SteklovLean.Costa.ArticleMeridianC2MovingHessian
public import SteklovLean.Costa.ArticleVerticalGraphHolder

@[expose] public section

/-!
# Fixed-source moving graph-kernel Hessian derivative

For a C² scalar graph speed and a C³ kernel, this gives the exact derivative at zero of
its spatial Hessian along the moving graph `x ↦ (x, t * u x)`. The formula separates
motion of the kernel evaluation point, motion of both tangent directions, and the graph
acceleration term.
-/

open Filter
open scoped Topology
namespace SteklovLean.Costa

set_option maxHeartbeats 3000000

theorem hasDerivAt_kernel_hessian_moving_graph_fixed_source
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : ℂ × ℝ → F) (u : ℂ → ℝ) (q : ℂ)
    (hu : ContDiffAt ℝ 2 u q)
    (hK : ContDiffAt ℝ 3 K (q, 0)) (v w : ℂ) :
    HasDerivAt
      (fun t : ℝ ↦ (iteratedFDeriv ℝ 2
        (fun x : ℂ ↦ K (x, t * u x)) q) ![v, w])
      ((fderiv ℝ (iteratedFDeriv ℝ 2 K) (q, 0) (0, u q)) ![(v, 0), (w, 0)] +
        (iteratedFDeriv ℝ 2 K (q, 0)) ![(0, fderiv ℝ u q v), (w, 0)] +
        (iteratedFDeriv ℝ 2 K (q, 0)) ![(v, 0), (0, fderiv ℝ u q w)] +
        fderiv ℝ K (q, 0) (0, (iteratedFDeriv ℝ 2 u q) ![v, w])) 0 := by
  let P (t : ℝ) (x : ℂ) : ℂ × ℝ := (x, t * u x)
  let Q (t : ℝ) : ℂ × ℝ := (q, t * u q)
  let H (t : ℝ) : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ ℂ × ℝ) F :=
    iteratedFDeriv ℝ 2 K (Q t)
  let B₁ (t : ℝ) : ℂ × ℝ := (v, t * fderiv ℝ u q v)
  let B₂ (t : ℝ) : ℂ × ℝ := (w, t * fderiv ℝ u q w)
  let V (t : ℝ) : Fin 2 → ℂ × ℝ := ![B₁ t, B₂ t]
  let J₁ (t : ℝ) : F := H t ![B₁ t, B₂ t]
  let C (t : ℝ) : F := fderiv ℝ K (Q t) (0, (iteratedFDeriv ℝ 2 u q) ![v, w])
  let J₂ (t : ℝ) : F := t • C t
  have huDiff : DifferentiableAt ℝ u q := hu.differentiableAt (by norm_num)
  have hQ : HasDerivAt Q (0, u q) 0 := by
    dsimp [Q]
    simpa using (hasDerivAt_const (0 : ℝ) q).prodMk
      ((hasDerivAt_id (0 : ℝ)).mul_const (u q))
  have hQbase : Q 0 = (q, 0) := by simp [Q]
  have hKtwo : ContDiffAt ℝ 1 (iteratedFDeriv ℝ 2 K) (q, 0) :=
    hK.iteratedFDeriv_right (by norm_num)
  have hKtwoD : HasFDerivAt (iteratedFDeriv ℝ 2 K)
      (fderiv ℝ (iteratedFDeriv ℝ 2 K) (q, 0)) (q, 0) :=
    (hKtwo.differentiableAt (by norm_num)).hasFDerivAt
  have hKtwoAtQ : HasFDerivAt (iteratedFDeriv ℝ 2 K)
      (fderiv ℝ (iteratedFDeriv ℝ 2 K) (Q 0)) (Q 0) := by
    rw [hQbase]
    exact hKtwoD
  have hHraw := hKtwoAtQ.comp_hasDerivAt 0 hQ
  have hB₁ : HasDerivAt B₁ (0, fderiv ℝ u q v) 0 := by
    dsimp [B₁]
    simpa using (hasDerivAt_const (0 : ℝ) v).prodMk
      ((hasDerivAt_id (0 : ℝ)).mul_const (fderiv ℝ u q v))
  have hB₂ : HasDerivAt B₂ (0, fderiv ℝ u q w) 0 := by
    dsimp [B₂]
    simpa using (hasDerivAt_const (0 : ℝ) w).prodMk
      ((hasDerivAt_id (0 : ℝ)).mul_const (fderiv ℝ u q w))
  have hV : ∀ i : Fin 2, HasDerivAt (fun t : ℝ ↦ V t i)
      (![(0, fderiv ℝ u q v), (0, fderiv ℝ u q w)] i) 0 := by
    intro i
    fin_cases i
    · simpa [V] using hB₁
    · simpa [V] using hB₂
  have hJ₁ : HasDerivAt J₁
      ((fderiv ℝ (iteratedFDeriv ℝ 2 K) (q, 0) (0, u q)) ![(v, 0), (w, 0)] +
        (iteratedFDeriv ℝ 2 K (q, 0)) ![(0, fderiv ℝ u q v), (w, 0)] +
        (iteratedFDeriv ℝ 2 K (q, 0)) ![(v, 0), (0, fderiv ℝ u q w)]) 0 := by
    have h := hHraw.hasFDerivAt.continuousMultilinearMap_apply
      (g := fun i t ↦ V t i)
      (fun i ↦ (hV i).hasFDerivAt)
    have h' := h.hasDerivAt
    have hu0 : Function.update ![(v, 0), (w, 0)] 0 (0, fderiv ℝ u q v) =
        ![(0, fderiv ℝ u q v), (w, 0)] := by
      funext i
      fin_cases i <;> rfl
    have hu1 : Function.update ![(v, 0), (w, 0)] 1 (0, fderiv ℝ u q w) =
        ![(v, 0), (0, fderiv ℝ u q w)] := by
      funext i
      fin_cases i <;> rfl
    simpa [J₁, H, V, B₁, B₂, hQbase, hu0, hu1, Fin.sum_univ_two, add_assoc] using h'
  have hKone : ContDiffAt ℝ 1 (fderiv ℝ K) (q, 0) := hK.fderiv_right (by norm_num)
  have hKoneAtQ : ContinuousAt (fderiv ℝ K) (Q 0) := by
    rw [hQbase]
    exact hKone.continuousAt
  have hQcont : ContinuousAt Q 0 := hQ.continuousAt
  have hKoneQ : ContinuousAt (fun t : ℝ ↦ fderiv ℝ K (Q t)) 0 :=
    hKoneAtQ.comp hQcont
  have hC : ContinuousAt C 0 := by
    dsimp [C]
    exact hKoneQ.clm_apply continuousAt_const
  have hJ₂ : HasDerivAt J₂
      (fderiv ℝ K (q, 0) (0, (iteratedFDeriv ℝ 2 u q) ![v, w])) 0 := by
    dsimp [J₂]
    convert hasDerivAt_id_smul_continuousAt C hC using 1
    simp [C, Q]
  have hform : ∀ᶠ t : ℝ in 𝓝 0,
      (iteratedFDeriv ℝ 2 (fun x : ℂ ↦ K (x, t * u x)) q) ![v, w] =
        J₁ t + J₂ t := by
    have huNear : ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ 2 u q := Filter.Eventually.of_forall (fun _ ↦ hu)
    have hKNear : ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ 3 K (Q t) := by
      exact hQcont.tendsto.eventually (by simpa [Q] using hK.eventually (by norm_num))
    filter_upwards [huNear, hKNear] with t hUt hKt
    have hP : ContDiffAt ℝ 2 (P t) q := by
      dsimp [P]
      exact contDiffAt_id.prodMk (contDiffAt_const.mul hUt)
    have hA : fderiv ℝ (P t) q =
        (ContinuousLinearMap.id ℝ ℂ).prod (t • fderiv ℝ u q) := by
      have hsecond := (hasFDerivAt_id q).prodMk (huDiff.hasFDerivAt.const_mul t)
      have hsecond' : HasFDerivAt (P t)
          ((ContinuousLinearMap.id ℝ ℂ).prod (t • fderiv ℝ u q)) q := by
        simpa [P] using hsecond
      exact hsecond'.fderiv
    have hB : iteratedFDeriv ℝ 2 (P t) q =
        t • (0 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ ℂ) ℂ).prod
          (iteratedFDeriv ℝ 2 u q) := by
      have hfirst : ContDiffAt ℝ 2 (fun x : ℂ ↦ x) q := contDiffAt_id
      have hsecond : ContDiffAt ℝ 2 (fun x : ℂ ↦ t * u x) q :=
        contDiffAt_const.mul hUt
      rw [show P t = (fun x : ℂ ↦ (x, t * u x)) by rfl]
      have hprod := iteratedFDeriv_prodMk hfirst hsecond (i := 2) (by norm_num)
      rw [hprod]
      have hid : iteratedFDeriv ℝ 2 (fun x : ℂ ↦ x) q = 0 := by
        have hfid : fderiv ℝ (fun x : ℂ ↦ x) =
            (fun _ : ℂ ↦ ContinuousLinearMap.id ℝ ℂ) := by
          funext x
          simp
        ext m
        rw [iteratedFDeriv_two_apply, hfid]
        simp
      have hu2 : iteratedFDeriv ℝ 2 (fun x : ℂ ↦ t * u x) q =
          t • iteratedFDeriv ℝ 2 u q := by
        have hfun : (fun x : ℂ ↦ t * u x) = t • u := by
          funext x
          simp [smul_eq_mul]
        rw [hfun]
        exact iteratedFDeriv_const_smul_apply (i := 2) hUt
      rw [hid, hu2]
      apply ContinuousMultilinearMap.ext
      intro m
      simp [ContinuousMultilinearMap.prod_apply, smul_eq_mul]
    have hchain := SteklovLean.Costa.iteratedFDeriv_two_comp_chain_rule K (P t) q
      (hKt.of_le (by norm_num)) hP
    have hAv (a : ℂ) : fderiv ℝ (P t) q a = (a, t * fderiv ℝ u q a) := by
      rw [hA]
      simp [ContinuousLinearMap.prod_apply, smul_eq_mul]
    have hBapp :
        (t • (0 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ ℂ) ℂ).prod
          (iteratedFDeriv ℝ 2 u q)) ![v, w] =
        t • (0, (iteratedFDeriv ℝ 2 u q) ![v, w]) := by
      simp [ContinuousMultilinearMap.prod_apply]
    have hfirst :
        ((iteratedFDeriv ℝ 2 K (P t q)).compContinuousLinearMap
          (fun _ : Fin 2 ↦ fderiv ℝ (P t) q)) ![v, w] =
          iteratedFDeriv ℝ 2 K (q, t * u q) ![(v, t * fderiv ℝ u q v),
            (w, t * fderiv ℝ u q w)] := by
      rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
      apply congrArg (iteratedFDeriv ℝ 2 K (P t q))
      funext i
      fin_cases i <;> simp [hAv]
    have hsecond :
        (fderiv ℝ K (P t q)) ((iteratedFDeriv ℝ 2 (P t) q) ![v, w]) =
          t • (fderiv ℝ K (P t q) (0, (iteratedFDeriv ℝ 2 u q) ![v, w])) := by
      rw [hB, hBapp, map_smul]
    have hcompose : (fun x : ℂ ↦ K (x, t * u x)) = K ∘ P t := by
      funext x
      rfl
    rw [hcompose, hchain]
    change
      ((iteratedFDeriv ℝ 2 K (P t q)).compContinuousLinearMap
        (fun _ : Fin 2 ↦ fderiv ℝ (P t) q)) ![v, w] +
        (fderiv ℝ K (P t q)).compContinuousMultilinearMap
          (iteratedFDeriv ℝ 2 (P t) q) ![v, w] = _
    rw [hfirst]
    simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
    rw [hsecond]
  have hsum : HasDerivAt (fun t : ℝ ↦ J₁ t + J₂ t)
      ((fderiv ℝ (iteratedFDeriv ℝ 2 K) (q, 0) (0, u q)) ![(v, 0), (w, 0)] +
        (iteratedFDeriv ℝ 2 K (q, 0)) ![(0, fderiv ℝ u q v), (w, 0)] +
        (iteratedFDeriv ℝ 2 K (q, 0)) ![(v, 0), (0, fderiv ℝ u q w)] +
        fderiv ℝ K (q, 0) (0, (iteratedFDeriv ℝ 2 u q) ![v, w])) 0 := by
    exact hJ₁.add hJ₂
  have hsum' := hsum.congr_of_eventuallyEq hform
  simpa [J₁, J₂] using hsum'


/-- Second derivative of a varying continuous-linear-map field applied to a
varying vector. This is the product rule needed to identify the four C²
moving-kernel terms with the Hessian of its first-order speed. -/
theorem fderiv_fderiv_clm_apply_of_contDiffAt
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (c : E → F →L[ℝ] G) (u : E → F) (x v w : E)
    (hc : ContDiffAt ℝ 2 c x) (hu : ContDiffAt ℝ 2 u x) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ c z (u z)) y v) x w =
      c x (fderiv ℝ (fun y ↦ fderiv ℝ u y v) x w) +
      fderiv ℝ c x w (fderiv ℝ u x v) +
      fderiv ℝ (fun y ↦ fderiv ℝ c y v) x w (u x) +
      fderiv ℝ c x v (fderiv ℝ u x w) := by
  have hcD : DifferentiableAt ℝ c x := hc.differentiableAt (by norm_num)
  have huD : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have hc1 : ContDiffAt ℝ 1 (fderiv ℝ c) x := hc.fderiv_right (by norm_num)
  have hu1 : ContDiffAt ℝ 1 (fderiv ℝ u) x := hu.fderiv_right (by norm_num)
  have hc1D : DifferentiableAt ℝ (fderiv ℝ c) x :=
    hc1.differentiableAt (by norm_num)
  have hu1D : DifferentiableAt ℝ (fderiv ℝ u) x :=
    hu1.differentiableAt (by norm_num)
  have hcv : DifferentiableAt ℝ (fun y ↦ fderiv ℝ c y v) x :=
    hc1D.clm_apply (differentiableAt_const v)
  have huv : DifferentiableAt ℝ (fun y ↦ fderiv ℝ u y v) x :=
    hu1D.clm_apply (differentiableAt_const v)
  have hfirst : (fun y ↦ fderiv ℝ (fun z ↦ c z (u z)) y v) =ᶠ[𝓝 x]
      (fun y ↦ c y (fderiv ℝ u y v) + fderiv ℝ c y v (u y)) := by
    filter_upwards [hc.eventually (by norm_num), hu.eventually (by norm_num)]
      with y hcy huy
    have h := fderiv_clm_apply
      (hcy.differentiableAt (by norm_num)) (huy.differentiableAt (by norm_num))
    have heval := congrArg (fun L : E →L[ℝ] G ↦ L v) h
    simpa only [ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.flip_apply] using heval
  have hfirstD := hfirst.fderiv_eq (𝕜 := ℝ)
  have hfirstEval := congrArg (fun L : E →L[ℝ] G ↦ L w) hfirstD
  have hterm1Diff : DifferentiableAt ℝ
      (fun y ↦ c y (fderiv ℝ u y v)) x := hcD.clm_apply huv
  have hterm2Diff : DifferentiableAt ℝ
      (fun y ↦ fderiv ℝ c y v (u y)) x := hcv.clm_apply huD
  have hsumEval := congrArg (fun L : E →L[ℝ] G ↦ L w)
    (fderiv_fun_add hterm1Diff hterm2Diff)
  have hterm1 := congrArg (fun L : E →L[ℝ] G ↦ L w)
    (fderiv_clm_apply hcD huv)
  have hterm1Formula :
      fderiv ℝ (fun y ↦ c y (fderiv ℝ u y v)) x w =
        c x (fderiv ℝ (fun y ↦ fderiv ℝ u y v) x w) +
          fderiv ℝ c x w (fderiv ℝ u x v) := by
    simpa only [ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.flip_apply] using hterm1
  have hterm2 := congrArg (fun L : E →L[ℝ] G ↦ L w)
    (fderiv_clm_apply hcv huD)
  have hterm2Formula :
      fderiv ℝ (fun y ↦ fderiv ℝ c y v (u y)) x w =
        fderiv ℝ c x v (fderiv ℝ u x w) +
          fderiv ℝ (fun y ↦ fderiv ℝ c y v) x w (u x) := by
    simpa only [ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.flip_apply] using hterm2
  calc
    _ = fderiv ℝ
        (fun y ↦ c y (fderiv ℝ u y v) + fderiv ℝ c y v (u y)) x w := hfirstEval
    _ = fderiv ℝ (fun y ↦ c y (fderiv ℝ u y v)) x w +
        fderiv ℝ (fun y ↦ fderiv ℝ c y v (u y)) x w := hsumEval
    _ = _ := by rw [hterm1Formula, hterm2Formula]; abel

/-- The first-order graph speed of a C³ kernel with a C² scalar speed is C²
at the source point. -/
theorem contDiffAt_kernel_timeRate_two
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : ℂ × ℝ → F) (u : ℂ → ℝ) (q : ℂ)
    (hu : ContDiffAt ℝ 2 u q)
    (hK : ContDiffAt ℝ 3 K (q, 0)) :
    ContDiffAt ℝ 2 (fun x : ℂ ↦ fderiv ℝ K (x, 0) (0, u x)) q := by
  let S : ℂ → ℂ × ℝ := fun x ↦ (x, 0)
  let c : ℂ → (ℂ × ℝ) →L[ℝ] F := fun x ↦ fderiv ℝ K (S x)
  let B : ℂ → ℂ × ℝ := fun x ↦ (0, u x)
  have hS : ContDiffAt ℝ 2 S q := by
    dsimp [S]
    exact contDiffAt_id.prodMk contDiffAt_const
  have hc : ContDiffAt ℝ 2 c q := by
    dsimp [c]
    exact ContDiffAt.comp q (hK.fderiv_right (by norm_num)) hS
  have hB : ContDiffAt ℝ 2 B q := by
    dsimp [B]
    exact contDiffAt_const.prodMk hu
  change ContDiffAt ℝ 2 (fun x : ℂ ↦ c x (B x)) q
  exact hc.clm_apply hB

/-- The Hessian of the first-order rate of a C³ kernel along the moving graph
`(x, t*u x)`, expressed through the kernel differential and the first two
derivatives of the speed. -/
theorem iteratedFDeriv_two_kernel_timeRate
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : ℂ × ℝ → F) (u : ℂ → ℝ) (q v w : ℂ)
    (hu : ContDiffAt ℝ 2 u q)
    (hK : ContDiffAt ℝ 3 K (q, 0)) :
    iteratedFDeriv ℝ 2
      (fun x : ℂ ↦ fderiv ℝ K (x, 0) (0, u x)) q ![w, v] =
      fderiv ℝ K (q, 0)
          (0, fderiv ℝ (fun y : ℂ ↦ fderiv ℝ u y v) q w) +
        fderiv ℝ (fun x : ℂ ↦ fderiv ℝ K (x, 0)) q w
          (0, fderiv ℝ u q v) +
        fderiv ℝ (fun y : ℂ ↦ fderiv ℝ (fun x : ℂ ↦ fderiv ℝ K (x, 0)) y v)
          q w (0, u q) +
        fderiv ℝ (fun x : ℂ ↦ fderiv ℝ K (x, 0)) q v
          (0, fderiv ℝ u q w) := by
  let S : ℂ → ℂ × ℝ := fun x ↦ (x, 0)
  let c : ℂ → (ℂ × ℝ) →L[ℝ] F := fun x ↦ fderiv ℝ K (x, 0)
  let B : ℂ → ℂ × ℝ := fun x ↦ (0, u x)
  let R : ℂ → F := fun x ↦ fderiv ℝ K (x, 0) (0, u x)
  have hS : ContDiffAt ℝ 2 S q := by
    dsimp [S]
    exact contDiffAt_id.prodMk contDiffAt_const
  have hc : ContDiffAt ℝ 2 c q := by
    dsimp [c]
    exact ContDiffAt.comp q (hK.fderiv_right (by norm_num)) hS
  have hB : ContDiffAt ℝ 2 B q := by
    dsimp [B]
    exact contDiffAt_const.prodMk hu
  have hR : ContDiffAt ℝ 2 R q := by
    change ContDiffAt ℝ 2 (fun x ↦ c x (B x)) q
    exact hc.clm_apply hB
  have hproduct := fderiv_fderiv_clm_apply_of_contDiffAt c B q v w hc hB
  have hslice := hessian_slice_eq_iteratedFDeriv_two hR w v
  have hBderivAt (y : ℂ) (hy : DifferentiableAt ℝ u y) :
      fderiv ℝ B y =
        (0 : ℂ →L[ℝ] ℂ).prod (fderiv ℝ u y) := by
    dsimp [B]
    rw [DifferentiableAt.fderiv_prodMk (differentiableAt_const (0 : ℂ)) hy]
    simp
  have huD : DifferentiableAt ℝ u q := hu.differentiableAt (by norm_num)
  have hBv : fderiv ℝ B q v = (0, fderiv ℝ u q v) := by
    have h := congrArg (fun L : ℂ →L[ℝ] ℂ × ℝ ↦ L v) (hBderivAt q huD)
    simpa [ContinuousLinearMap.prod_apply] using h
  have hBw : fderiv ℝ B q w = (0, fderiv ℝ u q w) := by
    have h := congrArg (fun L : ℂ →L[ℝ] ℂ × ℝ ↦ L w) (hBderivAt q huD)
    simpa [ContinuousLinearMap.prod_apply] using h
  have hBderivNear : ∀ᶠ y : ℂ in 𝓝 q,
      fderiv ℝ B y = (0 : ℂ →L[ℝ] ℂ).prod (fderiv ℝ u y) := by
    filter_upwards [hu.eventually (by norm_num)] with y hy
    exact hBderivAt y (hy.differentiableAt (by norm_num))
  have hBapplyNear : (fun y : ℂ ↦ fderiv ℝ B y v) =ᶠ[𝓝 q]
      (fun y : ℂ ↦ ((0 : ℂ →L[ℝ] ℂ).prod (fderiv ℝ u y)) v) := by
    filter_upwards [hBderivNear] with y hy
    exact congrArg (fun L : ℂ →L[ℝ] ℂ × ℝ ↦ L v) hy
  have hBapplyD := hBapplyNear.fderiv_eq (𝕜 := ℝ)
  have hBapplyEval := congrArg
    (fun L : ℂ →L[ℝ] ℂ × ℝ ↦ L w) hBapplyD
  have huD1 : DifferentiableAt ℝ (fderiv ℝ u) q :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hBpair : fderiv ℝ (fun y : ℂ ↦ ((0 : ℂ), fderiv ℝ u y v)) q =
      (0 : ℂ →L[ℝ] ℂ).prod
        (fderiv ℝ (fun y : ℂ ↦ fderiv ℝ u y v) q) := by
    simpa using (differentiableAt_const (0 : ℂ)).fderiv_prodMk
      (huD1.clm_apply (differentiableAt_const v))
  have hBsecond :
      fderiv ℝ (fun y : ℂ ↦ fderiv ℝ B y v) q w =
        (0, fderiv ℝ (fun y : ℂ ↦ fderiv ℝ u y v) q w) := by
    have hBapplyEval' : fderiv ℝ (fun y : ℂ ↦ fderiv ℝ B y v) q w =
        fderiv ℝ (fun y : ℂ ↦ ((0 : ℂ), fderiv ℝ u y v)) q w := by
      simpa using hBapplyEval
    rw [hBapplyEval', hBpair]
    simp [ContinuousLinearMap.prod_apply]
  calc
    _ = fderiv ℝ (fun y : ℂ ↦ fderiv ℝ R y v) q w := by
      exact hslice.symm
    _ = c q (fderiv ℝ (fun y : ℂ ↦ fderiv ℝ B y v) q w) +
        fderiv ℝ c q w (fderiv ℝ B q v) +
        fderiv ℝ (fun y : ℂ ↦ fderiv ℝ c y v) q w (B q) +
        fderiv ℝ c q v (fderiv ℝ B q w) := by
      simpa [R, c, B] using hproduct
    _ = _ := by rw [hBsecond, hBv, hBw]

/-- The third Fréchet derivative is symmetric in its two innermost directions
under C³ regularity. The proof differentiates the local symmetry of the
second derivative. -/
theorem fderiv_fderiv_fderiv_inner_symm_of_contDiffAt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x a b c : E) (hf : ContDiffAt ℝ 3 f x) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z c) y b) x a =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z b) y c) x a := by
  have hf2 : ContDiffAt ℝ 2 f x := hf.of_le (by norm_num)
  have hregular : ∀ᶠ y : E in 𝓝 x, ContDiffAt ℝ 2 f y :=
    hf2.eventually (by norm_num)
  have hswap : (fun y : E ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z c) y b) =ᶠ[𝓝 x]
      (fun y : E ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z b) y c) := by
    filter_upwards [hregular] with y hy
    have hsymm : iteratedFDeriv ℝ 2 f y ![b, c] =
        iteratedFDeriv ℝ 2 f y ![c, b] := by
      exact (hy.isSymmSndFDerivAt (by norm_num)).iteratedFDeriv_cons
    calc
      _ = iteratedFDeriv ℝ 2 f y ![b, c] :=
        (hessian_slice_eq_iteratedFDeriv_two hy b c)
      _ = iteratedFDeriv ℝ 2 f y ![c, b] := hsymm
      _ = _ := (hessian_slice_eq_iteratedFDeriv_two hy c b).symm
  have hswapD := hswap.fderiv_eq (𝕜 := ℝ)
  exact congrArg (fun L : E →L[ℝ] F ↦ L a) hswapD

/-- The third Fréchet derivative is symmetric in its two outer differentiation
directions under C³ regularity. -/
theorem fderiv_fderiv_fderiv_outer_symm_of_contDiffAt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x a b c : E) (hf : ContDiffAt ℝ 3 f x) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z c) y b) x a =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z c) y a) x b := by
  let g : E → E →L[ℝ] F := fun y ↦ fderiv ℝ f y
  have hg : ContDiffAt ℝ 2 g x := by
    dsimp [g]
    exact hf.fderiv_right (by norm_num)
  have hgD : DifferentiableAt ℝ g x := hg.differentiableAt (by norm_num)
  have hswap : iteratedFDeriv ℝ 2 g x ![a, b] =
      iteratedFDeriv ℝ 2 g x ![b, a] := by
    exact (hg.isSymmSndFDerivAt (by norm_num)).iteratedFDeriv_cons
  have hslice₁ := hessian_slice_eq_iteratedFDeriv_two hg a b
  have hslice₂ := hessian_slice_eq_iteratedFDeriv_two hg b a
  have h₁ : (fun y : E ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z c) y b) =ᶠ[𝓝 x]
      (fun y : E ↦ (fderiv ℝ g y b) c) := by
    filter_upwards [hg.eventually (by norm_num)] with y hy
    have hyD : DifferentiableAt ℝ g y := hy.differentiableAt (by norm_num)
    have hclm := fderiv_clm_apply hyD (differentiableAt_const c)
    have heval := congrArg (fun L : E →L[ℝ] F ↦ L b) hclm
    simpa [g, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply] using heval
  have h₁D := h₁.fderiv_eq (𝕜 := ℝ)
  have h₁Eval := congrArg (fun L : E →L[ℝ] F ↦ L a) h₁D
  have h₁Slice :
      fderiv ℝ (fun y : E ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z c) y b) x a =
        iteratedFDeriv ℝ 2 g x ![a, b] c := by
    have hg1 : DifferentiableAt ℝ (fderiv ℝ g) x :=
      (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hgb : DifferentiableAt ℝ (fun y : E ↦ fderiv ℝ g y b) x :=
      hg1.clm_apply (differentiableAt_const b)
    have hEvalDeriv := congrArg (fun L : E →L[ℝ] F ↦ L a)
      (fderiv_clm_apply hgb (differentiableAt_const c))
    have hEval := congrArg (fun L : E →L[ℝ] F ↦ L c) hslice₁
    calc
      _ = fderiv ℝ (fun y : E ↦ (fderiv ℝ g y b) c) x a := h₁Eval
      _ = (fderiv ℝ (fun y : E ↦ fderiv ℝ g y b) x a) c := by
        simpa [ContinuousLinearMap.flip_apply] using hEvalDeriv
      _ = iteratedFDeriv ℝ 2 g x ![a, b] c := by
        exact hEval
  have h₂ : (fun y : E ↦ (fderiv ℝ g y a) c) =ᶠ[𝓝 x]
      (fun y : E ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z c) y a) := by
    filter_upwards [hg.eventually (by norm_num)] with y hy
    have hyD : DifferentiableAt ℝ g y := hy.differentiableAt (by norm_num)
    have hclm := fderiv_clm_apply hyD (differentiableAt_const c)
    have heval := congrArg (fun L : E →L[ℝ] F ↦ L a) hclm
    simpa [g, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply] using heval.symm
  have h₂D := h₂.fderiv_eq (𝕜 := ℝ)
  have h₂Eval := congrArg (fun L : E →L[ℝ] F ↦ L b) h₂D
  have h₂Slice :
      fderiv ℝ (fun y : E ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z c) y a) x b =
        iteratedFDeriv ℝ 2 g x ![b, a] c := by
    have hg1 : DifferentiableAt ℝ (fderiv ℝ g) x :=
      (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hga : DifferentiableAt ℝ (fun y : E ↦ fderiv ℝ g y a) x :=
      hg1.clm_apply (differentiableAt_const a)
    have hEvalDeriv := congrArg (fun L : E →L[ℝ] F ↦ L b)
      (fderiv_clm_apply hga (differentiableAt_const c))
    have hEval := congrArg (fun L : E →L[ℝ] F ↦ L c) hslice₂
    calc
      _ = fderiv ℝ (fun y : E ↦ (fderiv ℝ g y a) c) x b := h₂Eval.symm
      _ = (fderiv ℝ (fun y : E ↦ fderiv ℝ g y a) x b) c := by
        simpa [ContinuousLinearMap.flip_apply] using hEvalDeriv
      _ = iteratedFDeriv ℝ 2 g x ![b, a] c := by
        exact hEval
  calc
    _ = iteratedFDeriv ℝ 2 g x ![a, b] c := h₁Slice
    _ = iteratedFDeriv ℝ 2 g x ![b, a] c := congrArg (fun L : E →L[ℝ] F ↦ L c) hswap
    _ = _ := h₂Slice.symm

/-- Differentiate the spatial Hessian slice of a C³ map in one further
direction. This records the third derivative in the nested order needed for
the moving-kernel comparison. -/
theorem fderiv_iteratedFDeriv_two_apply_eq_nested
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x δ a b : E) (hf : ContDiffAt ℝ 3 f x) :
    fderiv ℝ (iteratedFDeriv ℝ 2 f) x δ ![a, b] =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z b) y a) x δ := by
  have hf2 : ContDiffAt ℝ 2 f x := hf.of_le (by norm_num)
  have hregular : ∀ᶠ y : E in 𝓝 x, ContDiffAt ℝ 2 f y :=
    hf2.eventually (by norm_num)
  have hsliceeq : (fun y : E ↦ iteratedFDeriv ℝ 2 f y ![a, b]) =ᶠ[𝓝 x]
      (fun y : E ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z b) y a) := by
    filter_upwards [hregular] with y hy
    exact (hessian_slice_eq_iteratedFDeriv_two hy a b).symm
  have hsliceD := hsliceeq.fderiv_eq (𝕜 := ℝ)
  have hsliceEval := congrArg (fun L : E →L[ℝ] F ↦ L δ) hsliceD
  have hIterDiff : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 f) x := by
    exact (hf.iteratedFDeriv_right (m := 1) (i := 2) (by norm_num)).differentiableAt
      (by norm_num)
  have hEval := congrArg (fun L : E →L[ℝ] F ↦ L δ)
    (fderiv_continuousMultilinear_apply_const hIterDiff ![a, b])
  have hEval' : fderiv ℝ (fun y : E ↦ iteratedFDeriv ℝ 2 f y ![a, b]) x δ =
      fderiv ℝ (iteratedFDeriv ℝ 2 f) x δ ![a, b] := by
    simpa using hEval
  calc
    _ = fderiv ℝ (fun y : E ↦ iteratedFDeriv ℝ 2 f y ![a, b]) x δ := hEval'.symm
    _ = fderiv ℝ (fun y : E ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z b) y a) x δ := hsliceEval

/-- Permute the three slots of the nested third derivative using the two
local symmetry lemmas above. -/
theorem fderiv_fderiv_fderiv_cycle_of_contDiffAt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x a b c : E) (hf : ContDiffAt ℝ 3 f x) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z c) y b) x a =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z a) y c) x b := by
  calc
    _ = fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z b) y c) x a :=
      fderiv_fderiv_fderiv_inner_symm_of_contDiffAt f x a b c hf
    _ = fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z b) y a) x c :=
      fderiv_fderiv_fderiv_outer_symm_of_contDiffAt f x a c b hf
    _ = fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z a) y b) x c :=
      fderiv_fderiv_fderiv_inner_symm_of_contDiffAt f x c a b hf
    _ = fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z a) y c) x b :=
      fderiv_fderiv_fderiv_outer_symm_of_contDiffAt f x c b a hf

/-- Read the second Fréchet derivative as the iterated Hessian evaluated on
the same ordered pair of directions. -/
theorem fderiv_fderiv_apply_eq_iteratedFDeriv_two
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x v w : E) (hf : ContDiffAt ℝ 2 f x) :
    fderiv ℝ (fderiv ℝ f) x v w = iteratedFDeriv ℝ 2 f x ![v, w] := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h := congrArg (fun L : E →L[ℝ] F ↦ L v)
    (fderiv_clm_apply hdf (differentiableAt_const w))
  have hzero : fderiv ℝ (fun _ : E ↦ w) x = 0 :=
    (hasFDerivAt_const (𝕜 := ℝ) w x).fderiv
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.flip_apply] at h
  rw [hzero] at h
  simp only [zero_apply, map_zero, zero_add] at h
  calc
    _ = fderiv ℝ (fun y ↦ fderiv ℝ f y w) x v := h.symm
    _ = iteratedFDeriv ℝ 2 f x ![v, w] :=
      hessian_slice_eq_iteratedFDeriv_two hf v w

/-- The C² spatial Hessian of the first-order graph speed agrees term by term
with the fixed-source time derivative of the moving graph Hessian. This is
the mixed-derivative identity for a C³ kernel and a C² speed; all source and
vertical directions remain explicit. -/
theorem iteratedFDeriv_two_kernel_timeRate_eq_moving_graph_formula
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : ℂ × ℝ → F) (u : ℂ → ℝ) (q v w : ℂ)
    (hu : ContDiffAt ℝ 2 u q)
    (hK : ContDiffAt ℝ 3 K (q, 0)) :
    iteratedFDeriv ℝ 2
        (fun x : ℂ ↦ fderiv ℝ K (x, 0) (0, u x)) q ![w, v] =
      (fderiv ℝ (iteratedFDeriv ℝ 2 K) (q, 0) (0, u q)) ![(v, 0), (w, 0)] +
        (iteratedFDeriv ℝ 2 K (q, 0)) ![(0, fderiv ℝ u q v), (w, 0)] +
        (iteratedFDeriv ℝ 2 K (q, 0)) ![(v, 0), (0, fderiv ℝ u q w)] +
        fderiv ℝ K (q, 0) (0, (iteratedFDeriv ℝ 2 u q) ![v, w]) := by
  let P : ℂ → ℂ × ℝ := fun x ↦ (x, 0)
  let c : ℂ → (ℂ × ℝ) →L[ℝ] F := fun x ↦ fderiv ℝ K (P x)
  let e : ℂ × ℝ := (0, u q)
  let a : ℂ × ℝ := (v, 0)
  let b : ℂ × ℝ := (w, 0)
  let L : ℂ × ℝ → F := fun z ↦ fderiv ℝ K z e
  have hRate := iteratedFDeriv_two_kernel_timeRate K u q v w hu hK
  have hP : ContDiffAt ℝ 2 P q := by
    dsimp [P]
    exact contDiffAt_id.prodMk contDiffAt_const
  have hPderiv (x : ℂ) :
      fderiv ℝ P x = (ContinuousLinearMap.id ℝ ℂ).prod
        (0 : ℂ →L[ℝ] ℝ) := by
    have h := ((hasFDerivAt_id x).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x)).fderiv
    simpa [P] using h
  have hPapply (x : ℂ) : fderiv ℝ P q x = (x, 0) := by
    rw [hPderiv]
    simp [ContinuousLinearMap.prod_apply]
  have hPsecond : fderiv ℝ (fun x : ℂ ↦ fderiv ℝ P x v) q w = 0 := by
    have hconst : (fun x : ℂ ↦ fderiv ℝ P x v) = fun _ ↦ (v, 0) := by
      funext x
      rw [hPderiv]
      simp [ContinuousLinearMap.prod_apply]
    rw [hconst]
    simp
  have hKone : ContDiffAt ℝ 2 (fderiv ℝ K) (q, 0) :=
    hK.fderiv_right (by norm_num)
  have hc : ContDiffAt ℝ 2 c q := by
    dsimp [c]
    exact ContDiffAt.comp q hKone hP
  have hKtwo : ContDiffAt ℝ 2 K (q, 0) := hK.of_le (by norm_num)
  have hCderiv (x : ℂ) (d : ℂ × ℝ) :
      fderiv ℝ c q x d =
        iteratedFDeriv ℝ 2 K (q, 0) ![(x, 0), d] := by
    have hchain := fderiv_comp q
      (hKone.differentiableAt (by norm_num))
      (hP.differentiableAt (by norm_num))
    have heval := congrArg
      (fun D : ℂ →L[ℝ] ((ℂ × ℝ) →L[ℝ] F) ↦ (D x) d) hchain
    calc
      _ = fderiv ℝ (fderiv ℝ K) (P q) (fderiv ℝ P q x) d := by
        simpa [c, P, Function.comp_def] using heval
      _ = fderiv ℝ (fderiv ℝ K) (q, 0) (x, 0) d := by
        rw [hPapply]
      _ = _ := fderiv_fderiv_apply_eq_iteratedFDeriv_two K (q, 0)
        (x, 0) d hKtwo
  have hUrate :
      fderiv ℝ (fun y : ℂ ↦ fderiv ℝ u y v) q w =
        (iteratedFDeriv ℝ 2 u q) ![v, w] := by
    calc
      _ = (iteratedFDeriv ℝ 2 u q) ![w, v] :=
        hessian_slice_eq_iteratedFDeriv_two hu w v
      _ = (iteratedFDeriv ℝ 2 u q) ![v, w] := by
        exact (hu.isSymmSndFDerivAt (by norm_num)).iteratedFDeriv_cons
  have hKswap :
      (iteratedFDeriv ℝ 2 K (q, 0)) ![(w, 0), (0, fderiv ℝ u q v)] =
        (iteratedFDeriv ℝ 2 K (q, 0)) ![(0, fderiv ℝ u q v), (w, 0)] := by
    exact (hKtwo.isSymmSndFDerivAt (by norm_num)).iteratedFDeriv_cons
  have hL : ContDiffAt ℝ 2 L (q, 0) :=
    hKone.clm_apply contDiffAt_const
  have hThirdRate := fderiv_fderiv_clm_apply_of_contDiffAt
    c (fun _ : ℂ ↦ e) q v w hc contDiffAt_const
  have hThirdEval :
      fderiv ℝ (fun y : ℂ ↦ fderiv ℝ (fun x : ℂ ↦ c x e) y v) q w =
        fderiv ℝ (fun y : ℂ ↦ fderiv ℝ c y v) q w e := by
    simpa using hThirdRate
  have hThirdComposition := fderiv_hessian_slice_comp
    (f := L) (g := P) (x := q) hL hP v w
  have hThirdRestricted :
      fderiv ℝ (fun y : ℂ ↦ fderiv ℝ (fun x : ℂ ↦ c x e) y v) q w =
        fderiv ℝ (fun y : ℂ × ℝ ↦ fderiv ℝ L y a) (q, 0) b := by
    simpa [P, c, L, a, b, hPapply, hPsecond, Function.comp_def]
      using hThirdComposition
  have hThirdNested :
      fderiv ℝ (fun y : ℂ ↦ fderiv ℝ c y v) q w e =
        fderiv ℝ (fun y : ℂ × ℝ ↦ fderiv ℝ L y a) (q, 0) b :=
    hThirdEval.symm.trans hThirdRestricted
  have hThirdSymm :
      fderiv ℝ (fun y : ℂ × ℝ ↦ fderiv ℝ
          (fun z : ℂ × ℝ ↦ fderiv ℝ K z b) y a) (q, 0) e =
        fderiv ℝ (fun y : ℂ × ℝ ↦ fderiv ℝ L y a) (q, 0) b := by
    calc
      _ = fderiv ℝ (fun y : ℂ × ℝ ↦ fderiv ℝ
          (fun z : ℂ × ℝ ↦ fderiv ℝ K z a) y b) (q, 0) e := by
        exact fderiv_fderiv_fderiv_inner_symm_of_contDiffAt
          K (q, 0) e a b hK
      _ = fderiv ℝ (fun y : ℂ × ℝ ↦ fderiv ℝ
          (fun z : ℂ × ℝ ↦ fderiv ℝ K z a) y e) (q, 0) b := by
        exact fderiv_fderiv_fderiv_outer_symm_of_contDiffAt
          K (q, 0) e b a hK
      _ = fderiv ℝ (fun y : ℂ × ℝ ↦ fderiv ℝ
          (fun z : ℂ × ℝ ↦ fderiv ℝ K z e) y a) (q, 0) b := by
        exact fderiv_fderiv_fderiv_inner_symm_of_contDiffAt
          K (q, 0) b e a hK
      _ = _ := by rfl
  have hMoveThird :
      (fderiv ℝ (iteratedFDeriv ℝ 2 K) (q, 0) e) ![a, b] =
        fderiv ℝ (fun y : ℂ × ℝ ↦ fderiv ℝ L y a) (q, 0) b := by
    have hNested := fderiv_iteratedFDeriv_two_apply_eq_nested
      K (q, 0) e a b hK
    calc
      _ = fderiv ℝ
          (fun y : ℂ × ℝ ↦ fderiv ℝ (fun z : ℂ × ℝ ↦
            fderiv ℝ K z b) y a) (q, 0) e := hNested
      _ = fderiv ℝ
          (fun y : ℂ × ℝ ↦ fderiv ℝ (fun z : ℂ × ℝ ↦
            fderiv ℝ K z e) y a) (q, 0) b := hThirdSymm
      _ = _ := by rfl
  have hThird :
      (fderiv ℝ (iteratedFDeriv ℝ 2 K) (q, 0) e) ![a, b] =
        fderiv ℝ (fun y : ℂ ↦ fderiv ℝ c y v) q w e :=
    hMoveThird.trans hThirdNested.symm
  have hFirst :
      fderiv ℝ K (q, 0)
          (0, fderiv ℝ (fun y : ℂ ↦ fderiv ℝ u y v) q w) =
        fderiv ℝ K (q, 0) (0, (iteratedFDeriv ℝ 2 u q) ![v, w]) := by
    exact congrArg (fun r : ℝ ↦ fderiv ℝ K (q, 0) (0, r)) hUrate
  have hSecond :
      fderiv ℝ c q w (0, fderiv ℝ u q v) =
        (iteratedFDeriv ℝ 2 K (q, 0)) ![(0, fderiv ℝ u q v), (w, 0)] := by
    exact (hCderiv w (0, fderiv ℝ u q v)).trans hKswap
  have hFourth :
      fderiv ℝ c q v (0, fderiv ℝ u q w) =
        (iteratedFDeriv ℝ 2 K (q, 0)) ![(v, 0), (0, fderiv ℝ u q w)] :=
    hCderiv v (0, fderiv ℝ u q w)
  calc
    _ = fderiv ℝ K (q, 0)
          (0, fderiv ℝ (fun y : ℂ ↦ fderiv ℝ u y v) q w) +
        fderiv ℝ c q w (0, fderiv ℝ u q v) +
        fderiv ℝ (fun y : ℂ ↦ fderiv ℝ c y v) q w (0, u q) +
        fderiv ℝ c q v (0, fderiv ℝ u q w) := by
      simpa [c] using hRate
    _ = _ := by
      rw [hFirst, hSecond, ← hThird, hFourth]
      abel

/-- A direct `HasDerivAt` form of the fixed-source mixed-derivative identity:
the derivative of the moving graph Hessian is the spatial Hessian of its
first-order speed. -/
theorem hasDerivAt_kernel_hessian_moving_graph_eq_timeRate_hessian
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : ℂ × ℝ → F) (u : ℂ → ℝ) (q v w : ℂ)
    (hu : ContDiffAt ℝ 2 u q)
    (hK : ContDiffAt ℝ 3 K (q, 0)) :
    HasDerivAt
      (fun t : ℝ ↦ (iteratedFDeriv ℝ 2
        (fun x : ℂ ↦ K (x, t * u x)) q) ![v, w])
      (iteratedFDeriv ℝ 2
        (fun x : ℂ ↦ fderiv ℝ K (x, 0) (0, u x)) q ![w, v]) 0 := by
  have hMoving := hasDerivAt_kernel_hessian_moving_graph_fixed_source
    K u q hu hK v w
  rw [← iteratedFDeriv_two_kernel_timeRate_eq_moving_graph_formula
    K u q v w hu hK] at hMoving
  exact hMoving


end SteklovLean.Costa
