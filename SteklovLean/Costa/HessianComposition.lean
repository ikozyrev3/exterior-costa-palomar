module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

@[expose] public section

/-!
# Scalar Hessian slices under a nonlinear change of coordinates

The two terms in the second-order chain rule are kept explicit: the
transported height Hessian and the first derivative applied to the
coordinate acceleration. No harmonicity or minimality is implicit.
-/
noncomputable section
namespace SteklovLean.Costa
open Filter
open scoped Topology
variable {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Local four-term Hessian product rule on an arbitrary normed parameter
space. The two scalar fields need only be C² at the point in question. -/
theorem fderiv_fderiv_mul_apply_of_contDiffAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → ℝ) (x v w : E)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ f z * g z) y v) x w =
      fderiv ℝ (fun y ↦ fderiv ℝ f y v) x w * g x +
      fderiv ℝ f x v * fderiv ℝ g x w +
      fderiv ℝ f x w * fderiv ℝ g x v +
      f x * fderiv ℝ (fun y ↦ fderiv ℝ g y v) x w := by
  have hfD : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hgD : DifferentiableAt ℝ g x := hg.differentiableAt (by norm_num)
  have hfV : DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y v) x :=
    (((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).clm_apply (differentiableAt_const v))
  have hgV : DifferentiableAt ℝ (fun y ↦ fderiv ℝ g y v) x :=
    (((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).clm_apply (differentiableAt_const v))
  have hfirst (y : E) (hfy : DifferentiableAt ℝ f y)
      (hgy : DifferentiableAt ℝ g y) :
      fderiv ℝ (fun z ↦ f z * g z) y v =
        f y * fderiv ℝ g y v + g y * fderiv ℝ f y v := by
    rw [fderiv_fun_mul hfy hgy]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hfirstLocal :
      (fun y ↦ fderiv ℝ (fun z ↦ f z * g z) y v) =ᶠ[𝓝 x]
        (fun y ↦ f y * fderiv ℝ g y v + g y * fderiv ℝ f y v) := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)]
      with y hfy hgy
    exact hfirst y (hfy.differentiableAt (by norm_num))
      (hgy.differentiableAt (by norm_num))
  have hlocalD :
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ f z * g z) y v) x w =
        fderiv ℝ
          (fun y ↦ f y * fderiv ℝ g y v + g y * fderiv ℝ f y v) x w := by
    exact congrArg (fun L : E →L[ℝ] ℝ ↦ L w) hfirstLocal.fderiv_eq
  have hleft := fderiv_fun_mul hfD hgV
  have hleftEval := congrArg (fun L : E →L[ℝ] ℝ ↦ L w) hleft
  have hleftFormula :
      fderiv ℝ (fun y ↦ f y * fderiv ℝ g y v) x w =
        f x * fderiv ℝ (fun y ↦ fderiv ℝ g y v) x w +
          fderiv ℝ g x v * fderiv ℝ f x w := by
    change fderiv ℝ (fun y ↦ f y * fderiv ℝ g y v) x w = _ at hleftEval
    simpa only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      using hleftEval
  have hright := fderiv_fun_mul hgD hfV
  have hrightEval := congrArg (fun L : E →L[ℝ] ℝ ↦ L w) hright
  have hrightFormula :
      fderiv ℝ (fun y ↦ g y * fderiv ℝ f y v) x w =
        g x * fderiv ℝ (fun y ↦ fderiv ℝ f y v) x w +
          fderiv ℝ f x v * fderiv ℝ g x w := by
    change fderiv ℝ (fun y ↦ g y * fderiv ℝ f y v) x w = _ at hrightEval
    simpa only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      using hrightEval
  have hadd := fderiv_fun_add (hfD.mul hgV) (hgD.mul hfV)
  have haddEval := congrArg (fun L : E →L[ℝ] ℝ ↦ L w) hadd
  have haddFormula :
      fderiv ℝ
          (fun y ↦ f y * fderiv ℝ g y v + g y * fderiv ℝ f y v) x w =
        fderiv ℝ (fun y ↦ f y * fderiv ℝ g y v) x w +
          fderiv ℝ (fun y ↦ g y * fderiv ℝ f y v) x w := by
    change fderiv ℝ
      (fun y ↦ f y * fderiv ℝ g y v + g y * fderiv ℝ f y v) x w = _ at haddEval
    exact haddEval
  calc
    _ = fderiv ℝ
        (fun y ↦ f y * fderiv ℝ g y v + g y * fderiv ℝ f y v) x w := hlocalD
    _ = fderiv ℝ (fun y ↦ f y * fderiv ℝ g y v) x w +
          fderiv ℝ (fun y ↦ g y * fderiv ℝ f y v) x w := haddFormula
    _ = _ := by rw [hleftFormula, hrightFormula]; ring


lemma fderiv_hessian_slice_comp {f : F → Y} {g : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) (v w : E) :
    fderiv ℝ (fun z ↦ fderiv ℝ (f ∘ g) z v) x w =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (fderiv ℝ g x v)) (g x) (fderiv ℝ g x w) +
        fderiv ℝ f (g x) (fderiv ℝ (fun z ↦ fderiv ℝ g z v) x w) := by
  have hgf : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 f (g z) :=
    hg.continuousAt.tendsto.eventually (hf.eventually (by norm_num))
  have he : (fun z ↦ fderiv ℝ (f ∘ g) z v) =ᶠ[𝓝 x]
      (fun z ↦ fderiv ℝ f (g z) (fderiv ℝ g z v)) := by
    filter_upwards [hgf, hg.eventually (by norm_num)] with z hfz hgz
    rw [fderiv_comp z (hfz.differentiableAt (by norm_num)) (hgz.differentiableAt (by norm_num))]
    rfl
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) (g x) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdg : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hgc := hg.differentiableAt (by norm_num)
  have hc : DifferentiableAt ℝ (fun z ↦ fderiv ℝ f (g z)) x := hdf.comp x hgc
  have hu : DifferentiableAt ℝ (fun z ↦ fderiv ℝ g z v) x :=
    hdg.clm_apply (differentiableAt_const v)
  have hs := congrArg (fun L : F →L[ℝ] Y ↦ L (fderiv ℝ g x w))
    (fderiv_clm_apply hdf (differentiableAt_const (fderiv ℝ g x v)))
  have hz : fderiv ℝ (fun _ : F ↦ fderiv ℝ g x v) (g x) = 0 :=
    (hasFDerivAt_const (𝕜 := ℝ) (fderiv ℝ g x v) (g x)).fderiv
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.flip_apply] at hs
  rw [hz] at hs
  simp only [zero_apply, map_zero, zero_add] at hs
  rw [he.fderiv_eq, fderiv_clm_apply hc hu]
  have hdcomp := fderiv_comp x hdf hgc
  change fderiv ℝ (fun z ↦ fderiv ℝ f (g z)) x = _ at hdcomp
  rw [hdcomp]
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.flip_apply]
  rw [hs]
  abel


lemma deriv_deriv_comp_fderiv {f : F → Y} {g : ℝ → F} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) :
    deriv (deriv (f ∘ g)) x =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (deriv g x)) (g x) (deriv g x) +
        fderiv ℝ f (g x) (deriv (deriv g) x) := by
  have h := fderiv_hessian_slice_comp (f := f) (g := g) (x := x) hf hg 1 1
  simpa only [fderiv_apply_one_eq_deriv] using h

lemma fderiv_hessian_trace_comp {f : F → ℝ} {g : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) (v w : E)
    (htrace : fderiv ℝ (fun z ↦ fderiv ℝ g z v) x v +
      fderiv ℝ (fun z ↦ fderiv ℝ g z w) x w = 0) :
    fderiv ℝ (fun z ↦ fderiv ℝ (f ∘ g) z v) x v +
      fderiv ℝ (fun z ↦ fderiv ℝ (f ∘ g) z w) x w =
    fderiv ℝ (fun y ↦ fderiv ℝ f y (fderiv ℝ g x v)) (g x) (fderiv ℝ g x v) +
      fderiv ℝ (fun y ↦ fderiv ℝ f y (fderiv ℝ g x w)) (g x) (fderiv ℝ g x w) := by
  rw [fderiv_hessian_slice_comp hf hg v v, fderiv_hessian_slice_comp hf hg w w]
  have h := congrArg (fderiv ℝ f (g x)) htrace
  rw [map_add, map_zero] at h
  linear_combination h

lemma hessian_diagonal_eq_iteratedFDeriv_two {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (v : E) :
    fderiv ℝ (fun z ↦ fderiv ℝ f z v) x v = iteratedFDeriv ℝ 2 f x ![v, v] := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he := congrArg (fun L : E →L[ℝ] F ↦ L v)
    (fderiv_clm_apply hd (differentiableAt_const v))
  have hz : fderiv ℝ (fun _ : E ↦ v) x = 0 := (hasFDerivAt_const (𝕜 := ℝ) v x).fderiv
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.flip_apply] at he
  rw [hz] at he
  simp only [zero_apply, map_zero, zero_add] at he
  simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using he

/-- A Hessian slice can be read directly from the iterated Fréchet
derivative, with the first slot recording the direction of differentiation
and the second slot the direction inserted into the inner derivative. -/
lemma hessian_slice_eq_iteratedFDeriv_two {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    fderiv ℝ (fun z ↦ fderiv ℝ f z w) x v =
      iteratedFDeriv ℝ 2 f x ![v, w] := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he := congrArg (fun L : E →L[ℝ] F ↦ L v)
    (fderiv_clm_apply hd (differentiableAt_const w))
  have hz : fderiv ℝ (fun _ : E ↦ w) x = 0 :=
    (hasFDerivAt_const (𝕜 := ℝ) w x).fderiv
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.flip_apply] at he
  rw [hz] at he
  simp only [zero_apply, map_zero, zero_add] at he
  simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] using he

/-- Exact Hessian formula for a section of a smooth product chart.  The first
term transports the ambient Hessian along the tangent vectors
`(v, Du v)` and `(w, Du w)`.  The second term records the vertical
acceleration `(0, D²u[w,v])`; it is the term needed when the flow time varies
over the base surface. -/
theorem fderiv_hessian_slice_comp_graphSection
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E × ℝ → F) (u : E → ℝ) (x v w : E)
    (hf : ContDiffAt ℝ 2 f (x, u x)) (hu : ContDiffAt ℝ 2 u x) :
    fderiv ℝ
        (fun z ↦ fderiv ℝ (f ∘ (fun y : E ↦ (y, u y))) z v) x w =
      fderiv ℝ
          (fun y ↦ fderiv ℝ f y (v, fderiv ℝ u x v))
          (x, u x) (w, fderiv ℝ u x w) +
        fderiv ℝ f (x, u x)
          (0, fderiv ℝ (fun z ↦ fderiv ℝ u z v) x w) := by
  let g : E → E × ℝ := fun y ↦ (y, u y)
  have hg : ContDiffAt ℝ 2 g x := by
    dsimp [g]
    exact contDiffAt_id.prodMk hu
  have hDg : fderiv ℝ g x = fun z ↦ (z, fderiv ℝ u x z) := by
    funext z
    have h := congrArg (fun L : E →L[ℝ] E × ℝ ↦ L z)
      (differentiableAt_id.fderiv_prodMk
        (hu.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)))
    simpa [g, ContinuousLinearMap.prod_apply] using h
  have hId₂ : iteratedFDeriv ℝ 2 (fun z : E ↦ z) x ![w, v] = 0 := by
    have hslice := hessian_slice_eq_iteratedFDeriv_two
      (f := fun z : E ↦ z) (x := x)
      (by fun_prop : ContDiffAt ℝ 2 (fun z : E ↦ z) x) w v
    rw [← hslice]
    simp
  have hD2g :
      fderiv ℝ (fun z ↦ fderiv ℝ g z v) x w =
        (0, fderiv ℝ (fun z ↦ fderiv ℝ u z v) x w) := by
    have hU₂ := (hessian_slice_eq_iteratedFDeriv_two hu w v).symm
    rw [hessian_slice_eq_iteratedFDeriv_two hg w v]
    rw [iteratedFDeriv_prodMk (f := fun z : E ↦ z) (g := u)
      (by fun_prop : ContDiffAt ℝ 2 (fun z : E ↦ z) x) hu (by norm_num)]
    rw [ContinuousMultilinearMap.prod_apply, hId₂, hU₂]
  have hcomp := fderiv_hessian_slice_comp
    (f := f) (g := g) (x := x) hf hg v w
  rw [hD2g] at hcomp
  simpa [g, hDg] using hcomp

/-- The Hessian of a scalar composition has the two expected terms. This
operator-norm estimate keeps both the inner gradient and inner Hessian
explicit, so it can be applied to a rescaled squared level before taking its
square root. -/
theorem norm_iteratedFDeriv_two_comp_le
    {g : ℝ → ℝ} {f : E → ℝ} {x : E}
    (hg : ContDiffAt ℝ 2 g (f x)) (hf : ContDiffAt ℝ 2 f x)
    (G H A B : ℝ)
    (hG : 0 ≤ G) (hH : 0 ≤ H) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfD : ‖fderiv ℝ f x‖ ≤ G)
    (hfH : ‖iteratedFDeriv ℝ 2 f x‖ ≤ H)
    (hgD : ‖fderiv ℝ g (f x)‖ ≤ A)
    (hgH : ‖iteratedFDeriv ℝ 2 g (f x)‖ ≤ B) :
    ‖iteratedFDeriv ℝ 2 (g ∘ f) x‖ ≤ A * H + B * G ^ 2 := by
  have hpoint (v w : E) :
      ‖iteratedFDeriv ℝ 2 (g ∘ f) x ![v, w]‖ ≤
        (A * H + B * G ^ 2) * ‖v‖ * ‖w‖ := by
    have hchain := fderiv_hessian_slice_comp
      (f := g) (g := f) (x := x) hg hf w v
    have houter := hessian_slice_eq_iteratedFDeriv_two hg
      (fderiv ℝ f x v) (fderiv ℝ f x w)
    have hinner := hessian_slice_eq_iteratedFDeriv_two hf v w
    have hOuterNorm := ContinuousMultilinearMap.le_opNorm
      (iteratedFDeriv ℝ 2 g (f x))
      ![fderiv ℝ f x v, fderiv ℝ f x w]
    have hInnerNorm := ContinuousMultilinearMap.le_opNorm
      (iteratedFDeriv ℝ 2 f x) ![v, w]
    have hprodOuter :
        (∏ i : Fin 2, ‖(![fderiv ℝ f x v, fderiv ℝ f x w] : Fin 2 → ℝ) i‖) =
          ‖fderiv ℝ f x v‖ * ‖fderiv ℝ f x w‖ := by
      simp [Fin.prod_univ_two]
    have hprodInner :
        (∏ i : Fin 2, ‖(![v, w] : Fin 2 → E) i‖) = ‖v‖ * ‖w‖ := by
      simp [Fin.prod_univ_two]
    rw [hprodOuter] at hOuterNorm
    rw [hprodInner] at hInnerNorm
    have hv : ‖fderiv ℝ f x v‖ ≤ G * ‖v‖ := by
      calc
        _ ≤ ‖fderiv ℝ f x‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ G * ‖v‖ := mul_le_mul_of_nonneg_right hfD (norm_nonneg _)
    have hw : ‖fderiv ℝ f x w‖ ≤ G * ‖w‖ := by
      calc
        _ ≤ ‖fderiv ℝ f x‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ G * ‖w‖ := mul_le_mul_of_nonneg_right hfD (norm_nonneg _)
    have htermOuter :
        ‖iteratedFDeriv ℝ 2 g (f x) ![fderiv ℝ f x v, fderiv ℝ f x w]‖ ≤
          (B * G ^ 2) * ‖v‖ * ‖w‖ := by
      calc
        _ ≤ ‖iteratedFDeriv ℝ 2 g (f x)‖ *
            (‖fderiv ℝ f x v‖ * ‖fderiv ℝ f x w‖) := hOuterNorm
        _ ≤ B * ((G * ‖v‖) * (G * ‖w‖)) := by
          calc
            _ ≤ B * (‖fderiv ℝ f x v‖ * ‖fderiv ℝ f x w‖) :=
              mul_le_mul_of_nonneg_right hgH (by positivity)
            _ ≤ B * ((G * ‖v‖) * (G * ‖w‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hv hw
                (norm_nonneg _) (by positivity)) hB
        _ = (B * G ^ 2) * ‖v‖ * ‖w‖ := by ring
    have htermInner :
        ‖fderiv ℝ g (f x)
          (iteratedFDeriv ℝ 2 f x ![v, w])‖ ≤
          (A * H) * ‖v‖ * ‖w‖ := by
      have hinnerPoint :
          ‖iteratedFDeriv ℝ 2 f x ![v, w]‖ ≤ H * (‖v‖ * ‖w‖) := by
        calc
          _ ≤ ‖iteratedFDeriv ℝ 2 f x‖ * (‖v‖ * ‖w‖) := hInnerNorm
          _ ≤ H * (‖v‖ * ‖w‖) :=
            mul_le_mul_of_nonneg_right hfH (by positivity)
      calc
        _ ≤ ‖fderiv ℝ g (f x)‖ *
            ‖iteratedFDeriv ℝ 2 f x ![v, w]‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ ≤ A * (H * (‖v‖ * ‖w‖)) := by
          exact mul_le_mul hgD hinnerPoint (by positivity) (by positivity)
        _ = (A * H) * ‖v‖ * ‖w‖ := by ring
    have hcomp := hessian_slice_eq_iteratedFDeriv_two
      (hg.comp x hf) v w
    rw [← hcomp, hchain, houter, hinner]
    calc
      _ ≤ (B * G ^ 2) * ‖v‖ * ‖w‖ + (A * H) * ‖v‖ * ‖w‖ := by
        exact norm_add_le _ _ |>.trans (add_le_add htermOuter htermInner)
      _ = _ := by ring
  change ‖iteratedFDeriv ℝ 2 (g ∘ f) x‖ ≤ A * H + B * G ^ 2
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro m
  have hm : ![m 0, m 1] = m := by
    ext i
    fin_cases i <;> simp
  rw [← hm]
  simpa [Fin.prod_univ_two, mul_assoc, add_comm, add_left_comm, add_assoc] using
    hpoint (m 0) (m 1)

/-- A squared-level Hessian estimate transfers to its physical square root
once the level is positive. The lower-level and gradient bounds are kept
explicit, as are the first and second derivatives of the square root at the
actual value. -/
theorem norm_iteratedFDeriv_two_sqrt_comp_le
    {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hpos : 0 < f x)
    (G H A B : ℝ)
    (hG : 0 ≤ G) (hH : 0 ≤ H) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfD : ‖fderiv ℝ f x‖ ≤ G)
    (hfH : ‖iteratedFDeriv ℝ 2 f x‖ ≤ H)
    (hsqrtD : ‖fderiv ℝ Real.sqrt (f x)‖ ≤ A)
    (hsqrtH : ‖iteratedFDeriv ℝ 2 Real.sqrt (f x)‖ ≤ B) :
    ‖iteratedFDeriv ℝ 2 (fun y ↦ Real.sqrt (f y)) x‖ ≤ A * H + B * G ^ 2 := by
  have hsqrt : ContDiffAt ℝ 2 Real.sqrt (f x) :=
    Real.contDiffAt_sqrt (ne_of_gt hpos)
  exact norm_iteratedFDeriv_two_comp_le hsqrt hf G H A B hG hH hA hB
    hfD hfH hsqrtD hsqrtH

lemma fderiv_real_apply_eq_deriv_mul (f : ℝ → ℝ) (x v : ℝ) :
    fderiv ℝ f x v = deriv f x * v := by
  calc
    fderiv ℝ f x v = fderiv ℝ f x (v • (1 : ℝ)) := by simp
    _ = v • fderiv ℝ f x 1 := map_smul _ _ _
    _ = deriv f x * v := by rw [fderiv_apply_one_eq_deriv]; simp [smul_eq_mul, mul_comm]

/-- On levels at least one half, the first derivative of the scalar square
root has operator norm at most one. -/
theorem sqrt_first_derivative_norm_le_of_half_le {x : ℝ}
    (hx : (1 / 2 : ℝ) ≤ x) :
    ‖fderiv ℝ Real.sqrt x‖ ≤ 1 := by
  have hxpos : 0 < x := by linarith
  have hs : (1 / 2 : ℝ) ≤ Real.sqrt x := by
    have hsnonneg := Real.sqrt_nonneg x
    have hsSq := Real.sq_sqrt hxpos.le
    nlinarith
  have hfd := fderiv_sqrt (f := fun t : ℝ ↦ t) differentiableAt_id hxpos.ne'
  have hformula : fderiv ℝ Real.sqrt x =
      (1 / (2 * Real.sqrt x)) • fderiv ℝ (fun t : ℝ ↦ t) x := by
    simpa using hfd
  have hid : ‖fderiv ℝ (fun t : ℝ ↦ t) x‖ = 1 := by
    change ‖fderiv ℝ id x‖ = 1
    rw [(hasFDerivAt_id x).fderiv]
    simp
  rw [hformula]
  rw [norm_smul, Real.norm_eq_abs, hid, mul_one]
  have hcoef : 0 ≤ 1 / (2 * Real.sqrt x) := by positivity
  rw [abs_of_nonneg hcoef]
  apply (div_le_iff₀ (by positivity)).2
  nlinarith

/-- On levels at least one half, the Hessian operator norm of the scalar
square root is at most one. -/
theorem sqrt_hessian_norm_le_of_half_le {x : ℝ}
    (hx : (1 / 2 : ℝ) ≤ x) :
    ‖iteratedFDeriv ℝ 2 Real.sqrt x‖ ≤ 1 := by
  have hxpos : 0 < x := by linarith
  have hspos : 0 < Real.sqrt x := Real.sqrt_pos.2 hxpos
  have hs : (1 / 2 : ℝ) ≤ Real.sqrt x := by
    have hsSq := Real.sq_sqrt hxpos.le
    nlinarith [Real.sqrt_nonneg x]
  let D : ℝ := -(1 / Real.sqrt x) / (2 * Real.sqrt x) ^ 2
  have hden : HasDerivAt (fun t : ℝ ↦ 2 * Real.sqrt t)
      (1 / Real.sqrt x) x := by
    simpa [mul_comm, div_eq_mul_inv, hspos.ne'] using
      (Real.hasDerivAt_sqrt hxpos.ne').const_mul 2
  have hinv := hden.inv (by positivity)
  have hinv' : HasDerivAt (fun t : ℝ ↦ (2 * Real.sqrt t)⁻¹) D x := by
    change HasDerivAt (fun t : ℝ ↦ (2 * Real.sqrt t)⁻¹)
      (-(1 / Real.sqrt x) / (2 * Real.sqrt x) ^ 2) x
    exact hinv
  have hD_eq : D = -1 / (4 * x * Real.sqrt x) := by
    dsimp [D]
    rw [show (2 * Real.sqrt x) ^ 2 = 4 * x by
      rw [mul_pow, Real.sq_sqrt hxpos.le]
      ring]
    field_simp [hspos.ne', hxpos.ne']
  have hprodA : (1 / 2 : ℝ) * (1 / 2) ≤ x * (1 / 2) :=
    mul_le_mul_of_nonneg_right hx (by norm_num)
  have hprodB : x * (1 / 2) ≤ x * Real.sqrt x :=
    mul_le_mul_of_nonneg_left hs (by linarith)
  have hprod : (1 / 4 : ℝ) ≤ x * Real.sqrt x := by
    nlinarith [hprodA, hprodB]
  have hdenomPos : 0 < 4 * x * Real.sqrt x := by positivity
  have hdenomLower : 1 ≤ 4 * x * Real.sqrt x := by nlinarith
  have hDabs : |D| ≤ 1 := by
    rw [hD_eq]
    have hDneg : -1 / (4 * x * Real.sqrt x) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt hdenomPos)
    rw [abs_of_nonpos hDneg]
    have hDnorm : -(-1 / (4 * x * Real.sqrt x)) = 1 / (4 * x * Real.sqrt x) := by ring
    rw [hDnorm]
    exact (div_le_one hdenomPos).2 hdenomLower
  have hsqrtCont : ContDiffAt ℝ 2 Real.sqrt x :=
    Real.contDiffAt_sqrt hxpos.ne'
  have hform (z : ℝ) (hz : 0 < z) (w : ℝ) :
      fderiv ℝ Real.sqrt z w = (2 * Real.sqrt z)⁻¹ * w := by
    have h := fderiv_sqrt (f := fun t : ℝ ↦ t) differentiableAt_id hz.ne'
    simpa [ContinuousLinearMap.smul_apply, div_eq_mul_inv, mul_comm] using
      congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L w) h
  have hlocal (w : ℝ) :
      (fun z : ℝ ↦ fderiv ℝ Real.sqrt z w) =ᶠ[𝓝 x]
        (fun z ↦ (2 * Real.sqrt z)⁻¹ * w) := by
    filter_upwards [isOpen_Ioi.mem_nhds hxpos] with z hz
    exact hform z hz w
  have hsecond (v w : ℝ) :
      fderiv ℝ (fun z ↦ fderiv ℝ Real.sqrt z w) x v = D * w * v := by
    calc
      _ = fderiv ℝ (fun z ↦ (2 * Real.sqrt z)⁻¹ * w) x v := by
        exact congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L v) (hlocal w).fderiv_eq
      _ = deriv (fun z ↦ (2 * Real.sqrt z)⁻¹ * w) x * v :=
        fderiv_real_apply_eq_deriv_mul _ _ _
      _ = D * w * v := by rw [hinv'.mul_const w |>.deriv]
  apply ContinuousMultilinearMap.opNorm_le_bound (by norm_num)
  intro m
  have hm : ![m 0, m 1] = m := by
    ext i
    fin_cases i <;> simp
  rw [← hm]
  have hslice := hessian_slice_eq_iteratedFDeriv_two hsqrtCont (m 0) (m 1)
  rw [← hslice, hsecond]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  calc
    |D| * |m 1| * |m 0| = |D| * (|m 1| * |m 0|) := by ring
    _ ≤ 1 * (|m 1| * |m 0|) :=
      mul_le_mul_of_nonneg_right hDabs (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = 1 * (|m 0| * |m 1|) := by ring

end SteklovLean.Costa


