module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

@[expose] public section

/-! The local area Hessian of a minimal surface under a normal variation. -/
noncomputable section
namespace SteklovLean.Costa
open Filter
open scoped Topology


/-- Varied tangent vectors in any orthonormal ambient frame. -/
def normalVariationTangent₁ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : Fin 3 → E) (a b u p t : ℝ) : E :=
  (1-t*u*a) • e 0 - (t*u*b) • e 1 + (t*p) • e 2

def normalVariationTangent₂ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : Fin 3 → E) (a b u q t : ℝ) : E :=
  -(t*u*b) • e 0 + (1+t*u*a) • e 1 + (t*q) • e 2

/-- The Gram determinant of a normal variation in an orthonormal tangent
frame, with trace-free symmetric second fundamental form. -/
def minimalNormalGram (a b u p q t : ℝ) : ℝ :=
  ((1-t*u*a)^2 + (t*u*b)^2 + (t*p)^2) *
    ((1+t*u*a)^2 + (t*u*b)^2 + (t*q)^2) -
    (-2*t*u*b + t^2*p*q)^2


/-- The same determinant calculation in an arbitrary orthonormal frame. -/
theorem normalVariationGram_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : OrthonormalBasis (Fin 3) ℝ E) (a b u p q t : ℝ) :
    let v := normalVariationTangent₁ e a b u p t
    let w := normalVariationTangent₂ e a b u q t
    inner ℝ v v * inner ℝ w w - (inner ℝ v w)^2 = minimalNormalGram a b u p q t := by
  dsimp only
  simp only [normalVariationTangent₁, normalVariationTangent₂, inner_add_left,
    inner_sub_left, inner_add_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, OrthonormalBasis.inner_eq_ite]
  norm_num [minimalNormalGram, Fin.isValue, Fin.reduceFinMk, inner_neg_left, inner_neg_right, real_inner_smul_left, real_inner_smul_right, Fin.ext_iff]
  ring

theorem minimalNormalGram_expansion (a b u p q t : ℝ) :
    minimalNormalGram a b u p q t =
      1 + (p^2+q^2-2*u^2*(a^2+b^2))*t^2 +
        (2*u*(a*(p^2-q^2)+2*b*p*q))*t^3 +
        (u^2*(a^2+b^2))^2*t^4 + u^2*(a^2+b^2)*(p^2+q^2)*t^4 := by
  unfold minimalNormalGram
  ring


/-- Second derivative of the square-root area density at a minimal base. -/
theorem sqrt_quartic_second (c d e : ℝ) :
    deriv (deriv (fun t : ℝ ↦ Real.sqrt (1+c*t^2+d*t^3+e*t^4))) 0 = c := by
  let f : ℝ → ℝ := fun t ↦ 1+c*t^2+d*t^3+e*t^4
  let f' : ℝ → ℝ := fun t ↦ 2*c*t+3*d*t^2+4*e*t^3
  have hf (t : ℝ) : HasDerivAt f (f' t) t := by
    dsimp [f, f']
    convert! (((hasDerivAt_const t 1).add
      ((hasDerivAt_id t).pow 2 |>.const_mul c)).add
      ((hasDerivAt_id t).pow 3 |>.const_mul d) |>.add
      ((hasDerivAt_id t).pow 4 |>.const_mul e)) using 1 <;> dsimp <;> ring
  have h0 : f 0 = 1 := by simp [f]
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < f t :=
    (hf 0).continuousAt.eventually (lt_mem_nhds (by rw [h0]; norm_num))
  have hd : deriv (fun t : ℝ ↦ Real.sqrt (f t)) =ᶠ[𝓝 0]
      (fun t ↦ f' t / (2 * Real.sqrt (f t))) := by
    filter_upwards [hpos] with t ht
    exact ((hf t).sqrt (ne_of_gt ht)).deriv
  have hfp : HasDerivAt f' (2*c) 0 := by
    dsimp [f']
    convert! ((((hasDerivAt_id (0 : ℝ)).const_mul (2*c)).add
      ((hasDerivAt_id (0 : ℝ)).pow 2 |>.const_mul (3*d))).add
      ((hasDerivAt_id (0 : ℝ)).pow 3 |>.const_mul (4*e))) using 1 <;> norm_num
  change deriv (deriv (fun t : ℝ ↦ Real.sqrt (f t))) 0 = c
  rw [hd.deriv_eq]
  have hs := hfp.div (((hf 0).sqrt (by rw [h0]; norm_num)).const_mul 2)
    (by rw [h0]; norm_num)
  change deriv (f' / fun y ↦ 2 * Real.sqrt (f y)) 0 = c
  rw [hs.deriv]
  simp [h0, f']
  ring

theorem minimalNormalGram_area_hessian (a b u p q : ℝ) :
    deriv (deriv (fun t : ℝ ↦ Real.sqrt (minimalNormalGram a b u p q t))) 0 =
      p^2+q^2 - 2*(a^2+b^2)*u^2 := by
  have he : (fun t : ℝ ↦ minimalNormalGram a b u p q t) =
      (fun t : ℝ ↦ 1 + (p^2+q^2-2*u^2*(a^2+b^2))*t^2 +
        (2*u*(a*(p^2-q^2)+2*b*p*q))*t^3 +
        ((u^2*(a^2+b^2))^2+u^2*(a^2+b^2)*(p^2+q^2))*t^4) := by
    funext t
    rw [minimalNormalGram_expansion]
    ring
  rw [show (fun t : ℝ ↦ Real.sqrt (minimalNormalGram a b u p q t)) =
      (fun t ↦ Real.sqrt (1 + (p^2+q^2-2*u^2*(a^2+b^2))*t^2 +
        (2*u*(a*(p^2-q^2)+2*b*p*q))*t^3 +
        ((u^2*(a^2+b^2))^2+u^2*(a^2+b^2)*(p^2+q^2))*t^4)) from congrArg (fun f : ℝ → ℝ ↦ fun t ↦ Real.sqrt (f t)) he]
  rw [sqrt_quartic_second]
  ring


end SteklovLean.Costa


