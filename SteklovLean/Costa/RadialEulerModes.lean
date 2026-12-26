module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic

@[expose] public section

/-! A real constant-coefficient mode equation and its exact exponential basis. -/
noncomputable section
namespace SteklovLean.Costa
open Filter
open scoped Topology

/-- Chain-rule derivative of an exponential with a linear real argument. -/
lemma deriv_exp_mul_const (a x : ℝ) :
    deriv (fun y : ℝ ↦ Real.exp (a * y)) x = Real.exp (a * x) * a := by
  have hlin : HasDerivAt (fun y : ℝ ↦ y * a) a x := by
    simpa using (hasDerivAt_id x).mul_const a
  simpa [mul_comm] using hlin.exp.deriv

/-- Every global C² solution of `u'' = n² u` is the exact linear combination
of its growing and decaying exponential modes. -/
lemma exists_exp_mode_decomposition {u : ℝ → ℝ} {n : ℝ} (hn : n ≠ 0)
    (hu : ContDiff ℝ 2 u)
    (hODE : ∀ x, deriv (deriv u) x = n ^ 2 * u x) :
    ∃ A B : ℝ, ∀ x, u x = A * Real.exp (n * x) + B * Real.exp (-n * x) := by
  have huDiff : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hdu : ContDiff ℝ 1 (deriv u) := hu.deriv'
  have hduDiff : Differentiable ℝ (deriv u) := hdu.differentiable (by norm_num)
  let a : ℝ → ℝ := fun x ↦ Real.exp (-n * x) * (deriv u x + n * u x)
  have hAdiff : Differentiable ℝ a := by
    dsimp [a]
    fun_prop
  have hda (x : ℝ) : deriv a x = 0 := by
    change deriv (fun y : ℝ ↦ Real.exp (-n * y) *
      (deriv u y + n * u y)) x = 0
    rw [deriv_fun_mul (by fun_prop) (by fun_prop)]
    rw [deriv_exp_mul_const (-n) x]
    rw [deriv_fun_add (hduDiff x) (by fun_prop)]
    rw [deriv_const_mul_field]
    rw [hODE x]
    ring
  have haConst : ∀ x, a x = a 0 := by
    intro x
    exact is_const_of_deriv_eq_zero hAdiff hda x 0
  let c : ℝ := a 0
  have hfirst (x : ℝ) : deriv u x + n * u x = c * Real.exp (n * x) := by
    have h := haConst x
    have hm : Real.exp (n * x) *
        (Real.exp (-n * x) * (deriv u x + n * u x)) = Real.exp (n * x) * c := by
      simpa [a, c] using congrArg (fun y : ℝ ↦ Real.exp (n * x) * y) h
    have he : Real.exp (n * x) * Real.exp (-n * x) = 1 := by
      rw [← Real.exp_add]
      simp
    calc
      deriv u x + n * u x =
          Real.exp (n * x) *
            (Real.exp (-n * x) * (deriv u x + n * u x)) := by
              calc
                _ = 1 * (deriv u x + n * u x) := by simp
                _ = (Real.exp (n * x) * Real.exp (-n * x)) *
                    (deriv u x + n * u x) := by rw [he]
                _ = _ := by ring
      _ = Real.exp (n * x) * c := hm
      _ = c * Real.exp (n * x) := by ring
  let b : ℝ → ℝ := fun x ↦ Real.exp (n * x) * u x
  let k : ℝ → ℝ := fun x ↦ b x - c / (2 * n) * Real.exp (2 * n * x)
  have hkDiff : Differentiable ℝ k := by
    dsimp [k, b]
    fun_prop
  have hdk (x : ℝ) : deriv k x = 0 := by
    have hdb : deriv b x = c * Real.exp (2 * n * x) := by
      change deriv (fun y : ℝ ↦ Real.exp (n * y) * u y) x = _
      rw [deriv_fun_mul (by fun_prop) (huDiff x)]
      rw [deriv_exp_mul_const n x]
      calc
        Real.exp (n * x) * n * u x + Real.exp (n * x) * deriv u x =
            Real.exp (n * x) * (deriv u x + n * u x) := by ring
        _ = Real.exp (n * x) * (c * Real.exp (n * x)) := by rw [hfirst x]
        _ = c * Real.exp (2 * n * x) := by
          calc
            _ = c * (Real.exp (n * x) * Real.exp (n * x)) := by ring
            _ = c * Real.exp (2 * n * x) := by
              rw [← Real.exp_add]
              congr 1
              ring_nf
    change deriv (fun y : ℝ ↦ b y - c / (2 * n) * Real.exp (2 * n * y)) x = 0
    rw [deriv_fun_sub (by fun_prop) (by fun_prop), hdb]
    rw [deriv_const_mul_field]
    rw [deriv_exp_mul_const (2 * n) x]
    have hden : 2 * n ≠ 0 := mul_ne_zero (by norm_num) hn
    field_simp
    ring
  have hkConst : ∀ x, k x = k 0 := by
    intro x
    exact is_const_of_deriv_eq_zero hkDiff hdk x 0
  let A : ℝ := c / (2 * n)
  let B : ℝ := u 0 - A
  refine ⟨A, B, ?_⟩
  intro x
  have h := hkConst x
  dsimp [k, b, A, B] at h
  have h0 : Real.exp (n * 0) = 1 := by simp
  have h2 : Real.exp (2 * n * 0) = 1 := by simp
  rw [h0, h2] at h
  have he : Real.exp (n * x) ≠ 0 := Real.exp_ne_zero _
  have hbx : Real.exp (n * x) * u x =
      (u 0 - c / (2 * n)) + c / (2 * n) * Real.exp (2 * n * x) := by
    linarith [h]
  have hmul : Real.exp (2 * n * x) * Real.exp (-n * x) = Real.exp (n * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hmul' : Real.exp (n * x) * Real.exp (-n * x) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    u x = (Real.exp (n * x) * u x) * Real.exp (-n * x) := by
      calc
        u x = u x * 1 := by simp
        _ = u x * (Real.exp (n * x) * Real.exp (-n * x)) := by rw [hmul']
        _ = (Real.exp (n * x) * u x) * Real.exp (-n * x) := by ring
    _ = ((u 0 - c / (2 * n)) + c / (2 * n) * Real.exp (2 * n * x)) *
        Real.exp (-n * x) := by rw [hbx]
    _ = A * Real.exp (n * x) + B * Real.exp (-n * x) := by
      dsimp [A, B]
      calc
        _ = (u 0 - c / (2 * n)) * Real.exp (-n * x) +
            (c / (2 * n)) *
              (Real.exp (2 * n * x) * Real.exp (-n * x)) := by ring
        _ = (u 0 - c / (2 * n)) * Real.exp (-n * x) +
            (c / (2 * n)) * Real.exp (n * x) := by rw [hmul]
        _ = c / (2 * n) * Real.exp (n * x) +
            (u 0 - c / (2 * n)) * Real.exp (-n * x) := by ring


/-- A global mode with at most linear growth at both ends vanishes for every
frequency strictly larger than one. -/
lemma exp_mode_zero_of_two_sided_linear_growth {u : ℝ → ℝ} {n A B C : ℝ}
    (hn : 1 < n)
    (hrep : ∀ x, u x = A * Real.exp (n * x) + B * Real.exp (-n * x))
    (hbound : ∀ x, |u x| ≤ C * Real.exp x) :
    ∀ x, u x = 0 := by
  let radialMode : ℝ → ℝ := fun x ↦ A + B * Real.exp (-2 * n * x)
  have hmul (x : ℝ) : Real.exp (-n * x) * u x = radialMode x := by
    rw [hrep]
    have h₁ : Real.exp (-n * x) * Real.exp (n * x) = 1 := by
      rw [← Real.exp_add]
      simp
    have h₂ : Real.exp (-n * x) * Real.exp (-n * x) = Real.exp (-2 * n * x) := by
      rw [← Real.exp_add]
      congr 1
      ring_nf
    dsimp [radialMode]
    calc
      Real.exp (-n * x) *
          (A * Real.exp (n * x) + B * Real.exp (-n * x)) =
          A * (Real.exp (-n * x) * Real.exp (n * x)) +
            B * (Real.exp (-n * x) * Real.exp (-n * x)) := by ring
      _ = A + B * Real.exp (-2 * n * x) := by rw [h₁, h₂]; ring
  have hboundMode (x : ℝ) :
      |radialMode x| ≤ C * Real.exp ((1 - n) * x) := by
    rw [← hmul x, abs_mul, abs_of_pos (Real.exp_pos (-n * x))]
    calc
      Real.exp (-n * x) * |u x| ≤ Real.exp (-n * x) * (C * Real.exp x) :=
        mul_le_mul_of_nonneg_left (hbound x) (le_of_lt (Real.exp_pos _))
      _ = C * Real.exp ((1 - n) * x) := by
        calc
          _ = C * (Real.exp (-n * x) * Real.exp x) := by ring
          _ = C * Real.exp ((1 - n) * x) := by
            rw [← Real.exp_add]
            congr 1
            ring_nf
  have harg : Tendsto (fun x : ℝ ↦ (1 - n) * x) atTop atBot := by
    exact (tendsto_const_mul_atBot_of_neg (by linarith : 1 - n < 0)).2 tendsto_id
  have hexpBound : Tendsto (fun x : ℝ ↦ Real.exp ((1 - n) * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp harg
  have hboundLimit : Tendsto (fun x : ℝ ↦ C * Real.exp ((1 - n) * x)) atTop (𝓝 0) := by
    simpa using hexpBound.const_mul C
  have hargDecay : Tendsto (fun x : ℝ ↦ (-2 * n) * x) atTop atBot := by
    exact (tendsto_const_mul_atBot_of_neg (by linarith : -2 * n < 0)).2 tendsto_id
  have hexpDecay : Tendsto (fun x : ℝ ↦ Real.exp ((-2 * n) * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hargDecay
  have hmodeLimit : Tendsto radialMode atTop (𝓝 A) := by
    have hmulLimit : Tendsto (fun x : ℝ ↦ B * Real.exp ((-2 * n) * x)) atTop (𝓝 0) := by
      simpa using hexpDecay.const_mul B
    simpa [radialMode] using tendsto_const_nhds.add hmulLimit
  have hmodeZero : Tendsto radialMode atTop (𝓝 0) := by
    have hevent : ∀ᶠ x in atTop,
        -(C * Real.exp ((1 - n) * x)) ≤ radialMode x ∧
          radialMode x ≤ C * Real.exp ((1 - n) * x) :=
      Eventually.of_forall fun x ↦ abs_le.mp (hboundMode x)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using hboundLimit.neg) hboundLimit
      (hevent.mono fun x hx ↦ hx.1) (hevent.mono fun x hx ↦ hx.2)
  have hA : A = 0 := tendsto_nhds_unique hmodeLimit hmodeZero
  have hBbound (x : ℝ) : |B| ≤ C * Real.exp ((n + 1) * x) := by
    have hu := hbound x
    rw [hrep, hA, zero_mul, zero_add] at hu
    have hpos : 0 < Real.exp (-n * x) := Real.exp_pos _
    have hmulExp : Real.exp (n * x) * Real.exp x = Real.exp ((n + 1) * x) := by
      rw [← Real.exp_add]
      congr 1
      ring_nf
    calc
      |B| = |B| * 1 := by simp
      _ = |B| * (Real.exp (-n * x) * Real.exp (n * x)) := by
        rw [← Real.exp_add]
        simp
      _ = (|B| * Real.exp (-n * x)) * Real.exp (n * x) := by ring
      _ = |B * Real.exp (-n * x)| * Real.exp (n * x) := by rw [abs_mul, abs_of_pos hpos]
      _ ≤ (C * Real.exp x) * Real.exp (n * x) :=
        mul_le_mul_of_nonneg_right hu (le_of_lt (Real.exp_pos _))
      _ = C * Real.exp ((n + 1) * x) := by
        calc
          _ = C * (Real.exp (n * x) * Real.exp x) := by ring
          _ = C * Real.exp ((n + 1) * x) := by rw [hmulExp]
  have hargB : Tendsto (fun x : ℝ ↦ (n + 1) * x) atBot atBot := by
    exact (tendsto_const_mul_atBot_of_pos (by linarith : 0 < n + 1)).2 tendsto_id
  have hexpB : Tendsto (fun x : ℝ ↦ Real.exp ((n + 1) * x)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hargB
  have hBlim : Tendsto (fun _ : ℝ ↦ |B|) atBot (𝓝 0) := by
    have hzero : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atBot (𝓝 0) := tendsto_const_nhds
    have hupper : Tendsto (fun x : ℝ ↦ C * Real.exp ((n + 1) * x)) atBot (𝓝 0) := by
      simpa using hexpB.const_mul C
    have h := tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ : ℝ ↦ (0 : ℝ)) (f := fun _ : ℝ ↦ |B|)
      (h := fun x : ℝ ↦ C * Real.exp ((n + 1) * x)) (b := atBot) (a := (0 : ℝ))
      hzero hupper
      (Eventually.of_forall fun _ ↦ abs_nonneg B)
      (Eventually.of_forall hBbound)
    simpa using h
  have hBabs : |B| = 0 := tendsto_nhds_unique (tendsto_const_nhds :
    Tendsto (fun _ : ℝ ↦ |B|) atBot (𝓝 |B|)) hBlim
  have hB : B = 0 := abs_eq_zero.mp hBabs
  intro x
  rw [hrep, hA, hB]
  simp


end SteklovLean.Costa
