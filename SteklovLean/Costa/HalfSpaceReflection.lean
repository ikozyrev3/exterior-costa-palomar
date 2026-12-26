module

public import SteklovLean.Costa.HalfSpaceSeriesDerivative

@[expose] public section

noncomputable section
namespace SteklovLean.Costa.HalfSpaceReflection
open Set Filter Topology
open scoped ContDiff

abbrev P := ℝ × ℝ
def upper : Set P := Ici 0 ×ˢ univ
def lower : Set P := Iic 0 ×ˢ univ
def N : P →L[ℝ] P := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0
def T : P →L[ℝ] P := (0 : P →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
def R (n : ℕ) : P →L[ℝ] P := T + (-(8:ℝ)^n) • N

theorem R_apply (n : ℕ) (x : P) : R n x = (-(8:ℝ)^n * x.1,x.2) := by
  simp [R,T,N,smul_eq_mul]

theorem R_maps (n : ℕ) : MapsTo (R n) lower upper := by
  intro x hx
  rw [R_apply]
  exact ⟨show (0:ℝ) ≤ -(8:ℝ)^n * x.1 from mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) (show x.1 ≤ 0 from hx.1),trivial⟩

theorem R_norm (n : ℕ) : ‖R n‖ ≤ (8:ℝ)^n := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [R_apply,Prod.norm_def,Prod.norm_def x]
  simp only [norm_mul,norm_neg,Real.norm_of_nonneg (show 0 ≤ (8:ℝ)^n by positivity)]
  exact max_le (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
    ((le_max_right _ _).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))))

def weight (k n : ℕ) : ℝ := costaReflectionWeight n * (-(8:ℝ)^n)^k

theorem weight_norm (k n : ℕ) :
    ‖weight k n‖ = ‖costaReflectionWeight n‖ * ((8:ℝ)^n)^k := by
  rw [weight,norm_mul,norm_pow,norm_neg,Real.norm_of_nonneg (show 0 ≤ (8:ℝ)^n by positivity)]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def reflect (k : ℕ) (f : P → F) (x : P) : F := ∑' n, weight k n • f (R n x)

theorem reflect_eq (k : ℕ) (f : P → F) {x : P} (hx : x.1 = 0) :
    reflect k f x = f x := by
  have hr (n : ℕ) : R n x = x := by rw [R_apply]; ext <;> simp [hx]
  simp only [reflect,hr]
  exact (costaReflectionWeight_trace k (f x)).tsum_eq

variable [CompleteSpace F]

theorem reflect_sum (k : ℕ) {f : P → F} {C : ℝ} (hb : ∀ x ∈ upper, ‖f x‖ ≤ C)
    {x : P} (hx : x ∈ lower) : HasSum (fun n => weight k n • f (R n x)) (reflect k f x) := by
  apply Summable.hasSum
  apply Summable.of_norm_bounded ((costaReflectionWeight_summable k).mul_right C)
  intro n
  rw [norm_smul,← weight_norm]
  exact mul_le_mul_of_nonneg_left (hb _ (R_maps n hx)) (norm_nonneg _)

/-- The normal component of the differential increases the moment index by one.
The tangential component keeps its index. -/
theorem reflect_deriv (k : ℕ) {f : P → F} {g : P → P →L[ℝ] F}
    (hd : ∀ x ∈ upper, HasFDerivWithinAt f (g x) upper x)
    (hg : ContinuousOn g upper) {C D : ℝ}
    (hb : ∀ x ∈ upper, ‖f x‖ ≤ C) (hb' : ∀ x ∈ upper, ‖g x‖ ≤ D)
    {x : P} (hx : x ∈ lower) :
    HasFDerivWithinAt (reflect k f)
      ((reflect k g x).comp T + (reflect (k+1) g x).comp N) lower x := by
  let s : Set P := Iio 0 ×ˢ univ
  have hs : closure s = lower := by simp [s,lower,closure_prod_eq]
  let A := fun n y => weight k n • f (R n y)
  let B := fun n y => weight k n • (g (R n y)).comp (R n)
  have hA (n : ℕ) (y : P) (hy : y ∈ closure s) : HasFDerivWithinAt (A n) (B n y) (closure s) y := by
    rw [hs] at hy ⊢
    exact ((hd _ (R_maps n hy)).comp y (R n).hasFDerivAt.hasFDerivWithinAt
      (R_maps n)).const_smul _
  have hB (n : ℕ) : ContinuousOn (B n) (closure s) := by
    rw [hs]
    exact (continuousOn_const (c := weight k n)).smul (((ContinuousLinearMap.compL ℝ P P F).flip (R n)).continuous.comp_continuousOn
      (hg.comp (R n).continuous.continuousOn (R_maps n)))
  have ha (n : ℕ) (y : P) (hy : y ∈ closure s) :
      ‖A n y‖ ≤ ‖costaReflectionWeight n‖ * ((8:ℝ)^n)^k * C := by
    rw [hs] at hy
    rw [← weight_norm]
    exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hb _ (R_maps n hy)) (norm_nonneg _))
  have hbb (n : ℕ) (y : P) (hy : y ∈ closure s) :
      ‖B n y‖ ≤ ‖costaReflectionWeight n‖ * ((8:ℝ)^n)^(k+1) * D := by
    rw [hs] at hy
    dsimp [B]
    rw [norm_smul,weight_norm,pow_succ]
    have h := ((g (R n y)).opNorm_comp_le (R n)).trans
      (mul_le_mul (hb' _ (R_maps n hy)) (R_norm n) (norm_nonneg _) ((norm_nonneg _).trans (hb' _ (R_maps n hy))))
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ‖costaReflectionWeight n‖ * ((8:ℝ)^n)^k)).trans_eq
      (by simp only [Real.norm_eq_abs]; ring)
  have h := costa_hasFDerivWithinAt_tsum_closure (isOpen_Iio.prod isOpen_univ)
    ((convex_Iio (0:ℝ)).prod (convex_univ)) hA hB
    ((costaReflectionWeight_summable k).mul_right C)
    ((costaReflectionWeight_summable (k+1)).mul_right D) ha hbb (hs.symm ▸ hx)
  have he : HasSum (fun n => B n x)
      ((reflect k g x).comp T + (reflect (k+1) g x).comp N) := by
    let L := (ContinuousLinearMap.compL ℝ P P F).flip
    refine (((L T).hasSum (reflect_sum k hb' hx)).add
      ((L N).hasSum (reflect_sum (k+1) hb' hx))).congr_fun ?_
    intro n
    symm
    change (weight k n • g (R n x)).comp T + (weight (k+1) n • g (R n x)).comp N = _
    have hw : weight (k+1) n = weight k n * (-(8:ℝ)^n) := by simp [weight,pow_succ,mul_assoc]
    apply ContinuousLinearMap.ext
    intro w
    simp only [B,hw,add_apply,ContinuousLinearMap.comp_apply,
      smul_apply,mul_smul]
    have e : R n w = T w + (-(8:ℝ)^n) • N w := rfl
    rw [e,map_add,map_smul,smul_add]
  rw [show closure (Iio (0:ℝ) ×ˢ (univ : Set ℝ)) = lower from hs,he.tsum_eq] at h
  exact h

end SteklovLean.Costa.HalfSpaceReflection
