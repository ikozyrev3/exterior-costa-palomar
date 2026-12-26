module

public import SteklovLean.Costa.ExternalObliqueSchauderFirstOrder
public import SteklovLean.Costa.InputFree.ObliqueStep

@[expose] public section

/-!
# The oblique Schauder estimate

`obliqueSchauderHolder` proves the statement `GilbargTrudinger1983FlatObliqueSchauderHolder`.
-/

noncomputable section
namespace SteklovLean.Costa.InputFree
open Set Metric Filter Topology
open scoped ContDiff NNReal

local notation:max "D2" v:max => fderiv ℝ (fderiv ℝ v)

/-- The derivative along the flat side is the trace of the derivative. -/
theorem trace_line_deriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ρ : ℝ} {f : ℂ → V}
    {f' : ℂ → ℂ →L[ℝ] V} (hf : ContinuousOn f (halfOpen ρ))
    (hd : ∀ z ∈ halfInt ρ, HasFDerivAt f (f' z) z) (hf' : ContinuousOn f' (halfOpen ρ)) {x : ℝ}
    (hx : |x| < ρ) : HasDerivAt (fun x : ℝ => f x) (f' x 1) x := by
  have hρ : 0 < ρ := (abs_nonneg x).trans_lt hx
  have hreal {t : ℝ} (ht : |t| < ρ) : (t:ℂ) ∈ halfOpen ρ := ⟨by simpa using ht, by simpa using hρ, by simp⟩
  have key : HasFDerivWithinAt f (f' x) (halfOpen ρ) x := by
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨r, hr, hrb⟩ := Metric.continuousWithinAt_iff.mp (hf' x (hreal hx)) ε hε
    let δ := min (r/2) (ρ - |x|)
    have hδ : 0 < δ := lt_min (by positivity) (by linarith)
    have hdeep : Deep ρ δ x := ⟨by simp, by rw [Complex.ofReal_re]; exact min_le_right _ _, by
      have := min_le_right (r/2) (ρ - |x|)
      simp only [Complex.ofReal_im, add_zero, δ]; linarith [abs_nonneg x]⟩
    obtain ⟨hconv, hsub, hxA, hoA, hoi⟩ := half_ball hδ hdeep
    have hball : closedBall (x:ℂ) (δ/2) ∈ 𝓝 (x:ℂ) := closedBall_mem_nhds _ (by positivity)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hball, self_mem_nhdsWithin] with y hy hyS
    have h1 := mean_trace (f := fun z => f z - f' x z) (f' := fun z => f' z - f' x)
      (hf.sub (f' x).continuous.continuousOn) (fun z hz => (hd z hz).sub (f' x).hasFDerivAt) hconv hsub
      hoA hoi (N := ε) (fun z hz => by
        have h2 := hrb (hsub hz) (lt_of_le_of_lt (mem_closedBall.mp hz.1)
          (by have := min_le_left (r/2) (ρ - |x|); simp only [δ]; linarith))
        rw [dist_eq_norm] at h2; exact h2.le) hxA ⟨hy, hyS.2.2⟩
    have e : f y - f x - f' x (y - x) = f y - f' x y - (f x - f' x x) := by rw [map_sub]; abel
    rw [e]; exact h1
  have h2 : HasDerivWithinAt (fun t : ℝ => (t:ℂ)) 1 {t : ℝ | |t| < ρ} x :=
    ((hasDerivAt_id x).ofReal_comp).hasDerivWithinAt
  have h3 := key.comp_hasDerivWithinAt x h2 fun t ht => hreal ht
  exact h3.hasDerivAt ((isOpen_lt continuous_abs continuous_const).mem_nhds hx)

theorem halfOpen_subset_closure (ρ : ℝ) : halfOpen ρ ⊆ closure (halfInt ρ) := by
  intro z hz
  have hl : Tendsto (fun ε : ℝ => z - ε * Complex.I) (𝓝[>] 0) (𝓝 z) := by
    have hc : Continuous fun ε : ℝ => z - ε * Complex.I := by fun_prop
    have := hc.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hl ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < ρ + z.im by linarith [hz.2.1])] with ε hε
  have h1 : (z - ε * Complex.I).re = z.re := by simp
  have h2 : (z - ε * Complex.I).im = z.im - ε := by simp
  exact ⟨by rw [h1]; exact hz.1, by rw [h2]; linarith [hε.2], by rw [h2]; linarith [hε.1, hz.2.2]⟩

/-! ### Coordinates -/

/-- The identification of the planes. -/
def planeE : ℂ →L[ℝ] ℝ × ℝ := (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)

/-- Its inverse. -/
def planeC (z : ℝ × ℝ) : ℂ := ⟨z.1, z.2⟩

theorem planeE_apply (z : ℂ) : planeE z = (z.re, z.im) := rfl

theorem planeC_norm (z : ℝ × ℝ) : ‖planeC z‖ ≤ 2 * ‖z‖ := by
  have h := Complex.norm_le_abs_re_add_abs_im (planeC z)
  have h1 : |z.1| ≤ ‖z‖ := norm_fst_le z
  have h2 : |z.2| ≤ ‖z‖ := norm_snd_le z
  exact h.trans (by change |z.1| + |z.2| ≤ _; linarith)

theorem planeE_norm (z : ℂ) : ‖planeE z‖ ≤ ‖z‖ :=
  max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)

abbrev Hess2 := ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℝ × ℝ) ℝ

theorem hess_expand (h : Hess2) (x y : ℝ × ℝ) : h ![x, y] =
    x.1 * y.1 * h ![(1,0), (1,0)] + x.1 * y.2 * h ![(1,0), (0,1)] +
      x.2 * y.1 * h ![(0,1), (1,0)] + x.2 * y.2 * h ![(0,1), (0,1)] := by
  have hb (x : ℝ × ℝ) : x = x.1 • ((1:ℝ),(0:ℝ)) + x.2 • ((0:ℝ),(1:ℝ)) := by ext <;> simp
  have h1 (x y : ℝ × ℝ) : h ![x, y] = x.1 * h ![(1,0), y] + x.2 * h ![(0,1), y] := by
    have e (w : ℝ × ℝ) : h ![w, y] = h.toContinuousLinearMap ![0, y] 0 w := by
      change _ = h (Function.update ![0, y] 0 w)
      congr 1; ext i <;> fin_cases i <;> simp
    rw [e, e, e]
    conv_lhs => rw [hb x, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h2 (x y : ℝ × ℝ) : h ![x, y] = y.1 * h ![x, (1,0)] + y.2 * h ![x, (0,1)] := by
    have e (w : ℝ × ℝ) : h ![x, w] = h.toContinuousLinearMap ![x, 0] 1 w := by
      change _ = h (Function.update ![x, 0] 1 w)
      congr 1; ext i <;> fin_cases i <;> simp
    rw [e, e, e]
    conv_lhs => rw [hb y, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [h1, h2 (1,0) y, h2 (0,1) y]; ring

/-- The bilinear form of a multilinear one. -/
def toBil (h : Hess2) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  Complex.reCLM.smulRight (h ![(1,0), (1,0)] • Complex.reCLM + h ![(1,0), (0,1)] • Complex.imCLM) +
    Complex.imCLM.smulRight (h ![(0,1), (1,0)] • Complex.reCLM + h ![(0,1), (0,1)] • Complex.imCLM)

theorem toBil_apply (h : Hess2) (x y : ℂ) : toBil h x y = h ![planeE x, planeE y] := by
  rw [hess_expand]
  change x.re * (h ![(1,0), (1,0)] * y.re + h ![(1,0), (0,1)] * y.im) +
    x.im * (h ![(0,1), (1,0)] * y.re + h ![(0,1), (0,1)] * y.im) = _
  simp only [planeE_apply]; ring

theorem toBil_sub (h k : Hess2) : toBil (h - k) = toBil h - toBil k := by
  ext x y
  change toBil (h - k) x y = toBil h x y - toBil k x y
  rw [toBil_apply, toBil_apply, toBil_apply]; rfl

theorem toBil_norm (h : Hess2) : ‖toBil h‖ ≤ ‖h‖ := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg _) fun x y => ?_
  rw [toBil_apply]
  have h1 := h.le_opNorm ![planeE x, planeE y]
  rw [Fin.prod_univ_two] at h1
  refine h1.trans ?_
  have h2 : ‖planeE x‖ * ‖planeE y‖ ≤ ‖x‖ * ‖y‖ :=
    mul_le_mul (planeE_norm x) (planeE_norm y) (norm_nonneg _) (norm_nonneg _)
  calc _ = ‖h‖ * (‖planeE x‖ * ‖planeE y‖) := rfl
    _ ≤ ‖h‖ * (‖x‖ * ‖y‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = _ := by ring

theorem norm_le_toBil (h : Hess2) : ‖h‖ ≤ 4 * ‖toBil h‖ := by
  have h0 := hess_nonneg (toBil h)
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  have e : m = ![planeE (planeC (m 0)), planeE (planeC (m 1))] := by
    ext i <;> fin_cases i <;> rfl
  rw [Fin.prod_univ_two]
  have h1 := (toBil h).le_opNorm₂ (planeC (m 0)) (planeC (m 1))
  rw [toBil_apply, ← e] at h1
  refine h1.trans ?_
  have h2 := mul_le_mul (planeC_norm (m 0)) (planeC_norm (m 1)) (norm_nonneg _) (by positivity)
  have h3 := mul_le_mul_of_nonneg_left h2 h0
  linarith

theorem gen_continuous {X V : Type*} [NormedAddCommGroup X] [NormedAddCommGroup V] {T : X → V}
    (h : ∀ a b, ‖T a - T b‖ ≤ ‖a - b‖) : Continuous T :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]; exact h a b).continuous

theorem continuous_toBil : Continuous toBil :=
  gen_continuous (V := ℂ →L[ℝ] ℂ →L[ℝ] ℝ) fun a b => by rw [← toBil_sub]; exact toBil_norm _

/-! ### The problem of the statement -/

theorem holder_bound {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y} {C r : ℝ≥0}
    {s : Set X} (h : HolderOnWith C r f s) {x y : X} (hx : x ∈ s) (hy : y ∈ s) {t : ℝ} (ht : dist x y ≤ t) :
    dist (f x) (f y) ≤ C * t^(r:ℝ) := by
  refine (h.dist_le hx hy).trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
  exact Real.rpow_le_rpow dist_nonneg ht r.coe_nonneg

theorem planeE_mem {z : ℂ} (hz : z ∈ halfOpen (1/32)) : planeE z ∈ costaGTOuterHalfSquare := by
  have h1 := abs_lt.mp hz.1
  exact ⟨⟨h1.1.le, h1.2.le⟩, ⟨hz.2.1.le, hz.2.2⟩⟩

theorem planeE_mem_int {z : ℂ} (hz : z ∈ halfInt (1/32)) : planeE z ∈ costaGTOuterHalfSquareInterior := by
  have h1 := abs_lt.mp hz.1
  rw [costaGTOuterHalfSquareInterior, costaGTOuterHalfSquare, interior_prod_eq, interior_Icc, interior_Icc]
  exact ⟨⟨h1.1, h1.2⟩, ⟨hz.2.1, hz.2.2⟩⟩

theorem real_mem {x : ℝ} (hx : |x| < 1/32) : x ∈ costaGTBoundaryInterval ∧ x ∈ costaGTBoundaryIntervalInterior := by
  have h1 := abs_lt.mp hx
  refine ⟨⟨h1.1.le, h1.2.le⟩, ?_⟩
  rw [costaGTBoundaryIntervalInterior, costaGTBoundaryInterval, interior_Icc]; exact h1

theorem planeE_dist (z w : ℂ) : dist (planeE z) (planeE w) ≤ ‖z - w‖ := by
  rw [dist_eq_norm, ← map_sub]; exact planeE_norm _

variable {K : CostaGTFlatObliqueControls}

/-- The functions of a problem in complex notation. -/
def oblFun (P : CostaGTFlatObliqueC2Problem K) (d₁ d₂ : ℝ → ℝ) : OblFun where
  u z := P.solution (planeE z)
  g z := (P.solutionGradient (planeE z)).comp planeE
  H z := toBil (P.solutionHessian (planeE z))
  a z := ![P.a11 (planeE z), P.a12 (planeE z), P.a22 (planeE z)]
  d z := ⟨P.b1 (planeE z), P.b2 (planeE z)⟩
  c z := P.c (planeE z)
  f z := P.source (planeE z)
  β x := ⟨P.beta1 x, P.beta2 x⟩
  β' x := ⟨d₁ x, d₂ x⟩
  γ x := P.boundaryDerivative x

theorem complex_mk_norm {s t X Y : ℝ} (hs : |s| ≤ X) (ht : |t| ≤ Y) : ‖(⟨s, t⟩ : ℂ)‖ ≤ X + Y :=
  (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hs ht)

theorem complex_mk_sub (a b c d : ℝ) : (⟨a, b⟩ : ℂ) - ⟨c, d⟩ = ⟨a - c, b - d⟩ := rfl

/-- The common bound of the coefficients. -/
def coefJ (K : CostaGTFlatObliqueControls) (Bd Hd : ℝ≥0) : ℝ :=
  2 * (K.coefficientBound + K.coefficientHolder + K.boundaryVectorHolder + Bd + Hd)

theorem oblFun_data (P : CostaGTFlatObliqueC2Problem K) {Bd Hd : ℝ≥0} {d₁ d₂ : ℝ → ℝ}
    (hd₁ : ∀ x ∈ costaGTBoundaryIntervalInterior, HasDerivAt P.beta1 (d₁ x) x)
    (hd₂ : ∀ x ∈ costaGTBoundaryIntervalInterior, HasDerivAt P.beta2 (d₂ x) x)
    (hb₁ : ∀ x ∈ costaGTBoundaryInterval, ‖d₁ x‖ ≤ (Bd : ℝ))
    (hb₂ : ∀ x ∈ costaGTBoundaryInterval, ‖d₂ x‖ ≤ (Bd : ℝ))
    (hh₁ : HolderOnWith Hd K.alpha d₁ costaGTBoundaryInterval)
    (hh₂ : HolderOnWith Hd K.alpha d₂ costaGTBoundaryInterval) :
    ObData (1/32) K.ellipticityLower K.ellipticityUpper K.obliqueLower (2 * K.boundaryVectorBound)
      (coefJ K Bd Hd) K.alpha P.solutionSup (P.sourceHolder + P.boundaryDerivativeHolder)
      (oblFun P d₁ d₂) := by
  have hE : Continuous planeE := planeE.continuous
  have hmaps : MapsTo planeE (halfOpen (1/32)) costaGTOuterHalfSquare := fun z hz => planeE_mem hz
  have q1 : (0:ℝ) ≤ K.coefficientBound := K.coefficientBound.coe_nonneg
  have q2 : (0:ℝ) ≤ K.coefficientHolder := K.coefficientHolder.coe_nonneg
  have q3 : (0:ℝ) ≤ K.boundaryVectorHolder := K.boundaryVectorHolder.coe_nonneg
  have q4 : (0:ℝ) ≤ Bd := Bd.coe_nonneg
  have q5 : (0:ℝ) ≤ Hd := Hd.coe_nonneg
  have hcoef {f : ℝ × ℝ → ℝ} {N : ℝ≥0} (hf : HolderOnWith N K.alpha f costaGTOuterHalfSquare) {z w : ℂ}
      (hz : z ∈ halfOpen (1/32)) (hw : w ∈ halfOpen (1/32)) :
      |f (planeE z) - f (planeE w)| ≤ N * ‖z - w‖^(K.alpha:ℝ) := by
    have := holder_bound hf (planeE_mem hz) (planeE_mem hw) (planeE_dist z w)
    rwa [Real.dist_eq] at this
  have hline {f : ℝ → ℝ} {N : ℝ≥0} (hf : HolderOnWith N K.alpha f costaGTBoundaryInterval) {x y : ℝ}
      (hx : |x| < 1/32) (hy : |y| < 1/32) : |f x - f y| ≤ N * |x - y|^(K.alpha:ℝ) := by
    have := holder_bound hf (real_mem hx).1 (real_mem hy).1 (Real.dist_eq x y).le
    rwa [Real.dist_eq] at this
  have hpow (t : ℝ) (ht : 0 ≤ t) : 0 ≤ t^(K.alpha:ℝ) := Real.rpow_nonneg ht _
  have hO : IsOpen costaGTOuterHalfSquareInterior := isOpen_interior
  have hat {z : ℂ} (hz : z ∈ halfInt (1/32)) : ContDiffAt ℝ 2 P.solution (planeE z) :=
    P.solution_regular_interior.contDiffAt (hO.mem_nhds (planeE_mem_int hz))
  have hsm : ContDiffOn ℝ 2 (fun z => P.solution (planeE z)) (halfInt (1/32)) :=
    P.solution_regular_interior.comp planeE.contDiff.contDiffOn fun z hz => planeE_mem_int hz
  have hud : ∀ z ∈ halfInt (1/32), HasFDerivAt (fun z => P.solution (planeE z))
      ((P.solutionGradient (planeE z)).comp planeE) z := fun z hz => by
    rw [P.solution_gradient_eq_fderiv _ (planeE_mem_int hz)]
    exact ((hat hz).differentiableAt (by simp)).hasFDerivAt.comp z planeE.hasFDerivAt
  have hgd : ∀ z ∈ halfInt (1/32), HasFDerivAt (fun z => (P.solutionGradient (planeE z)).comp planeE)
      (toBil (P.solutionHessian (planeE z))) z := fun z hz => by
    have h1 : DifferentiableAt ℝ (fderiv ℝ P.solution) (planeE z) :=
      ((hat hz).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have h2 : HasFDerivAt (fun z => fderiv ℝ P.solution (planeE z))
        ((D2 P.solution (planeE z)).comp planeE) z := h1.hasFDerivAt.comp z planeE.hasFDerivAt
    have h3 := h2.clm_comp (hasFDerivAt_const planeE z)
    refine (h3.congr_fderiv ?_).congr_of_eventuallyEq ?_
    · ext x y
      change _ = toBil (P.solutionHessian (planeE z)) x y
      rw [toBil_apply, P.solution_hessian_eq_iteratedFDeriv _ (planeE_mem_int hz), iteratedFDeriv_two_apply]
      simp
    · filter_upwards [(isOpen_halfInt (1/32)).mem_nhds hz] with w hw
      rw [P.solution_gradient_eq_fderiv _ (planeE_mem_int hw)]
  have hgc : ContinuousOn (fun z => (P.solutionGradient (planeE z)).comp planeE) (halfOpen (1/32)) :=
    (P.solution_gradient_continuous.comp hE.continuousOn hmaps).clm_comp continuousOn_const
  have huc : ContinuousOn (fun z => P.solution (planeE z)) (halfOpen (1/32)) :=
    P.solution_continuous.comp hE.continuousOn hmaps
  have hHc : ContinuousOn (fun z => toBil (P.solutionHessian (planeE z))) (halfOpen (1/32)) :=
    continuous_toBil.comp_continuousOn (P.solution_hessian_continuous.comp hE.continuousOn hmaps)
  have hcc {f : ℝ × ℝ → ℝ} {N : ℝ≥0} (hf : HolderOnWith N K.alpha f costaGTOuterHalfSquare) :
      ContinuousOn (fun z => f (planeE z)) (halfOpen (1/32)) :=
    (hf.continuousOn K.alpha_pos).comp hE.continuousOn hmaps
  have hhc (m : Fin 2 → ℝ × ℝ) : ContinuousOn (fun z => P.solutionHessian (planeE z) m) (halfOpen (1/32)) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℝ × ℝ) ℝ m).continuous.comp_continuousOn
      (P.solution_hessian_continuous.comp hE.continuousOn hmaps)
  have hgv (v : ℝ × ℝ) : ContinuousOn (fun z => P.solutionGradient (planeE z) v) (halfOpen (1/32)) :=
    (P.solution_gradient_continuous.comp hE.continuousOn hmaps).clm_apply continuousOn_const
  have heq : EqOn (fun z => costaGTFlatOperatorJet P.a11 P.a12 P.a22 P.b1 P.b2 P.c (P.solution (planeE z))
      (P.solutionGradient (planeE z)) (P.solutionHessian (planeE z)) (planeE z))
      (fun z => P.source (planeE z)) (halfOpen (1/32)) := by
    refine EqOn.of_subset_closure (s := halfInt (1/32)) (fun z hz => ?_) ?_ (hcc P.source_holder)
      (halfInt_subset _) (halfOpen_subset_closure _)
    · have h1 := P.equation _ (planeE_mem_int hz)
      rw [P.solution_gradient_eq_fderiv _ (planeE_mem_int hz),
        P.solution_hessian_eq_iteratedFDeriv _ (planeE_mem_int hz)]
      exact h1
    · exact ((((((hcc P.a11_holder).mul (hhc _)).add ((hcc P.a12_holder).mul ((hhc _).add (hhc _)))).add
        ((hcc P.a22_holder).mul (hhc _))).add ((hcc P.b1_holder).mul (hgv _))).add
        ((hcc P.b2_holder).mul (hgv _))).add ((hcc P.c_holder).mul huc)
  have e1 : planeE 1 = ((1:ℝ), (0:ℝ)) := by simp [planeE_apply]
  have eI : planeE Complex.I = ((0:ℝ), (1:ℝ)) := by simp [planeE_apply]
  have epair (L : ℝ × ℝ →L[ℝ] ℝ) (s t : ℝ) : L (s, t) = s * L (1,0) + t * L (0,1) := by
    have : ((s, t) : ℝ × ℝ) = s • ((1:ℝ),(0:ℝ)) + t • ((0:ℝ),(1:ℝ)) := by ext <;> simp
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hJ1 {X t : ℝ} (hX : X ≤ coefJ K Bd Hd) (ht : 0 ≤ t) : X * t ≤ coefJ K Bd Hd * t :=
    mul_le_mul_of_nonneg_right hX ht
  refine
    { trace := ⟨hsm, hHc, fun z hz => ?_⟩
      ucont := huc
      gcont := hgc
      uderiv := hud
      gderiv := hgd
      sup := fun z hz => P.solution_bound _ (planeE_mem hz)
      ell := fun z hz x y => ?_
      a_holder := fun z hz w hw i => ?_
      d_sup := fun z hz => ?_
      d_holder := fun z hz w hw => ?_
      c_sup := fun z hz => ?_
      c_holder := fun z hz w hw => ?_
      f_holder := fun z hz w hw => ?_
      eqn := fun z hz => ?_
      β_im := fun x hx => P.oblique x (real_mem hx).1
      β_sup := fun x hx => ?_
      β_holder := fun x y hx hy => ?_
      β'_sup := fun x hx => ?_
      β'_holder := fun x y hx hy => ?_
      γ_holder := fun x y hx hy => ?_
      line := fun x hx => ?_ }
  · have h1 : fderiv ℝ (fun z => P.solution (planeE z)) =ᶠ[𝓝 z]
        fun z => (P.solutionGradient (planeE z)).comp planeE := by
      filter_upwards [(isOpen_halfInt (1/32)).mem_nhds hz] with w hw using (hud w hw).fderiv
    change toBil (P.solutionHessian (planeE z)) = D2 (fun z => P.solution (planeE z)) z
    rw [h1.fderiv_eq, (hgd z hz).fderiv]
  · exact P.elliptic _ (planeE_mem hz) (x, y)
  · have hp := hpow _ (norm_nonneg (z - w))
    have hN : (K.coefficientHolder:ℝ) ≤ coefJ K Bd Hd := by unfold coefJ; linarith
    fin_cases i
    · exact (hcoef P.a11_holder hz hw).trans (hJ1 hN hp)
    · exact (hcoef P.a12_holder hz hw).trans (hJ1 hN hp)
    · exact (hcoef P.a22_holder hz hw).trans (hJ1 hN hp)
  · refine (complex_mk_norm (P.b1_bound _ (planeE_mem hz)) (P.b2_bound _ (planeE_mem hz))).trans ?_
    unfold coefJ; linarith
  · have hp := hpow _ (norm_nonneg (z - w))
    change ‖(⟨_, _⟩ : ℂ) - ⟨_, _⟩‖ ≤ _
    rw [complex_mk_sub]
    refine (complex_mk_norm (hcoef P.b1_holder hz hw) (hcoef P.b2_holder hz hw)).trans ?_
    rw [← add_mul]
    exact hJ1 (by unfold coefJ; linarith) hp
  · exact (P.c_bound _ (planeE_mem hz)).trans (by unfold coefJ; linarith)
  · exact (hcoef P.c_holder hz hw).trans (hJ1 (by unfold coefJ; linarith) (hpow _ (norm_nonneg _)))
  · refine (hcoef P.source_holder hz hw).trans (mul_le_mul_of_nonneg_right ?_ (hpow _ (norm_nonneg _)))
    linarith [P.boundaryDerivativeHolder.coe_nonneg]
  · have h1 := heq hz
    simp only [costaGTFlatOperatorJet] at h1
    change opA ![_, _, _] (toBil _) + P.solutionGradient (planeE z) (P.b1 (planeE z), P.b2 (planeE z)) +
      P.c (planeE z) * P.solution (planeE z) = P.source (planeE z)
    rw [epair, ← h1]
    simp only [opA, toBil_apply, e1, eI, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · refine (complex_mk_norm (P.beta1_bound _ (real_mem hx).1) (P.beta2_bound _ (real_mem hx).1)).trans ?_
    linarith
  · change ‖(⟨_, _⟩ : ℂ) - ⟨_, _⟩‖ ≤ _
    rw [complex_mk_sub]
    refine (complex_mk_norm (hline P.beta1_holder hx hy) (hline P.beta2_holder hx hy)).trans ?_
    rw [← add_mul]
    exact hJ1 (by unfold coefJ; linarith) (hpow _ (abs_nonneg _))
  · refine (complex_mk_norm (hb₁ _ (real_mem hx).1) (hb₂ _ (real_mem hx).1)).trans ?_
    unfold coefJ; linarith
  · change ‖(⟨_, _⟩ : ℂ) - ⟨_, _⟩‖ ≤ _
    rw [complex_mk_sub]
    refine (complex_mk_norm (hline hh₁ hx hy) (hline hh₂ hx hy)).trans ?_
    rw [← add_mul]
    exact hJ1 (by unfold coefJ; linarith) (hpow _ (abs_nonneg _))
  · refine (hline P.boundary_derivative_holder hx hy).trans
      (mul_le_mul_of_nonneg_right ?_ (hpow _ (abs_nonneg _)))
    linarith [P.sourceHolder.coe_nonneg]
  · -- the derivative of the boundary condition
    have hx' := (real_mem hx).2
    have hre (t : ℝ) : planeE (t:ℂ) = (t, 0) := by simp [planeE_apply]
    have t1 := trace_line_deriv huc hud hgc hx
    have t2 := trace_line_deriv hgc hgd hHc hx
    have t3 (v : ℂ) : HasDerivAt (fun t : ℝ => P.solutionGradient (planeE (t:ℂ)) (planeE v))
        (toBil (P.solutionHessian (planeE (x:ℂ))) 1 v) x :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt x t2
    have h1 := t3 1
    have h2 := t3 Complex.I
    rw [e1] at h1
    rw [eI] at h2
    have h3 := (((hd₁ x hx').mul h1).add ((hd₂ x hx').mul h2)).add t1
    have h4 : HasDerivAt P.boundaryData (P.boundaryDerivative x) x := by
      rw [P.boundary_derivative_eq_deriv x hx']
      exact ((P.boundary_regular_interior.contDiffAt (isOpen_interior.mem_nhds hx')).differentiableAt
        (by simp)).hasDerivAt
    have h5 := h3.unique (h4.congr_of_eventuallyEq (by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with t ht
      have := P.robin_boundary t (real_mem ht).1
      rw [← hre] at this
      exact this))
    change toBil (P.solutionHessian (planeE (x:ℂ))) 1 ⟨P.beta1 x, P.beta2 x⟩ +
      P.solutionGradient (planeE (x:ℂ)) (d₁ x, d₂ x) + P.solutionGradient (planeE (x:ℂ)) (planeE 1) =
        P.boundaryDerivative x
    rw [← h5, clm_plane _ ⟨P.beta1 x, P.beta2 x⟩, epair]
    change _ = d₁ x * P.solutionGradient (planeE (x:ℂ)) (1,0) + P.beta1 x * _ +
      (d₂ x * P.solutionGradient (planeE (x:ℂ)) (0,1) + P.beta2 x * _) +
      P.solutionGradient (planeE (x:ℂ)) (planeE 1)
    ring

end SteklovLean.Costa.InputFree

namespace SteklovLean.Costa
open Set InputFree
open scoped NNReal

/-- **The oblique Schauder estimate.** It proves `GilbargTrudinger1983FlatObliqueSchauderHolder`. -/
theorem obliqueSchauderHolder : GilbargTrudinger1983FlatObliqueSchauderHolder := by
  intro K Bd Hd
  have hα : (0:ℝ) < K.alpha := by exact_mod_cast K.alpha_pos
  obtain ⟨N, hN, H⟩ := oblique_estimate (ρ := 1/32) (B := 2 * K.boundaryVectorBound) (J := coefJ K Bd Hd)
    (by norm_num) K.ellipticityLower_pos K.ellipticityUpper_pos K.obliqueLower_pos (by positivity)
    (by unfold coefJ; positivity) hα K.alpha_lt_one
  let C : ℝ := 8 * 64^3 * N + 1
  have hC : 0 < C := by positivity
  let C' : ℝ≥0 := ⟨C, hC.le⟩
  refine ⟨C', by exact_mod_cast hC, ?_⟩
  rintro P ⟨A, hA⟩ ⟨d₁, d₂, -, -, hd₁, hd₂, hb₁, hb₂, hh₁, hh₂⟩
  have hD := oblFun_data P hd₁ hd₂ hb₁ hb₂ hh₁ hh₂
  have s1 := P.solutionSup.coe_nonneg
  have s2 := P.sourceSup.coe_nonneg
  have s3 := P.sourceHolder.coe_nonneg
  have s4 := P.boundarySup.coe_nonneg
  have s5 := P.boundaryDerivativeSup.coe_nonneg
  have s6 := P.boundaryDerivativeHolder.coe_nonneg
  have hHd (z w : ℂ) : ‖(oblFun P d₁ d₂).H z - (oblFun P d₁ d₂).H w‖ ≤
      ‖P.solutionHessian (planeE z) - P.solutionHessian (planeE w)‖ := by
    change ‖toBil _ - toBil _‖ ≤ _
    rw [← toBil_sub]; exact toBil_norm _
  have hM : HW (1/32) K.alpha A (oblFun P d₁ d₂).H := by
    intro x y δ hδ hx hy
    have hδ1 : δ ≤ 1 := hx.le_rho.trans (by norm_num)
    have h1 := holder_bound hA (planeE_mem (hx.mem hδ)) (planeE_mem (hy.mem hδ)) (planeE_dist x y)
    rw [dist_eq_norm] at h1
    have h2 : δ^2 * δ^(K.alpha:ℝ) ≤ 1 :=
      (mul_le_mul (by nlinarith : δ^2 ≤ 1) (Real.rpow_le_one hδ.le hδ1 hα.le)
        (Real.rpow_nonneg hδ.le _) zero_le_one).trans_eq (one_mul 1)
    calc _ ≤ 1 * ‖(oblFun P d₁ d₂).H x - (oblFun P d₁ d₂).H y‖ :=
          mul_le_mul_of_nonneg_right h2 (hess_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact (hHd x y).trans h1
  obtain ⟨hW, hsup⟩ := H _ A P.solutionSup (P.sourceHolder + P.boundaryDerivativeHolder)
    A.coe_nonneg (by positivity) s1 hD hM
  let T : ℝ := P.solutionSup + (P.sourceHolder + P.boundaryDerivativeHolder)
  let R : ℝ := P.solutionSup + P.sourceSup + P.sourceHolder + P.boundarySup +
    P.boundaryDerivativeSup + P.boundaryDerivativeHolder
  have hT : 0 ≤ T := by positivity
  have hTR : T ≤ R := by simp only [T, R]; linarith
  have hCR : 8 * 64^3 * (N * T) + P.solutionSup ≤ C * R := by
    have h1 : N * T ≤ N * R := mul_le_mul_of_nonneg_left hTR hN
    have h2 : (P.solutionSup : ℝ) ≤ R := by simp only [R]; linarith
    simp only [C]; linarith
  have hNT : 0 ≤ N * T := by positivity
  have hdeep {z : CostaGTPlane} (hz : z ∈ costaGTInnerHalfSquare) :
      Deep (1/32) (1/64) (planeC z) := by
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hz
    have h5 : |z.1| ≤ 1/64 := abs_le.mpr ⟨h1, h2⟩
    refine ⟨h4, ?_, ?_⟩
    · change 1/64 ≤ 1/32 - |z.1|; linarith
    · change 1/64 ≤ 1/32 + z.2; linarith
  have hcast : ((C' * (P.solutionSup + P.sourceSup + P.sourceHolder + P.boundarySup +
      P.boundaryDerivativeSup + P.boundaryDerivativeHolder) : ℝ≥0) : ℝ) = C * R := by push_cast; rfl
  refine ⟨fun z hz => ?_, fun z hz w hw => ?_⟩
  · have hx := hdeep hz
    obtain ⟨k1, k2⟩ := hsup _ (1/64) (by norm_num) hx
    change _ ≤ N * T at k1
    change _ ≤ N * T at k2
    rw [hcast]
    have h0 : 0 ≤ ‖(oblFun P d₁ d₂).g (planeC z)‖ := norm_nonneg _
    refine ⟨?_, ?_, ?_⟩
    · have := hD.sup _ (hx.mem (by norm_num))
      change ‖P.solution z‖ ≤ _ at this
      linarith
    · have h1 : ‖P.solutionGradient z‖ ≤ 2 * ‖(oblFun P d₁ d₂).g (planeC z)‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
        have h2 := ((oblFun P d₁ d₂).g (planeC z)).le_opNorm (planeC y)
        have h3 := mul_le_mul_of_nonneg_left (planeC_norm y) h0
        change ‖P.solutionGradient z y‖ ≤ _ at h2
        linarith
      linarith
    · have h1 := norm_le_toBil (P.solutionHessian z)
      change _ ≤ 4 * ‖(oblFun P d₁ d₂).H (planeC z)‖ at h1
      linarith
  · have hx := hdeep hz
    have hy := hdeep hw
    rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ K.alpha.coe_nonneg, ← ENNReal.coe_mul,
      ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_rpow, coe_nndist,
      coe_nndist]
    rw [hcast, dist_eq_norm]
    have h1 := hW _ _ (1/64) (by norm_num) hx hy
    change _ ≤ N * T * _ at h1
    have h2 := norm_le_toBil (P.solutionHessian z - P.solutionHessian w)
    rw [toBil_sub] at h2
    change _ ≤ 4 * ‖(oblFun P d₁ d₂).H (planeC z) - (oblFun P d₁ d₂).H (planeC w)‖ at h2
    have h3 : (1/64:ℝ) ≤ (1/64:ℝ)^(K.alpha:ℝ) :=
      Real.self_le_rpow_of_le_one (by norm_num) (by norm_num) K.alpha_lt_one.le
    have h4 : ‖planeC z - planeC w‖^(K.alpha:ℝ) ≤ 2 * (dist z w)^(K.alpha:ℝ) := by
      have e : planeC z - planeC w = planeC (z - w) := rfl
      calc _ ≤ (2 * dist z w)^(K.alpha:ℝ) := by
            refine Real.rpow_le_rpow (norm_nonneg _) ?_ hα.le
            rw [e, dist_eq_norm]; exact planeC_norm _
        _ = 2^(K.alpha:ℝ) * (dist z w)^(K.alpha:ℝ) := Real.mul_rpow (by norm_num) dist_nonneg
        _ ≤ _ := mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le one_le_two
            K.alpha_lt_one.le).trans_eq (Real.rpow_one 2)) (Real.rpow_nonneg dist_nonneg _)
    have h5 : 0 ≤ (dist z w)^(K.alpha:ℝ) := Real.rpow_nonneg dist_nonneg _
    have h6 := mul_le_mul_of_nonneg_left h4 hNT
    have h7 : (1/64:ℝ)^2 * (1/64) * ‖(oblFun P d₁ d₂).H (planeC z) - (oblFun P d₁ d₂).H (planeC w)‖ ≤
        (1/64:ℝ)^2 * (1/64:ℝ)^(K.alpha:ℝ) * ‖(oblFun P d₁ d₂).H (planeC z) - (oblFun P d₁ d₂).H (planeC w)‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by norm_num)) (hess_nonneg _)
    have h8 : (8 * 64^3 * (N * T)) * (dist z w)^(K.alpha:ℝ) ≤ C * R * (dist z w)^(K.alpha:ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) h5
    linarith

end SteklovLean.Costa
