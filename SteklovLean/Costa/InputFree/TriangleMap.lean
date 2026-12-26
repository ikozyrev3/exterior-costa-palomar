module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import SteklovLean.Costa.TorusSymmetryDomains

@[expose] public section

/-!
# The Weierstrass function on the fundamental triangle

The triangle `0 < y < x < 1/2` is a fundamental domain of the symmetry group of the Costa surface.
The function `℘` maps it injectively into the open fourth quadrant, and `℘'²` is injective on it.
-/

noncomputable section
namespace SteklovLean.Costa
open Complex Set Metric Filter Topology
open scoped ComplexConjugate

/-- The open fundamental triangle, with vertices `0`, `1/2` and `(1+i)/2`. -/
def costaTriangle : Set ℂ := {z | 0 < z.im ∧ z.im < z.re ∧ z.re < 1/2}

theorem isOpen_costaTriangle : IsOpen costaTriangle :=
  (isOpen_lt continuous_const continuous_im).inter
    ((isOpen_lt continuous_im continuous_re).inter (isOpen_lt continuous_re continuous_const))

theorem convex_costaTriangle : Convex ℝ costaTriangle := by
  rintro z ⟨h1, h2, h3⟩ w ⟨k1, k2, k3⟩ a b ha hb hab
  have hb' : b = 1 - a := by linarith
  subst hb'
  simp only [costaTriangle, mem_ofPred_eq, add_re, add_im, real_smul, re_ofReal_mul, im_ofReal_mul]
  rcases eq_or_lt_of_le ha with rfl | ha
  · norm_num; exact ⟨k1, k2, by linarith⟩
  · exact ⟨by nlinarith [mul_pos ha h1, mul_nonneg hb k1.le],
      by nlinarith [mul_pos ha (sub_pos.mpr h2), mul_nonneg hb (sub_pos.mpr k2).le],
      by nlinarith [mul_pos ha (sub_pos.mpr h3), mul_nonneg hb (sub_pos.mpr k3).le]⟩

/-- A lattice point has integer real and imaginary parts. -/
theorem squareLattice_int {z : ℂ} (h : z ∈ squareLattice) : ∃ m n : ℤ, z.re = m ∧ z.im = n := by
  obtain ⟨m, n, he⟩ := PeriodPair.mem_lattice.mp h
  refine ⟨m, n, ?_, ?_⟩ <;> rw [← he] <;> simp [squarePeriods]

theorem not_lattice_of_re {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1) : z ∉ squareLattice := by
  intro h
  obtain ⟨m, _, hm, _⟩ := squareLattice_int h
  rw [hm] at h0 h1
  have : (0:ℤ) < m := by exact_mod_cast h0
  have : m < 1 := by exact_mod_cast h1
  omega

theorem costaTriangle_regular {z : ℂ} (h : z ∈ costaTriangle) : z ∉ squareLattice :=
  not_lattice_of_re (h.1.trans h.2.1) (by linarith [h.2.2])

/-- The fibres of `℘`. -/
theorem wp_eq_cases {z w : ℂ} (hz : z ∉ squareLattice) (hw : w ∉ squareLattice)
    (h : wp z = wp w) : w - z ∈ squareLattice ∨ w + z ∈ squareLattice := by
  have h2 : wpPrime z ^ 2 = wpPrime w ^ 2 := by
    rw [wpPrime_sq_article z hz, wpPrime_sq_article w hw, h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h3 | h3
  · exact .inl (weierstrass_initial_data_period squarePeriods hz hw h h3)
  · right
    have hn : -z ∉ squareLattice := fun k => hz (by simpa using squareLattice.neg_mem k)
    have := weierstrass_initial_data_period squarePeriods hn hw
      ((wp_neg z).trans h) ((wpPrime_neg z).trans (by rw [h3, neg_neg]; rfl))
    simpa using this

theorem wp_injOn_costaTriangle : InjOn wp costaTriangle := by
  intro z hz w hw h
  rcases wp_eq_cases (costaTriangle_regular hz) (costaTriangle_regular hw) h with k | k
  · obtain ⟨m, n, hm, hn⟩ := squareLattice_int k
    obtain ⟨z1, z2, z3⟩ := hz
    obtain ⟨w1, w2, w3⟩ := hw
    rw [sub_re] at hm
    rw [sub_im] at hn
    have a1 : (m:ℝ) < 1 := by linarith
    have a2 : (-1:ℝ) < m := by linarith
    have a3 : (n:ℝ) < 1 := by linarith
    have a4 : (-1:ℝ) < n := by linarith
    have b1 : m < 1 := by exact_mod_cast a1
    have b2 : -1 < m := by exact_mod_cast a2
    have b3 : n < 1 := by exact_mod_cast a3
    have b4 : -1 < n := by exact_mod_cast a4
    obtain rfl : m = 0 := by omega
    obtain rfl : n = 0 := by omega
    apply Complex.ext <;> push_cast at hm hn <;> linarith
  · refine absurd k (not_lattice_of_re ?_ ?_) <;> rw [add_re]
    · linarith [hz.1, hz.2.1, hw.1, hw.2.1]
    · linarith [hz.2.2, hw.2.2]

theorem wp_im_ne_zero_costaTriangle {z : ℂ} (hz : z ∈ costaTriangle) : (wp z).im ≠ 0 := by
  intro h
  have hr := costaTriangle_regular hz
  have he : wp z = wp (conj z) := by rw [wp_conj, conj_eq_iff_im.mpr h]
  rcases wp_eq_cases hr (fun k => hr ((conj_mem_squareLattice_iff z).mp k)) he with k | k
  · refine not_mem_squareLattice_of_im_between (z := -(conj z - z)) ?_ ?_
      (squareLattice.neg_mem k) <;> simp <;> linarith [hz.1, hz.2.1, hz.2.2]
  · refine not_lattice_of_re ?_ ?_ k <;> simp <;> linarith [hz.1, hz.2.1, hz.2.2]

theorem wp_re_ne_zero_costaTriangle {z : ℂ} (hz : z ∈ costaTriangle) : (wp z).re ≠ 0 := by
  intro h
  have hr := costaTriangle_regular hz
  have he : wp (I * z) = wp (conj z) := by
    rw [wp_conj, wp_I_mul]
    apply Complex.ext <;> simp [h]
  rcases wp_eq_cases (fun k => hr ((I_mul_mem_squareLattice_iff z).mp k))
    (fun k => hr ((conj_mem_squareLattice_iff z).mp k)) he with k | k
  · refine not_lattice_of_re ?_ ?_ k <;> simp <;> linarith [hz.1, hz.2.1, hz.2.2]
  · refine not_lattice_of_re ?_ ?_ k <;> simp <;> linarith [hz.1, hz.2.1, hz.2.2]

/-- A point of the triangle near zero, where `℘` is close to `1/z²`. -/
theorem exists_wp_quadrant : ∃ z ∈ costaTriangle, 0 < (wp z).re ∧ (wp z).im < 0 := by
  let E : ℂ → ℂ := squarePeriods.weierstrassPExcept 0
  have ha : AnalyticAt ℂ E 0 := squarePeriods.analyticAt_weierstrassPExcept 0
  have hE₀ : E 0 = 0 := squarePeriods.weierstrassPExcept_zero 0
  have hn : ∀ᶠ z in 𝓝 (0 : ℂ), ‖E z‖ < 1 :=
    ha.continuousAt.norm.eventually (gt_mem_nhds (by simp [hE₀]))
  obtain ⟨r, hr, hbound⟩ := eventually_nhds_iff_ball.mp hn
  let t : ℝ := min (r / 4) (1 / 5)
  have ht₀ : 0 < t := lt_min (by linarith) (by norm_num)
  have ht₁ : t ≤ 1 / 5 := min_le_right _ _
  have htr : t ≤ r / 4 := min_le_left _ _
  let z : ℂ := ⟨2*t, t⟩
  have hz : z ∈ costaTriangle := ⟨ht₀, by change t < 2*t; linarith, by change 2*t < 1/2; linarith⟩
  have hEt : ‖E z‖ < 1 := hbound _ (by
    rw [mem_ball_zero_iff]
    refine (norm_le_abs_re_add_abs_im z).trans_lt ?_
    change |2*t| + |t| < r
    rw [abs_of_pos ht₀, abs_of_pos (by linarith)]
    linarith)
  have heq : wp z = E z + 1 / z ^ 2 := by
    have he := squarePeriods.weierstrassPExcept_add ⟨0, squarePeriods.lattice.zero_mem⟩ z
    simpa [wp, E] using he.symm
  have hs : 1 / z ^ 2 = ⟨3 / (25 * t^2), -(4 / (25 * t^2))⟩ := by
    have hz0 : z ≠ 0 := fun h => ht₀.ne' (congrArg im h)
    rw [div_eq_iff (pow_ne_zero 2 hz0)]
    apply Complex.ext <;> simp [z, pow_two] <;> field_simp <;> ring
  have hbig : 1 < 3 / (25 * t^2) := (one_lt_div (by positivity)).mpr (by nlinarith)
  have hbig' : 1 < 4 / (25 * t^2) := (one_lt_div (by positivity)).mpr (by nlinarith)
  have h1 := (abs_le.mp (abs_re_le_norm (E z))).1
  have h2 := (abs_le.mp (abs_im_le_norm (E z))).2
  refine ⟨z, hz, ?_, ?_⟩ <;> rw [heq, hs]
  · change 0 < (E z).re + 3 / (25 * t^2); linarith
  · change (E z).im + -(4 / (25 * t^2)) < 0; linarith

theorem continuousOn_wp_costaTriangle : ContinuousOn wp costaTriangle := fun _ hz =>
  (squarePeriods.analyticOnNhd_weierstrassP _
    (costaTriangle_regular hz)).continuousAt.continuousWithinAt

/-- **`℘` maps the triangle into the open fourth quadrant.** -/
theorem wp_quadrant {z : ℂ} (hz : z ∈ costaTriangle) : 0 < (wp z).re ∧ (wp z).im < 0 := by
  obtain ⟨w, hw, h1, h2⟩ := exists_wp_quadrant
  have hc := convex_costaTriangle.isPreconnected
  constructor
  · by_contra h
    obtain ⟨y, hy, h0⟩ := hc.intermediate_value hz hw
      (continuous_re.comp_continuousOn continuousOn_wp_costaTriangle) ⟨not_lt.mp h, h1.le⟩
    exact wp_re_ne_zero_costaTriangle hy h0
  · by_contra h
    obtain ⟨y, hy, h0⟩ := hc.intermediate_value hw hz
      (continuous_im.comp_continuousOn continuousOn_wp_costaTriangle) ⟨h2.le, not_lt.mp h⟩
    exact wp_im_ne_zero_costaTriangle hy h0

end SteklovLean.Costa
