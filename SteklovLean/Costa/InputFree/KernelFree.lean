module

public import SteklovLean.Costa.BoundedJacobiKernelExtension
public import SteklovLean.Costa.InputFree.SpherePotential
public import SteklovLean.Costa.InputFree.TriangleContinuation
public import SteklovLean.Costa.IntrinsicPlanarFourier
public import SteklovLean.Costa.TranslationJacobi

@[expose] public section

/-!
# No equivariant bounded Jacobi field, without the nullity

`costa_equivariant_kernel_zero` has the conclusion of `costaBoundedJacobiFields_equivariant_zero`
and does not use the value of the nullity.
-/

noncomputable section
namespace SteklovLean.Costa
open Complex Set Metric Filter Topology InnerProductSpace Laplacian Manifold
open scoped ComplexConjugate

theorem regular_of_re {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1/2) : z ∈ costaRegularParameters := by
  refine ⟨not_lattice_of_re h0 (by linarith), fun h => ?_, not_lattice_of_re (by simpa using h0)
    (by simp; linarith)⟩
  have h2 : (1/2 - z) ∉ squareLattice := not_lattice_of_re (by simp; linarith) (by simp; linarith)
  exact h2 (by simpa using squareLattice.neg_mem h)

/-- The C² extension of a bounded Jacobi field, on the plane. -/
theorem exists_plane_extension {u : costaRegularTorusOpen → ℝ} (hu : u ∈ costaBoundedJacobiFields) :
    ∃ E : ℂ → ℝ, ContDiff ℝ 2 E ∧ (∀ z ∈ costaRegularParameters, E z = costaScalarCoverReadout u z) ∧
      (∀ (l : squareLattice) z, E (z + l) = E z) ∧
      ∀ z ∈ costaRegularParameters, Δ E z + costaCompactifiedPotentialCover z * E z = 0 := by
  obtain ⟨f, hf⟩ := exists_costaBoundedJacobiField_compact_extension hu
  have hE : ∀ z ∈ costaRegularParameters, f.val (costaTorusProjection z) = costaScalarCoverReadout u z :=
    fun z hz => by
      rw [costaScalarCoverReadout_regular u ⟨z, hz⟩]
      exact hf ⟨costaTorusProjection z, (mem_costaRegularTorusDomain z).mpr hz⟩
  refine ⟨fun z => f.val (costaTorusProjection z), contDiff_iff_contDiffAt.mpr fun z =>
    contDiffAt_costaCompactScalarCover f.val z (f.property _), hE, fun l z => ?_, fun z hz => ?_⟩
  · simp only [costaTorusProjection_add_period]
  · have h : (fun z => f.val (costaTorusProjection z)) =ᶠ[𝓝 z] costaScalarCoverReadout u := by
      filter_upwards [isOpen_costaRegularParameters.mem_nhds hz] with w hw using hE w hw
    rw [(laplacian_congr_nhds h).eq_of_nhds]
    change _ + _ * f.val (costaTorusProjection z) = 0
    rw [hE z hz]
    exact (costaBoundedJacobiField_cover_equation hu hz).2

theorem fderiv_zero_of_even {E : ℂ → ℝ} (hE : Differentiable ℝ E) {z v : ℂ}
    (h : ∀ t : ℝ, E (z + t * v) = E (z - t * v)) : fderiv ℝ E z v = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => z + t * v) v 0 := by
    have := ((hasDerivAt_id (0:ℝ)).ofReal_comp.mul_const v).const_add z
    simpa using this
  have h2 : HasDerivAt (fun t : ℝ => z - t * v) (-v) 0 := by
    have := ((hasDerivAt_id (0:ℝ)).ofReal_comp.mul_const v).const_sub z
    simpa using this
  have hz1 : z + ((0:ℝ) : ℂ) * v = z := by simp
  have hz2 : z - ((0:ℝ) : ℂ) * v = z := by simp
  have k1 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => z + t * v) 0 (hE _).hasFDerivAt h1
  have k2 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => z - t * v) 0 (hE _).hasFDerivAt h2
  simp only [hz1] at k1
  simp only [hz2] at k2
  have k3 : (E ∘ fun t : ℝ => z + t * v) = E ∘ fun t : ℝ => z - t * v := funext h
  rw [k3] at k1
  have := k1.unique k2
  rw [map_neg] at this
  linarith

/-- The direction of the translation used as the test function. -/
def costaTestDirection : CostaAmbient := WithLp.toLp 2 ![1/√2, 1/√2, 0]

theorem test_readout {z : ℂ} (hz : z ∈ costaRegularParameters) :
    costaScalarCoverReadout (costaTranslationNormalComponent costaTestDirection) z =
      √2 * costaA.re * ((wpPrime z).re - (wpPrime z).im) / (costaA.re^2 + ‖costaSquare z‖) := by
  rw [costaTranslationNormalComponent_cover _ hz, costaGaussNormal, stereographicNormal,
    costaTestDirection, EuclideanSpace.inner_eq_star_dotProduct]
  have hn : ‖costaSquare z‖ = (wpPrime z).normSq := by
    rw [costaSquare, norm_pow, normSq_eq_norm_sq]
  have hd := (stereographicNormal_den_pos costaA_re_pos (wpPrime z)).ne'
  have h2 : √2 * √2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)
  have h3 : √2 ≠ (0:ℝ) := by positivity
  rw [hn]
  simp [dotProduct, Fin.sum_univ_three]
  field_simp
  linear_combination (-(costaA.re * ((wpPrime z).re - (wpPrime z).im))) * h2

theorem test_readout_sq {z : ℂ} (hz : z ∈ costaRegularParameters) :
    costaScalarCoverReadout (costaTranslationNormalComponent costaTestDirection) z ^ 2 =
      2 * costaA.re^2 * (‖costaSquare z‖ - (costaSquare z).im) / (costaA.re^2 + ‖costaSquare z‖)^2 := by
  have hn : ‖costaSquare z‖ = (wpPrime z).re^2 + (wpPrime z).im^2 := by
    rw [costaSquare, norm_pow, ← normSq_eq_norm_sq, normSq_apply]; ring
  have hi : (costaSquare z).im = 2 * (wpPrime z).re * (wpPrime z).im := by
    rw [costaSquare, sq, mul_im]; ring
  rw [test_readout hz, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), hi, hn]
  ring

/-- **A bounded equivariant Jacobi field is zero.** No information on the nullity is used. -/
theorem costa_equivariant_kernel_zero (u : costaRegularTorusOpen → ℝ)
    (hu : u ∈ costaBoundedJacobiFields)
    (he : ∀ e : costaArticleSymmetryGroup, ∀ q,
      u (costaArticleSourceAction e q) = costaArticleCharacter e * u q) : u = 0 := by
  have he : IsCostaArticleEquivariantScalar u := he
  obtain ⟨E, hE, hEr, hEp, hEJ⟩ := exists_plane_extension hu
  obtain ⟨T, hT, hTr, -, -⟩ := exists_plane_extension
    (costaTranslationNormalComponent_mem_boundedJacobi costaTestDirection)
  -- symmetries on the whole plane
  have sconj : ∀ z, E (conj z) = E z := fun z => congrFun (Continuous.ext_on
    dense_costaRegularParameters (hE.continuous.comp continuous_conj) hE.continuous fun w hw => by
      change E (conj w) = E w
      rw [hEr _ ((costaRegularParameters_conj w).mpr hw), hEr _ hw,
        costaScalarCoverReadout_conj u he.conj hw]) z
  have siota : ∀ z, E (I * conj z) = -E z := fun z => congrFun (Continuous.ext_on
    dense_costaRegularParameters (hE.continuous.comp (continuous_const.mul continuous_conj))
      hE.continuous.neg fun w hw => by
      change E (I * conj w) = -E w
      rw [hEr _ ((costaRegularParameters_I_mul _).mpr ((costaRegularParameters_conj w).mpr hw)),
        hEr _ hw, costaScalarCoverReadout_iota u he.iota hw]) z
  have squarter : ∀ z, E (I * z) = -E z := fun z => by
    have := siota (conj z)
    rwa [conj_conj, sconj] at this
  have sneg : ∀ z, E (-z) = E z := fun z => by
    have := squarter (I * z)
    rwa [← mul_assoc, I_mul_I, neg_one_mul, squarter, neg_neg] at this
  have sint : ∀ (m n : ℤ) z, E (z + (m + n * I)) = E z := fun m n z => by
    have hm : (m + n * I : ℂ) ∈ squareLattice :=
      PeriodPair.mem_lattice.mpr ⟨m, n, by simp [squarePeriods]⟩
    exact hEp ⟨_, hm⟩ z
  -- boundary conditions
  have hEd := hE.differentiable two_ne_zero
  have hdiag : ∀ x ∈ Ioo (0:ℝ) (1/2), E ⟨x, x⟩ = 0 := fun x _ => by
    have h := siota ⟨x, x⟩
    rw [show I * conj (⟨x, x⟩ : ℂ) = ⟨x, x⟩ by apply Complex.ext <;> simp] at h
    linarith
  have hbot : ∀ x ∈ Ioo (0:ℝ) (1/2), fderiv ℝ E ⟨x, 0⟩ I = 0 := fun x _ =>
    fderiv_zero_of_even hEd fun t => by
      rw [← sconj]; congr 1; apply Complex.ext <;> simp
  have hright : ∀ y ∈ Ioo (0:ℝ) (1/2), fderiv ℝ E ⟨1/2, y⟩ 1 = 0 := fun y _ =>
    fderiv_zero_of_even hEd fun t => by
      rw [← sconj, ← sneg, ← sint 1 0]; congr 1
      apply Complex.ext
      · simp; ring
      · simp
  have hreg : ∀ z ∈ costaTriangle, z ∈ costaRegularParameters := fun z hz =>
    regular_of_re (hz.1.trans hz.2.1) hz.2.2
  -- the test function
  have hT2 : ∀ z ∈ costaTriangle, T z^2 =
      2 * costaA.re^2 * (‖costaSquare z‖ - (costaSquare z).im) / (costaA.re^2 + ‖costaSquare z‖)^2 :=
    fun z hz => by rw [hTr z (hreg z hz), test_readout_sq (hreg z hz)]
  have hTd : ∀ x ∈ Ioo (0:ℝ) (1/2), T ⟨x, x⟩ = 0 := fun x hx => by
    have hr : (⟨x, x⟩ : ℂ) ∈ costaRegularParameters := regular_of_re hx.1 hx.2
    have hS : (costaSquare ⟨x, x⟩).re = 0 ∧ 0 ≤ (costaSquare ⟨x, x⟩).im := by
      have h1 : (costaSquare ⟨x, x⟩).re = 0 := by
        rw [costaSquare_re hr.1, wp_re_diagonal rfl]; ring
      rcases costaSquare_boundary (z := ⟨x, x⟩) ⟨hx.1.le, le_rfl, hx.2.le⟩
        (fun h => hx.1.ne' (congrArg re h)) (fun h => lt_irrefl _ h.2.1) with h | h
      · exact ⟨h1, h.ge⟩
      · exact h
    have hn : ‖costaSquare ⟨x, x⟩‖ = (costaSquare ⟨x, x⟩).im := by
      have h2 : costaSquare ⟨x, x⟩ = ((costaSquare ⟨x, x⟩).im : ℂ) * I := by
        apply Complex.ext <;> simp [hS.1]
      conv_lhs => rw [h2]
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hS.2]
    refine pow_eq_zero_iff two_ne_zero |>.mp ?_
    rw [hTr _ hr, test_readout_sq hr, hn, sub_self]; simp
  have hTne : ∀ z ∈ costaTriangle, T z ≠ 0 := fun z hz h => by
    have h1 := hT2 z hz
    rw [h] at h1
    have h2 : (costaSquare z).im < ‖costaSquare z‖ := by
      rcases lt_or_ge (costaSquare z).im 0 with h3 | h3
      · exact h3.trans_le (norm_nonneg _)
      · have h4 := costaSquare_re_neg hz h3
        refine lt_of_le_of_ne ((le_abs_self _).trans (abs_im_le_norm _)) fun h5 => ?_
        have h6 := (normSq_eq_norm_sq (costaSquare z)).symm
        rw [← h5, normSq_apply] at h6
        nlinarith [mul_pos_of_neg_of_neg h4 h4]
    have h7 : 0 < 2 * costaA.re^2 * (‖costaSquare z‖ - (costaSquare z).im) /
        (costaA.re^2 + ‖costaSquare z‖)^2 := by
      have := costaA_re_pos
      have := sub_pos.mpr h2
      positivity
    rw [← h1] at h7
    norm_num at h7
  have hV : Continuous costaCompactifiedPotentialCover := contDiff_costaCompactifiedPotentialCover.continuous
  have hJ : ∀ z ∈ costaTriangle, Δ E z + costaCompactifiedPotentialCover z * E z = 0 :=
    fun z hz => hEJ z (hreg z hz)
  have key : (∀ p ∈ costaRectangleA, spherePullA E p = 0) ∧
      ∀ p ∈ costaRectangleB, E (costaSphereInv p) = 0 := by
    have hpre := convex_costaTriangle.isPreconnected
    by_cases hp : ∀ z ∈ costaTriangle, 0 < T z
    · exact kernel_angle hV (fun p hp => costaPotential_mul_jac hp) hE hT hJ hdiag hTd hbot hright hT2 hp
    · push Not at hp
      obtain ⟨z₁, hz₁, h1⟩ := hp
      have hneg : ∀ z ∈ costaTriangle, 0 < -T z := fun z hz => by
        by_contra h
        obtain ⟨w, hw, h0⟩ := hpre.intermediate_value hz₁ hz hT.continuous.continuousOn
          ⟨h1, by linarith⟩
        exact hTne w hw h0
      exact kernel_angle (ψ := fun z => -T z) hV (fun p hp => costaPotential_mul_jac hp) hE hT.neg hJ hdiag
        (fun x hx => by simp only [hTd x hx, neg_zero]) hbot hright
        (fun z hz => by simp only [neg_sq]; exact hT2 z hz) hneg
  have hzero := kernel_continuation (fun p hp => costaPotential_mul_jac hp) hE hJ key.1 key.2
  -- the closed triangle
  have hclosed : ∀ z ∈ costaTriangleClosed, E z = 0 := fun z hz => by
    have hl : Tendsto (fun ε : ℝ => E (((1 - ε : ℝ) : ℂ) * z + (ε : ℂ) * ⟨1/4, 1/8⟩)) (𝓝[>] 0) (𝓝 (E z)) := by
      have hc : Continuous (fun ε : ℝ => E (((1 - ε : ℝ) : ℂ) * z + (ε : ℂ) * ⟨1/4, 1/8⟩)) :=
        hE.continuous.comp (by fun_prop)
      have := hc.tendsto 0
      simp only [sub_zero, ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique hl (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with ε hε
    refine (hzero _ ?_).symm
    obtain ⟨h1, h2, h3⟩ := hz
    have a1 := mul_nonneg (sub_pos.mpr hε.2).le h1
    have a2 := mul_nonneg (sub_pos.mpr hε.2).le (sub_nonneg.mpr h2)
    have a3 := mul_nonneg (sub_pos.mpr hε.2).le (sub_nonneg.mpr h3)
    have b1 : (((1 - ε : ℝ) : ℂ) * z + (ε : ℂ) * ⟨1/4, 1/8⟩).re = (1 - ε) * z.re + ε * (1/4) := by
      rw [add_re, re_ofReal_mul, re_ofReal_mul]
    have b2 : (((1 - ε : ℝ) : ℂ) * z + (ε : ℂ) * ⟨1/4, 1/8⟩).im = (1 - ε) * z.im + ε * (1/8) := by
      rw [add_im, im_ofReal_mul, im_ofReal_mul]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [b1, b2] <;> linarith [hε.1]
  -- the closed quarter, the square and the plane
  have hquarter : ∀ z : ℂ, 0 ≤ z.re → 0 ≤ z.im → z.re ≤ 1/2 → z.im ≤ 1/2 → E z = 0 := fun z h1 h2 h3 h4 => by
    rcases le_total z.im z.re with h | h
    · exact hclosed z ⟨h2, h, h3⟩
    · have h5 := hclosed (I * conj z) (by refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith)
      rw [siota] at h5; linarith
  have habs : ∀ z : ℂ, |z.re| ≤ 1/2 → |z.im| ≤ 1/2 → E z = 0 := fun z h1 h2 => by
    have hx : ∀ w : ℂ, 0 ≤ w.re → |w.re| ≤ 1/2 → |w.im| ≤ 1/2 → E w = 0 := fun w h3 h4 h5 => by
      rcases le_total 0 w.im with h | h
      · exact hquarter w h3 h ((le_abs_self _).trans h4) ((le_abs_self _).trans h5)
      · rw [← sconj]
        exact hquarter _ (by simpa) (by simpa) (by simpa using (le_abs_self _).trans h4)
          (by simpa using (neg_le_abs _).trans h5)
    rcases le_total 0 z.re with h | h
    · exact hx z h h1 h2
    · rw [← sneg]; exact hx _ (by simpa) (by rwa [neg_re, abs_neg]) (by rwa [neg_im, abs_neg])
  have hall : ∀ z, E z = 0 := fun z => by
    have h := sint (-round z.re) (-round z.im) z
    rw [← h]
    refine habs _ ?_ ?_
    · have := abs_sub_round z.re
      simpa [sub_eq_add_neg] using this
    · have := abs_sub_round z.im
      simpa [sub_eq_add_neg] using this
  funext q
  have hq : costaTorusProjection (Quotient.out q.val) = q.val := Quotient.out_eq q.val
  have hz : Quotient.out q.val ∈ costaRegularParameters :=
    (mem_costaRegularTorusDomain _).mp (by
      change costaTorusProjection _ ∈ _
      rw [hq]; exact q.property)
  have h := hall (Quotient.out q.val)
  rw [hEr _ hz, costaScalarCoverReadout_regular u ⟨_, hz⟩] at h
  rw [← show (⟨costaTorusProjection (Quotient.out q.val), (mem_costaRegularTorusDomain _).mpr hz⟩ :
    costaRegularTorusOpen) = q from Subtype.ext hq]
  exact h

/-- `lem:no_kernel`, in the form used by the construction. -/
theorem costaNoEquivariantKernel : CostaNoEquivariantKernel := costa_equivariant_kernel_zero

end SteklovLean.Costa
