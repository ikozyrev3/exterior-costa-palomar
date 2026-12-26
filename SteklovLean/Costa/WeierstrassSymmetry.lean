module

public import SteklovLean.Costa.WeierstrassData

@[expose] public section

/-!
# Square-lattice transformations of the actual Weierstrass series

Source: proof of lem:symmetry. These identities concern the
covering-plane meromorphic functions. The integrated statements on the punctured torus are in other files.
-/
noncomputable section
namespace SteklovLean.Costa
open Complex ComplexConjugate

lemma conj_mem_squareLattice {z : ℂ} (hz : z ∈ squareLattice) :
    conj z ∈ squareLattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
  apply PeriodPair.mem_lattice.mpr
  refine ⟨m, -n, ?_⟩
  simp [squarePeriods]

lemma I_mul_mem_squareLattice {z : ℂ} (hz : z ∈ squareLattice) :
    I * z ∈ squareLattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
  apply PeriodPair.mem_lattice.mpr
  refine ⟨-n, m, ?_⟩
  simp only [squarePeriods, Int.cast_neg, mul_one]
  ring_nf
  simp [I_sq]

/-- Conjugation permutes the actual period lattice. -/
def latticeConj : squareLattice ≃ squareLattice where
  toFun z := ⟨conj z, conj_mem_squareLattice z.property⟩
  invFun z := ⟨conj z, conj_mem_squareLattice z.property⟩
  left_inv z := by apply Subtype.ext; simp
  right_inv z := by apply Subtype.ext; simp

/-- Quarter-turn reindexing of the actual period lattice. -/
def latticeQuarterTurn : squareLattice ≃ squareLattice where
  toFun z := ⟨I * z, I_mul_mem_squareLattice z.property⟩
  invFun z := ⟨-(I * z), squarePeriods.lattice.neg_mem
    (I_mul_mem_squareLattice z.property)⟩
  left_inv z := by apply Subtype.ext; simp [← mul_assoc]
  right_inv z := by apply Subtype.ext; simp [← mul_assoc]

lemma wp_conj (z : ℂ) : wp (conj z) = conj (wp z) := by
  unfold wp PeriodPair.weierstrassP
  rw [Complex.conj_tsum, ← latticeConj.tsum_eq]
  congr 1
  ext l
  simp [latticeConj, map_sub, map_pow]

lemma wpPrime_conj (z : ℂ) : wpPrime (conj z) = conj (wpPrime z) := by
  unfold wpPrime PeriodPair.derivWeierstrassP
  rw [map_neg, Complex.conj_tsum, ← latticeConj.tsum_eq]
  congr 2
  ext l
  simp [latticeConj, map_sub, map_pow, map_ofNat]

lemma wp_I_mul (z : ℂ) : wp (I * z) = -wp z := by
  unfold wp PeriodPair.weierstrassP
  rw [← latticeQuarterTurn.tsum_eq, ← tsum_neg]
  congr 1
  ext l
  change 1 / (I * z - I * (l : ℂ)) ^ 2 - 1 / (I * (l : ℂ)) ^ 2 =
    -(1 / (z - (l : ℂ)) ^ 2 - 1 / (l : ℂ) ^ 2)
  rw [← mul_sub, mul_pow, mul_pow]
  simp only [I_sq, neg_mul, one_mul, div_neg]
  ring

lemma wpPrime_I_mul (z : ℂ) : wpPrime (I * z) = I * wpPrime z := by
  unfold wpPrime PeriodPair.derivWeierstrassP
  rw [← latticeQuarterTurn.tsum_eq]
  have hf (l : squareLattice) :
      2 / (I * z - I * (l : ℂ)) ^ 3 = I * (2 / (z - (l : ℂ)) ^ 3) := by
    rw [← mul_sub, mul_pow]
    have hI : I ^ 3 = -I := by norm_num [pow_succ, I_sq]
    rw [hI, div_mul_eq_div_div]
    simp [div_eq_mul_inv, Complex.inv_I]
    ring
  change -(∑' l : squareLattice, 2 / (I * z - I * (l : ℂ)) ^ 3) = _
  simp_rw [hf]
  rw [tsum_mul_left, mul_neg]

lemma e₁_conj : conj e₁ = e₁ := by
  unfold e₁
  rw [← wp_conj]
  norm_num [map_ofNat]

lemma e₁_im : e₁.im = 0 := by
  have h := congrArg Complex.im e₁_conj
  simp at h
  linarith

lemma wp_I_half : wp (I / 2) = -e₁ := by
  simpa [e₁, div_eq_mul_inv] using wp_I_mul (1 / 2)

lemma costaA_conj : conj costaA = costaA := by
  simp [costaA, map_mul, e₁_conj, map_ofNat]

/-- The saddle half-period is a zero of the actual square-lattice ℘. -/
lemma wp_omega : wp omega = 0 := by
  have h := wp_periodic
    ⟨-1, squarePeriods.lattice.neg_mem squarePeriods.ω₁_mem_lattice⟩ omega
  have heq : I * omega = omega + (-1 : ℂ) := by
    unfold omega
    calc
      I * ((1 + I) / 2) = (I + I ^ 2) / 2 := by ring
      _ = (1 + I) / 2 + -1 := by rw [I_sq]; ring
  change wp (omega + (-1 : ℂ)) = wp omega at h
  rw [← heq, wp_I_mul] at h
  have hz : 2 * wp omega = 0 := by linear_combination -h
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)


end SteklovLean.Costa
