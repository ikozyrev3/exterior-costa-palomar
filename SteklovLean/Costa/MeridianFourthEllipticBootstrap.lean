module

public import Mathlib.Analysis.InnerProductSpace.NormPow
public import SteklovLean.Costa.BoundaryChartContDiffThree

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 30000
set_option maxSynthPendingDepth 8

/-- For a scalar C³ function on the closed quarter chart, a C³ tangential
within-derivative and a C² non-degenerate elliptic equation force C⁴.
The equation is expressed in the exact within-derivatives, so the result
includes the boundary without assuming an extension across it. -/
theorem costaGTQuarter_C4_of_tangential_C3_and_elliptic
    (f a b c s : CostaGTPlane → ℝ)
    (hf : ContDiffOn ℝ 3 f costaGTQuarterHalfSquare)
    (hg : ContDiffOn ℝ 3 (fun z => fderivWithin ℝ f costaGTQuarterHalfSquare z (1,0)) costaGTQuarterHalfSquare)
    (ha : ContDiffOn ℝ 2 a costaGTQuarterHalfSquare)
    (hb : ContDiffOn ℝ 2 b costaGTQuarterHalfSquare)
    (hc : ContDiffOn ℝ 2 c costaGTQuarterHalfSquare)
    (hs : ContDiffOn ℝ 2 s costaGTQuarterHalfSquare)
    (hnz : ∀ z ∈ costaGTQuarterHalfSquare, c z ≠ 0)
    (heq : ∀ z ∈ costaGTQuarterHalfSquare,
      let D := fderivWithin ℝ (fderivWithin ℝ f costaGTQuarterHalfSquare) costaGTQuarterHalfSquare z
      a z * D (1,0) (1,0) + b z * (D (1,0) (0,1) + D (0,1) (1,0)) +
        c z * D (0,1) (0,1) = s z) :
    ContDiffOn ℝ 4 f costaGTQuarterHalfSquare := by
  let S := costaGTQuarterHalfSquare
  let D := fderivWithin ℝ f S
  let g := fun z => D z (1,0)
  let n := fun z => D z (0,1)
  let E1 : (CostaGTPlane →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1,0)
  let E2 : (CostaGTPlane →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0,1)
  have hu := costaGTQuarter_uniqueDiffOn
  have hD : ContDiffOn ℝ 2 D S := by
    intro z hz
    exact (hf z hz).fderivWithin_right hu (by norm_num) hz
  have hG : ContDiffOn ℝ 2 (fderivWithin ℝ g S) S := by
    intro z hz
    exact (hg z hz).fderivWithin_right hu (by norm_num) hz
  have hclosure : closure (interior S) = S := by
    dsimp [S]
    unfold costaGTQuarterHalfSquare
    rw [interior_prod_eq,closure_prod_eq,
      closure_interior_Icc (by norm_num : (-(1/128:ℝ)) ≠ (1/128:ℝ)),
      closure_interior_Icc (by norm_num : (-(1/128:ℝ)) ≠ (0:ℝ))]
  have hgder (z : CostaGTPlane) (hz : z ∈ S) :
      fderivWithin ℝ g S z = E1.comp (fderivWithin ℝ D S z) := by
    have hh := ((hD z hz).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
    exact (E1.hasFDerivAt.comp_hasFDerivWithinAt z hh).fderivWithin (hu z hz)
  have hnder (z : CostaGTPlane) (hz : z ∈ S) :
      fderivWithin ℝ n S z = E2.comp (fderivWithin ℝ D S z) := by
    have hh := ((hD z hz).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
    exact (E2.hasFDerivAt.comp_hasFDerivWithinAt z hh).fderivWithin (hu z hz)
  have hsym (z : CostaGTPlane) (hz : z ∈ S) :
      fderivWithin ℝ D S z (1,0) (0,1) = fderivWithin ℝ D S z (0,1) (1,0) := by
    have hh := (hf z hz).isSymmSndFDerivWithinAt (by norm_num) hu (by rw [hclosure]; exact hz) hz
    exact hh.eq (1,0) (0,1)
  let gy := fun z => fderivWithin ℝ g S z (0,1)
  let gx := fun z => fderivWithin ℝ g S z (1,0)
  let nY := fun z => (s z - a z * gx z - (2:ℝ)*b z * gy z) / c z
  have hgx : ContDiffOn ℝ 2 gx S := hG.clm_apply contDiffOn_const
  have hgy : ContDiffOn ℝ 2 gy S := hG.clm_apply contDiffOn_const
  have hnY : ContDiffOn ℝ 2 nY S :=
    ((hs.sub (ha.mul hgx)).sub ((contDiffOn_const.mul hb).mul hgy)).div hc hnz
  let X : CostaGTPlane →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y : CostaGTPlane →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let Dn := fun z => gy z • X + nY z • Y
  have hDn : ContDiffOn ℝ 2 Dn S := (hgy.smul contDiffOn_const).add (hnY.smul contDiffOn_const)
  have hDnEq (z : CostaGTPlane) (hz : z ∈ S) : fderivWithin ℝ n S z = Dn z := by
    have hnd := hnder z hz
    have hgd := hgder z hz
    have hsym' := hsym z hz
    have he := heq z hz
    have hc0 := hnz z hz
    apply ContinuousLinearMap.ext
    intro v
    have hv : v = v.1 • ((1,0):CostaGTPlane) + v.2 • ((0,1):CostaGTPlane) := by ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add,map_smul,map_smul]
    have hnx : fderivWithin ℝ n S z (1,0) = gy z := by
      dsimp [gy]
      rw [hnd,hgd]
      simpa [E1,E2] using hsym'
    have hny : fderivWithin ℝ n S z (0,1) = nY z := by
      rw [hnd]
      dsimp [nY,gx,gy]
      rw [hgd]
      simp only [ContinuousLinearMap.comp_apply, E1, E2, ContinuousLinearMap.apply_apply]
      change a z * fderivWithin ℝ D S z (1,0) (1,0) +
        b z * (fderivWithin ℝ D S z (1,0) (0,1) + fderivWithin ℝ D S z (0,1) (1,0)) +
        c z * fderivWithin ℝ D S z (0,1) (0,1) = s z at he
      rw [hsym'] at he
      apply (eq_div_iff hc0).2
      nlinarith [he]
    rw [hnx,hny]
    simp [Dn,X,Y,smul_eq_mul]
    ring
  have hn3 : ContDiffOn ℝ 3 n S := by
    have hh : ContDiffOn ℝ (2+1) n S :=
      (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 2) hu).2
        ⟨by simp,Dn,hDn,by
          intro z hz
          rw [← hDnEq z hz]
          exact ((E2.contDiff.comp_contDiffOn hD z hz).differentiableWithinAt (by norm_num)).hasFDerivWithinAt⟩
    have he : (2 : ℕ∞ω) + 1 = 3 := by norm_num
    rwa [he] at hh
  have hD3 : ContDiffOn ℝ 3 D S := by
    have hh : ContDiffOn ℝ 3 (fun z => g z • X + n z • Y) S :=
      (hg.smul contDiffOn_const).add (hn3.smul contDiffOn_const)
    apply hh.congr
    intro z hz
    apply ContinuousLinearMap.ext
    intro v
    change D z v = (g z • X + n z • Y) v
    have hv : v = v.1 • ((1,0):CostaGTPlane) + v.2 • ((0,1):CostaGTPlane) := by ext <;> simp
    have hdv : D z v = v.1 * D z (1,0) + v.2 * D z (0,1) := by
      calc
        D z v = D z (v.1 • ((1,0):CostaGTPlane) + v.2 • ((0,1):CostaGTPlane)) := congrArg (D z) hv
        _ = v.1 * D z (1,0) + v.2 * D z (0,1) := by rw [map_add,map_smul,map_smul]; rfl
    simpa [g,n,X,Y,smul_eq_mul,mul_comm] using hdv
  have hF4 : ContDiffOn ℝ (3+1) f S :=
    (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 3) hu).2
      ⟨by simp,D,hD3,by
        intro z hz
        exact ((hf z hz).differentiableWithinAt (by norm_num)).hasFDerivWithinAt⟩
  have he : (3 : ℕ∞ω) + 1 = 4 := by norm_num
  rwa [he] at hF4

end SteklovLean.Costa
