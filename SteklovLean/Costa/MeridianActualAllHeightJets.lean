module

public import SteklovLean.Costa.MeridianFourthChartCertificate
public import SteklovLean.Costa.MeridianIteratedOriginalProblem

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 50000
set_option maxSynthPendingDepth 8

/-- Every finite jet of the same article height, on a possibly smaller chart.
The principal symbol and source are recomputed from the geometric readings
after each gain. The induction starts at order three. -/
theorem costaActualGTChart_allHeightJets
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (s : ℝ) (hs : 0 < s) (K : CostaGTFlatObliqueControls)
    (u : CostaPhysicalHoleWeightedSource H s hs K.alpha) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly H s hs K.alpha u t₀ K) (Kp : CostaGTFlatObliqueControls) (B : ℝ≥0)
    (hdata : CostaActualFourthChartData H D s hs K.alpha K u t₀ W Kp B)
    (hsmooth : ∀ z ∈ interior costaGTQuarterHalfSquare,
      ContDiffAt ℝ ∞ W.problem.solution (costaGTSpatialDilation (1/4) z))
    (hreg : ∀ z ∈ costaGTOuterHalfSquare,
      costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z ∈ costaRegularParameters ∧
      costaEuclideanCover (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z) ≠ 0)
    (hinv : ∀ z ∈ costaGTOuterHalfSquare, (fderiv ℝ (costaArticleSectionKernel D)
      (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart z,s*W.problem.solution z)).IsInvertible)
    (n : ℕ) :
    let d := costaGTSpatialDilation (1/4)
    ∃ m : ℕ, let f := fun z => W.problem.solution (d^[2*m] (d z))
             ContDiffOn ℝ (↑(n+3 : ℕ)) f costaGTQuarterHalfSquare ∧ ∃ C : ℝ≥0,
               HolderOnWith C K.alpha (iteratedFDerivWithin ℝ (n+3) f costaGTQuarterHalfSquare)
                 costaGTQuarterHalfSquare := by
  intro d
  obtain ⟨P,hαp,hsol,hgrad,hb1,hb2,hc,hctrl,hβ,⟨hf,C,hH⟩,_,hmatrix⟩ := hdata
  have hcompact : IsCompact costaGTQuarterHalfSquare := isCompact_Icc.prod isCompact_Icc
  have hconv : Convex ℝ costaGTQuarterHalfSquare := (convex_Icc _ _).prod (convex_Icc _ _)
  obtain ⟨hf2,C2,hH2⟩ := costaContDiffOn_lowerHolder_of_higher costaGTQuarterHalfSquare
    costaGTQuarter_uniqueDiffOn hcompact hconv 2 1 Kp.alpha C Kp.alpha_lt_one.le _
    (by convert hf using 1; norm_num) (by simpa using hH)
  induction n with
  | zero =>
    refine ⟨0,?_,C,?_⟩
    · simpa [d,hsol] using hf
    · simpa [d,hsol,hαp] using hH
  | succ n ih =>
    obtain ⟨m,hf0,C0,hH0⟩ := ih
    obtain ⟨Kq,Q,hα,r1,r2,r3,rctrl,rβ,ra,rb,rc,rsol,rgrad,rsrc⟩ :=
      costaGT_iteratedOriginalProblem m Kp P hb1 hb2 hc B hctrl hβ C2 hf2 hH2
    rw [hsol] at rsol
    rw [hgrad] at rgrad
    have hαq := hα.trans hαp
    have hQ : ContDiffOn ℝ (↑(n+2 : ℕ)+1) (fun q => Q.solution (d q)) costaGTQuarterHalfSquare := by
      rw [rsol]
      simpa only [Function.comp_def,d,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,add_assoc,
        show (2:WithTop ℕ∞)+1 = 3 by norm_num] using hf0
    have hQH : HolderOnWith C0 Kq.alpha (iteratedFDerivWithin ℝ (n+3)
        (fun q => Q.solution (d q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare := by
      rw [rsol,hαq]
      exact hH0
    have hcoef := costaActualGTChart_rescaledPrincipalSource_CnHolder (2*m) ((1/16:ℝ)^m)
      (by positivity) (n+2) H D ha s hs K.alpha K u t₀ W Kp P Kq Q hαq rsol rgrad C0 hQ hQH
      ra rb rc rsrc hreg (by intro z hz; exact ⟨(hmatrix z hz).1,(hmatrix z hz).2.1,(hmatrix z hz).2.2.1⟩)
      hinv (by intro z hz; exact (hmatrix z hz).2.2.2)
    have hd := costaGTBoundary_smooth_CnHolder (n+2) Kq.alpha Kq.alpha_lt_one.le
      Q.boundaryDerivative (fun x hx => (rβ x hx).2.2)
    have hj : CostaGTTangentialJetData Kq Q B B (n+1) := by
      refine ⟨r1,r2,r3,rctrl,(fun x hx => ⟨(rβ x hx).1,(rβ x hx).2.1⟩),⟨?_,C0,hQH⟩,?_,?_,?_⟩
      · convert hQ using 1 <;> push_cast <;> norm_num [add_assoc,add_comm,add_left_comm]
      · convert hcoef.1 using 1 <;> push_cast <;> norm_num [add_assoc]
      · convert hcoef.2 using 1 <;> push_cast <;> norm_num [add_assoc]
      · convert hd using 1 <;> push_cast <;> norm_num [add_assoc]
    have hi : MapsTo d (interior costaGTQuarterHalfSquare) (interior costaGTQuarterHalfSquare) := by
      have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare :=
        costaGTQuarterHalfSquare_subset_inner.trans
          (fun q hq => (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hq).1)
      exact fun _ hx => costaGTQuarterDilation_outerInterior_to_quarterInterior (interior_mono hsub hx)
    have hsm : ∀ z ∈ interior costaGTQuarterHalfSquare, ContDiffAt ℝ ∞ Q.solution (d z) := by
      intro z hz
      rw [rsol]
      have hh := hsmooth _ (hi.iterate (2*m) hz)
      have he : d^[2*m] (d z) = d (d^[2*m] z) :=
        (Function.iterate_succ_apply d (2*m) z).symm.trans (Function.iterate_succ_apply' d (2*m) z)
      apply ContDiffAt.comp
      · rw [he]
        exact hh
      · rw [show d^[2*m] = fun z => ((1/4:ℝ)^(2*m)) • z from funext (costaGTQuarter_iterate_apply _)]
        exact (contDiff_id.const_smul _).contDiffAt
    have hg := costaGTQuarter_finiteOrderSchauder n O Kq Q B B hj hsm
    rw [rsol,hαq] at hg
    refine ⟨m+n+1,?_⟩
    have he : (fun z => W.problem.solution (d^[2*(m+n+1)] (d z))) =
        (W.problem.solution ∘ d^[2*m]) ∘ d^[2*n+3] := by
      funext z
      rw [show 2*(m+n+1) = 2*m+(2*n+2) by omega,Function.iterate_add_apply]
      rfl
    rw [he,show n.succ+3 = n+4 by omega]
    exact hg

end SteklovLean.Costa
