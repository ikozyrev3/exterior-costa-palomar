module

public import SteklovLean.Costa.MeridianQuarterFromOuterHolder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 50000
set_option maxSynthPendingDepth 8

/-- Finite input jets for a flat problem on its actual next quarter chart. -/
def CostaGTTangentialJetData (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (B H : ℝ≥0) (n : ℕ) : Prop :=
  P.b1 = 0 ∧ P.b2 = 0 ∧ P.c = 0 ∧
  CostaGTBoundaryVectorFirstOrderControls K P B H ∧
  (∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ P.beta1 x ∧ ContDiffAt ℝ ∞ P.beta2 x) ∧
  (let g := fun q => P.solution (costaGTSpatialDilation (1/4) q);
    ContDiffOn ℝ (n+2) g costaGTQuarterHalfSquare ∧ ∃ C : ℝ≥0,
      HolderOnWith C K.alpha (iteratedFDerivWithin ℝ (n+2) g costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) ∧
  (let A := fun q => (P.a11 (costaGTSpatialDilation (1/4) q), P.a12 (costaGTSpatialDilation (1/4) q),
    P.a22 (costaGTSpatialDilation (1/4) q));
    ContDiffOn ℝ (n+1) A costaGTQuarterHalfSquare ∧ ∃ C : ℝ≥0,
      HolderOnWith C K.alpha (iteratedFDerivWithin ℝ (n+1) A costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) ∧
  (let g := fun q => P.source (costaGTSpatialDilation (1/4) q);
    ContDiffOn ℝ (n+1) g costaGTQuarterHalfSquare ∧ ∃ C : ℝ≥0,
      HolderOnWith C K.alpha (iteratedFDerivWithin ℝ (n+1) g costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) ∧
  (ContDiffOn ℝ (n+1) P.boundaryDerivative costaGTBoundaryInterval ∧ ∃ C : ℝ≥0,
    HolderOnWith C K.alpha (iteratedFDerivWithin ℝ (n+1) P.boundaryDerivative costaGTBoundaryInterval)
      costaGTBoundaryInterval)

/-- Exact data of one constructed tangential problem, including its canonical bulk and Robin sources. -/
def CostaGTTangentialStep (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (Q : CostaGTFlatObliqueProblem (costaGTQuarterControls (costaGTQuarterControls K))) : Prop :=
  let d := costaGTSpatialDilation (1/4)
  let v := fun z => fderivWithin ℝ (fun q => P.solution (d q)) costaGTQuarterHalfSquare z (1,0)
  let f := fun q => (P.source (d q),P.a11 (d q),P.a12 (d q),P.a22 (d q))
  let F := fun z => costaGTTangentialBulkFromJets
    ((4:ℝ) • (fderivWithin ℝ f costaGTQuarterHalfSquare z) (1,0),P.solutionHessian (d z))
  Q.a11 = costaGTScaledA11 (1/4) (costaGTScaledA11 (1/4) P.a11) ∧
  Q.a12 = costaGTScaledA12 (1/4) (costaGTScaledA12 (1/4) P.a12) ∧
  Q.a22 = costaGTScaledA22 (1/4) (costaGTScaledA22 (1/4) P.a22) ∧
  Q.beta1 = costaGTScaledBeta1 (1/4) (costaGTScaledBeta1 (1/4) P.beta1) ∧
  Q.beta2 = costaGTScaledBeta2 (1/4) (costaGTScaledBeta2 (1/4) P.beta2) ∧
  Q.solution = (fun z => v (d z)) ∧
  Q.source = (fun z => (1/1024:ℝ) * F (d z)) ∧
  Q.boundaryData = (fun x => (1/4:ℝ) * costaGTTangentialRobinData K P ((1/16:ℝ)*x)) ∧
  Q.boundaryDerivative = (fun x => (1/64:ℝ) * deriv (costaGTTangentialRobinData K P) ((1/16:ℝ)*x))

/-- A finite chain records actual intermediate problems and their exact data, not an assumed estimate. -/
def CostaGTTangentialChain : (n : ℕ) → (K : CostaGTFlatObliqueControls) →
    CostaGTFlatObliqueProblem K → ℝ≥0 → ℝ≥0 → ℕ → Prop
  | 0, K, P, B, H, k => CostaGTTangentialJetData K P B H k
  | n+1, K, P, B, H, k =>
      ∃ Q : CostaGTFlatObliqueProblem (costaGTQuarterControls (costaGTQuarterControls K)),
        CostaGTTangentialStep K P Q ∧ CostaGTTangentialJetData _ Q B H (k+n) ∧
          CostaGTTangentialChain n _ Q B H k

/-- Finite Hölder input jets construct any prescribed finite chain of genuine
 differentiated problems. Each differentiation consumes one order of input regularity. -/
theorem costaGTTangentialChain_of_finiteJets (n k : ℕ)
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K) (B H : ℝ≥0)
    (h : CostaGTTangentialJetData K P B H (k+n)) : CostaGTTangentialChain n K P B H k := by
  induction n generalizing K P with
  | zero => simpa [CostaGTTangentialChain] using h
  | succ n ih =>
    obtain ⟨hb1,hb2,hc,hctrl,hβ,⟨hf,CH,hH⟩,⟨hA,CA,hAH⟩,⟨hs,CS,hsH⟩,⟨hd,CD,hdH⟩⟩ := h
    obtain ⟨Q,ha11,ha12,ha22,hb1Q,hb2Q,hcQ,hβ1,hβ2,hsol,hsource,hbd,hbdD,hctrlQ,
      _,⟨hdQ,CDQ,hdQH⟩,_,_,hβQ,⟨hsQ,CSQ,hsQH⟩,⟨hAQ,CAQ,hAQH⟩,⟨hvQ,CvQ,hvQH⟩⟩ :=
      costaGTTwiceQuarter_assemble_tangential_with_nextJets (k+n) K P hb1 hb2 hc B H hctrl hβ CH CA CS CD
        (by convert hf using 1 <;> push_cast <;> norm_num [add_assoc])
        (by convert hH using 1 <;> congr 1 <;> omega)
        (by convert hA using 1 <;> push_cast <;> norm_num [add_assoc])
        (by convert hAH using 1 <;> congr 1 <;> omega)
        (by convert hs using 1 <;> push_cast <;> norm_num [add_assoc])
        (by convert hsH using 1 <;> congr 1 <;> omega)
        (by convert hd using 1 <;> push_cast <;> norm_num [add_assoc])
        (by convert hdH using 1 <;> congr 1 <;> omega)
    have hQ : CostaGTTangentialJetData _ Q B H (k+n) := by
      refine ⟨hb1Q,hb2Q,hcQ,hctrlQ,hβQ,?_,?_,?_,?_⟩
      · exact ⟨hvQ,CvQ,by simpa [costaGTQuarterControls] using hvQH⟩
      · exact ⟨hAQ,CAQ,by simpa [costaGTQuarterControls] using hAQH⟩
      · exact ⟨hsQ,CSQ,by simpa [costaGTQuarterControls] using hsQH⟩
      · exact ⟨hdQ,CDQ,by simpa [costaGTQuarterControls] using hdQH⟩
    exact ⟨Q,⟨ha11,ha12,ha22,hβ1,hβ2,hsol,hsource,hbd,hbdD⟩,hQ,ih _ Q hQ⟩

end SteklovLean.Costa
