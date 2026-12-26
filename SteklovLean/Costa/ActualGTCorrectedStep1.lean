module

public import SteklovLean.Costa.ActualGTArticlePairWeight
public import SteklovLean.Costa.ActualGTBoundaryWeightedData
public import SteklovLean.Costa.ActualGTCorrectedBoundaryGradient
public import SteklovLean.Costa.ActualGTInteriorPhysicalHessian
public import SteklovLean.Costa.ActualGTIntrinsicStep1Adapter

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric Filter Topology
open scoped NNReal Topology ContDiff
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 500000
attribute [local instance] weightedRobinSourceNormedAddCommGroup
  weightedRobinSourceNormedSpace weightedHoleTargetNormedAddCommGroup
  weightedHoleTargetNormedSpace

theorem costa_holderOnWith_real_norm_bound
    {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set X} {f : X → F} (α : ℝ≥0) (C : ℝ) (hC : 0 ≤ C)
    (hHolder : HolderOnWith (Real.toNNReal C) α f s) :
    ∀ x ∈ s, ∀ y ∈ s,
      ‖f x - f y‖ ≤ C * dist x y ^ (α : ℝ) := by
  intro x hx y hy
  have h := hHolder x hx y hy
  rw [edist_dist, edist_dist, ENNReal.ofNNReal_toNNReal,
    ENNReal.ofReal_rpow_of_nonneg (dist_nonneg) α.coe_nonneg,
    ← ENNReal.ofReal_mul hC] at h
  rw [ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hC (Real.rpow_nonneg (dist_nonneg) _))] at h
  simpa only [dist_eq_norm] using h


theorem costaActualGTStep1_local_physical_hessian_cover_corrected
    (hGTInterior : GilbargTrudinger1983InteriorSchauder)
    (hGTBoundary : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (α : ℝ≥0) (hαpos : 0 < α) (hαlt1 : α < 1) :
    ∃ c η ε₀ : ℝ, 0 < c ∧ 0 < η ∧ 0 < ε₀ ∧
      ∃ K : CostaGTFlatObliqueControls, ∃ C : ℝ≥0, 0 < C ∧
        ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
        ∃ Ccurve : ℝ≥0, 0 < Ccurve ∧
        ∃ A : ℝ, 0 < A ∧
          ∀ ε : ℝ, (hε : 0 < ε) →
            (hεscale : ε < costaArticleScaleRadius hHM) →
            (hερ : ε < costaWeightedSourceValueHolderRadius hHM) →
            ε < ε₀ →
            ∀ u : CostaPhysicalHoleWeightedSource hHM ε hε α,
              ∀ q : CostaPhysicalHoleCarrier ε,
                let w := costaPhysicalHoleWeight hHM ε q
                ((w ≤ (1 + η) * ε →
                  ∃ W : CostaActualGTChartAssembly hHM ε hε α u 0 K,
                    W.rho = ρ₀ ∧
                    W.curve_third_derivative_bound_constant = Ccurve ∧
                    HolderOnWith
                      (costaActualGTReconstructedPhysicalHessianBoundaryBallConstant
                        hHM ε hε K C α u 0 W)
                      α (costaActualGTPhysicalHessianCarrierField hHM ε hε α u)
                      (ball q (c * w)) ∧
                    (∀ x ∈ ball q (c * w),
                      ‖costaActualGTPhysicalHessianCarrierField hHM ε hε α u x‖ ≤
                        costaActualGTReconstructedPhysicalHessianPointwiseArticleDataBoundOfSource
                          hHM ε hε K C α u 0 W)) ∧
                 ((1 + η) * ε ≤ w →
                  ∃ chart : Metric.ball (0 : ℂ) 1 → Metric.ball q
                    (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η * w),
                    Function.Surjective chart ∧
                    (∀ y z, dist (chart y) (chart z) =
                      (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η * w) *
                        dist y z) ∧
                    (∀ y, ((chart y).val : CostaParameterTorus) =
                      costaTorusProjection
                        (Quotient.out q.val +
                          (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η * w) •
                            (y : ℂ))) ∧
                    HolderOnWith
                        (Real.toNNReal
                        (A * (‖u.val.1‖ +
                          ‖costaWeightedHoleJacobi hHM ε hε hερ
                            α (le_of_lt hαlt1) u‖) /
                          w ^ (1 + (α : ℝ))))
                      α (costaActualGTPhysicalHessianCarrierField hHM ε hε α u)
                      (ball q (c * w)))) := by
  obtain ⟨cB, ηB, εB, hcB, hηB, hεB, K, C, hC, ρ₀, hρ₀,
      Ccurve, hCcurve,
      hboundary⟩ :=
    costaActualGTBoundary_hessian_holder_covers_low_weight_collar_corrected
      hHM α hαpos hαlt1 hGTBoundary
  let η : ℝ := min ηB 1
  have hη : 0 < η := by
    dsimp [η]
    exact lt_min hηB (by norm_num)
  have hηleB : η ≤ ηB := by dsimp [η]; exact min_le_left _ _
  have hηle1 : η ≤ 1 := by dsimp [η]; exact min_le_right _ _
  obtain ⟨A, hA, hinterior⟩ :=
    costaActualGTInteriorChart_step1_hessian_holder
      hGTInterior hHM α (le_of_lt hαlt1) hαpos hαlt1 η hη hηle1
  let δ : ℝ := costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η
  have hδ : 0 < δ := by
    dsimp [δ, costaActualGTInteriorJacobiBallScaleOfWeightRatio]
    apply lt_min
    · dsimp [costaActualGTInteriorWeightBallScale]
      positivity [costaArticleScaleRadius_pos hHM]
    · positivity
  let c : ℝ := min cB (δ / 2)
  have hc : 0 < c := by
    dsimp [c]
    exact lt_min hcB (by positivity [hδ])
  refine ⟨c, η, εB, hc, hη, hεB, K, C, hC, ρ₀, hρ₀,
    Ccurve, hCcurve, A, hA, ?_⟩
  intro ε hε hεscale hερ hεsmall u q
  have hεboundary : ε < εB := hεsmall
  let w := costaPhysicalHoleWeight hHM ε q
  have hw : 0 < w := costaPhysicalHoleWeight_pos hHM ε hε q
  constructor
  · intro hlow
    have hlowB : w ≤ (1 + ηB) * ε := by
      calc
        w ≤ (1 + η) * ε := hlow
        _ ≤ (1 + ηB) * ε :=
          mul_le_mul_of_nonneg_right (by dsimp [η]; linarith [hηleB]) hε.le
    obtain ⟨W, hWρ, hWcurve, hHolder, hPointwise⟩ :=
      hboundary ε hε hεboundary u q hlowB
    have hcB' : c ≤ cB := by dsimp [c]; exact min_le_left _ _
    have hballSubset : ball q (c * w) ⊆ ball q (cB * w) :=
      Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hcB' hw.le)
    refine ⟨W, hWρ, hWcurve, ?_, ?_⟩
    · intro x hx y hy
      exact hHolder x (hballSubset hx) y (hballSubset hy)
    · intro x hx
      exact hPointwise x (hballSubset hx)
  · intro hhigh
    obtain ⟨chart, hsurj, hdistance, hformula, hHolder⟩ :=
      hinterior ε hε hεscale hερ u q hhigh
    have hcδ : c ≤ δ / 2 := by dsimp [c]; exact min_le_right _ _
    have hradius : c * w ≤ (δ * w) / 2 := by
      calc
        c * w ≤ (δ / 2) * w := mul_le_mul_of_nonneg_right hcδ hw.le
        _ = (δ * w) / 2 := by ring
    have hballSubset : ball q (c * w) ⊆ ball q ((δ * w) / 2) :=
      Metric.ball_subset_ball hradius
    refine ⟨chart, hsurj, ?_, ?_, ?_⟩
    · simpa [δ, w] using hdistance
    · simpa [δ, w] using hformula
    · simpa [δ, w] using hHolder.mono hballSubset


theorem costaActualGTStep1_local_hessian_holder_by_article_XYZ_data_corrected
    (hGTInterior : GilbargTrudinger1983InteriorSchauder)
    (hGTBoundary : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (α : ℝ≥0) (hαpos : 0 < α) (hαlt1 : α < 1) :
    ∃ c ε₀ Klocal : ℝ, 0 < c ∧ 0 < ε₀ ∧ 0 ≤ Klocal ∧
      ∀ ε : ℝ, (hε : 0 < ε) →
        (hεscale : ε < costaArticleScaleRadius hHM) →
        (hερ : ε < costaWeightedSourceValueHolderRadius hHM) →
        ε < ε₀ →
        ∀ u : CostaPhysicalHoleWeightedSource hHM ε hε α,
          ∃ hεop : ε < costaWeightedRobinOperatorRadius hHM,
            ∀ q : CostaPhysicalHoleCarrier ε,
              ∀ x y : CostaPhysicalHoleCarrier ε,
                x ∈ ball q (c * costaPhysicalHoleWeight hHM ε q) →
                y ∈ ball q (c * costaPhysicalHoleWeight hHM ε q) →
                ‖costaActualGTPhysicalHessianCarrierField hHM ε hε α u x -
                    costaActualGTPhysicalHessianCarrierField hHM ε hε α u y‖ ≤
                  (Klocal *
                    (‖u.val.1‖ +
                      ‖costaWeightedHoleJacobi hHM ε hε hερ α hαlt1.le u‖ +
                      costaActualGTArticleRobinZData hHM ε hε hεop α hαlt1.le u) /
                    costaPhysicalHoleWeight hHM ε q ^ (1 + (α : ℝ))) *
                    dist x y ^ (α : ℝ) := by
  obtain ⟨c, η, ε₀, hc, hη, hε₀, K, C, hC, ρ₀, hρ₀,
      Ccurve, hCcurve, A, hA, hcover⟩ :=
    costaActualGTStep1_local_physical_hessian_cover_corrected
      hGTInterior hGTBoundary hHM α hαpos hαlt1
  let D : ℝ :=
    (1 + (nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM) : ℝ) *
      (3 / (32 * Real.pi))) + 1 / (4 * Real.pi ^ 2) + 22
  let Cbound : ℝ :=
    costaActualGTBoundaryWeightedArticleDataConstant C ρ₀ α Ccurve η
  let Clow : ℝ :=
    Cbound * D
  let Klocal : ℝ := max A Clow
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hScale : 0 ≤ costaActualGTReconstructedPhysicalHessianScaleFactor
      ρ₀ α Ccurve := by
    unfold costaActualGTReconstructedPhysicalHessianScaleFactor
    positivity
  have hCbound : 0 ≤ Cbound := by
    dsimp [Cbound, costaActualGTBoundaryWeightedArticleDataConstant]
    positivity
  have hClow : 0 ≤ Clow := by dsimp [Clow]; positivity
  have hKlocal : 0 ≤ Klocal := by dsimp [Klocal]; positivity
  refine ⟨c, ε₀, Klocal, hc, hε₀, hKlocal, ?_⟩
  intro ε hε hεscale hερ hεsmall u
  have hfrontNonempty : (frontier (costaPhysicalHoleDomain ε)).Nonempty :=
    costaPhysicalHoleDomain_frontier_nonempty hHM ε hε hεscale
  obtain ⟨pBoundary, hpBoundary⟩ := hfrontNonempty
  have hclosed : closure (costaPhysicalHoleDomain ε) = costaPhysicalHoleDomain ε :=
    closure_eq_iff_isClosed.mpr (costaPhysicalHoleDomain_isClosed ε)
  have hpDomain : pBoundary ∈ costaPhysicalHoleDomain ε :=
    hclosed ▸ frontier_subset_closure hpBoundary
  let qBoundary : CostaPhysicalHoleCarrier ε := ⟨pBoundary, hpDomain⟩
  have hqBoundaryWeight : costaPhysicalHoleWeight hHM ε qBoundary = ε :=
    costaPhysicalHoleWeight_on_frontier hHM ε hεscale qBoundary hpBoundary
  have hboundaryBranches := hcover ε hε hεscale hερ hεsmall u qBoundary
  have hboundaryLow :
      costaPhysicalHoleWeight hHM ε qBoundary ≤ (1 + η) * ε := by
    rw [hqBoundaryWeight]
    nlinarith [hε, hη]
  obtain ⟨Wboundary, _, _, _⟩ := hboundaryBranches.1 hboundaryLow
  have hεop : ε < costaWeightedRobinOperatorRadius hHM :=
    Wboundary.epsilon_robin
  refine ⟨hεop, ?_⟩
  intro q x y hx hy
  let w := costaPhysicalHoleWeight hHM ε q
  let U : ℝ := ‖u.val.1‖
  let T : ℝ := ‖costaWeightedHoleJacobi hHM ε hε hερ α hαlt1.le u‖
  let Z : ℝ := costaActualGTArticleRobinZData hHM ε hε hεop α hαlt1.le u
  let N : ℝ := U + T + Z
  have hw : 0 < w := costaPhysicalHoleWeight_pos hHM ε hε q
  have hwβ : 0 < w ^ (1 + (α : ℝ)) :=
    Real.rpow_pos_of_pos hw _
  have hN : 0 ≤ N := by
    dsimp [N, U, T, Z, costaActualGTArticleRobinZData]
    positivity
  have hbranches := hcover ε hε hεscale hερ hεsmall u q
  rcases hbranches with ⟨hboundary, hinterior⟩
  by_cases hlow : w ≤ (1 + η) * ε
  · obtain ⟨W, hWρ, hWcurve, hHolder, _hPointwise⟩ :=
      hboundary (by simpa [w] using hlow)
    let B : ℝ≥0 := costaActualGTReconstructedPhysicalHessianBoundaryBallConstant
      hHM ε hε K C α u 0 W
    have hHolderReal : HolderOnWith (Real.toNNReal (B : ℝ)) α
        (costaActualGTPhysicalHessianCarrierField hHM ε hε α u)
        (ball q (c * w)) := by
      simpa [B, w] using hHolder
    have hraw := costa_holderOnWith_real_norm_bound α (B : ℝ) B.coe_nonneg
      hHolderReal x (by simpa [w] using hx) y (by simpa [w] using hy)
    have hnormalized :=
      costaActualGTReconstructedPhysicalHessianBoundaryBallConstant_weighted_le_common_geometry
        hε C u 0 W ρ₀ hWρ Ccurve hWcurve η w hη.le hw.le
        (by simpa [w] using hlow)
    have hnormalized' :
        w ^ (1 + (α : ℝ)) * (B : ℝ) ≤
          Cbound *
            (costaActualGTReconstructedPhysicalHessianArticleDataSize
              hHM ε hε K α u 0 W : ℝ) := by
      calc
        w ^ (1 + (α : ℝ)) * (B : ℝ) ≤
            (C : ℝ) *
              (costaActualGTReconstructedPhysicalHessianArticleDataSize
                hHM ε hε K α u 0 W : ℝ) *
              costaActualGTReconstructedPhysicalHessianScaleFactor ρ₀ α Ccurve *
              (1 + η) ^ (1 + (α : ℝ)) *
              (4 * Real.pi / ρ₀) ^ (α : ℝ) := by
                simpa [B] using hnormalized
        _ = Cbound *
            (costaActualGTReconstructedPhysicalHessianArticleDataSize
              hHM ε hε K α u 0 W : ℝ) := by
                dsimp [Cbound, costaActualGTBoundaryWeightedArticleDataConstant]
                ring
    have harticle :=
      costaActualGTReconstructedPhysicalHessianArticleDataSize_le_common_XYZ_data
        hHM ε hε α u 0 K W
    have hproof : hεop = W.epsilon_robin := Subsingleton.elim _ _
    have harticle' :
        (costaActualGTReconstructedPhysicalHessianArticleDataSize
          hHM ε hε K α u 0 W : ℝ) ≤ D * N := by
      simpa [D, N, U, T, Z, hproof] using harticle
    have hboundaryCoeff : (B : ℝ) ≤ Clow * N / w ^ (1 + (α : ℝ)) := by
      apply (le_div_iff₀ hwβ).2
      calc
        (B : ℝ) * w ^ (1 + (α : ℝ)) =
            w ^ (1 + (α : ℝ)) * (B : ℝ) := by ring
        _ ≤ Cbound *
            (costaActualGTReconstructedPhysicalHessianArticleDataSize
              hHM ε hε K α u 0 W : ℝ) := hnormalized'
        _ ≤ Cbound * (D * N) :=
          mul_le_mul_of_nonneg_left harticle' hCbound
        _ = Clow * N := by dsimp [Clow]; ring
    calc
      ‖costaActualGTPhysicalHessianCarrierField hHM ε hε α u x -
          costaActualGTPhysicalHessianCarrierField hHM ε hε α u y‖ ≤
        (B : ℝ) * dist x y ^ (α : ℝ) := hraw
      _ ≤ (Clow * N / w ^ (1 + (α : ℝ))) * dist x y ^ (α : ℝ) :=
        mul_le_mul_of_nonneg_right hboundaryCoeff
          (Real.rpow_nonneg (dist_nonneg) _)
      _ ≤ (Klocal * N / w ^ (1 + (α : ℝ))) * dist x y ^ (α : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (dist_nonneg) _)
        apply div_le_div_of_nonneg_right _ hwβ.le
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hN
  · have hhigh : (1 + η) * ε ≤ w :=
      le_of_not_gt (fun h => hlow h.le)
    obtain ⟨chart, _, _, _, hHolder⟩ := hinterior (by simpa [w] using hhigh)
    let Cint : ℝ := A * (U + T) / w ^ (1 + (α : ℝ))
    have hCint : 0 ≤ Cint := by
      dsimp [Cint, U, T]
      positivity
    have hHolderReal : HolderOnWith (Real.toNNReal Cint) α
        (costaActualGTPhysicalHessianCarrierField hHM ε hε α u)
        (ball q (c * w)) := by
      simpa only [Cint, w] using hHolder
    have hraw := costa_holderOnWith_real_norm_bound α Cint hCint
      hHolderReal x (by simpa [w] using hx) y (by simpa [w] using hy)
    have hZ_nonneg : 0 ≤ Z := by
      dsimp [Z, costaActualGTArticleRobinZData]
      positivity
    have hUT : 0 ≤ U + T := by dsimp [U, T]; positivity
    have hUTleN : U + T ≤ N := by dsimp [N]; linarith [hZ_nonneg]
    have hcoeff : Cint ≤ Klocal * N / w ^ (1 + (α : ℝ)) := by
      dsimp [Cint]
      apply div_le_div_of_nonneg_right _ hwβ.le
      calc
        A * (U + T) ≤ Klocal * (U + T) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hUT
        _ ≤ Klocal * N := mul_le_mul_of_nonneg_left hUTleN hKlocal
    calc
      ‖costaActualGTPhysicalHessianCarrierField hHM ε hε α u x -
          costaActualGTPhysicalHessianCarrierField hHM ε hε α u y‖ ≤
        Cint * dist x y ^ (α : ℝ) := hraw
      _ ≤ (Klocal * N / w ^ (1 + (α : ℝ))) * dist x y ^ (α : ℝ) :=
        mul_le_mul_of_nonneg_right hcoeff
          (Real.rpow_nonneg (dist_nonneg) _)

/-- For the actual Costa source Hessian, the weighted pointwise supremum
needed for pair globalization follows from the actual weighted C² graph norm.
Thus only the centered local Hessian estimates and their common data majorant
remain as inputs; the actual weight comparison is supplied by its geometric
theorem. -/

theorem costaActualGTStep1_global_weighted_hessian_pointwise_bound_by_article_XYZ_data_corrected
    (hGTInterior : GilbargTrudinger1983InteriorSchauder)
    (hGTBoundary : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (α : ℝ≥0) (hαpos : 0 < α) (hαlt1 : α < 1) :
    ∃ Cglobal ε₀ : ℝ, 0 < Cglobal ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, (hε : 0 < ε) →
        (hεscale : ε < costaArticleScaleRadius hHM) →
        (hερ : ε < costaWeightedSourceValueHolderRadius hHM) →
        ε < ε₀ →
        ∀ u : CostaPhysicalHoleWeightedSource hHM ε hε α,
          ∃ hεop : ε < costaWeightedRobinOperatorRadius hHM,
            ∀ q : CostaPhysicalHoleCarrier ε,
              costaPhysicalHoleWeight hHM ε q *
            ‖costaActualGTPhysicalHessianCarrierField hHM ε hε α u q‖ ≤
                Cglobal *
                  (‖u.val.1‖ +
                    ‖costaWeightedHoleJacobi hHM ε hε hερ α
                      (le_of_lt hαlt1) u‖ +
                    costaActualGTArticleRobinZData hHM ε hε hεop α
                      (le_of_lt hαlt1) u) := by
  obtain ⟨c, η, ε₀, hc, hη, hε₀, K, C, hC, ρ₀, hρ₀,
      Ccurve, hCcurve, _Aholder, _hAholder, hcover⟩ :=
    costaActualGTStep1_local_physical_hessian_cover_corrected
      hGTInterior hGTBoundary hHM α hαpos hαlt1
  let ηI : ℝ := min η 1
  have hηI : 0 < ηI := by
    dsimp [ηI]
    exact lt_min hη (by norm_num)
  have hηI1 : ηI ≤ 1 := by dsimp [ηI]; exact min_le_right _ _
  have hηIη : ηI ≤ η := by dsimp [ηI]; exact min_le_left _ _
  obtain ⟨Apoint, hApoint, hinterior⟩ :=
    costaActualGTInteriorChart_step1_hessian_weighted_pointwise_bound
      hGTInterior hHM α (le_of_lt hαlt1) hαpos hαlt1 ηI hηI hηI1
  let Dxyz : ℝ :=
    (1 + (nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM) : ℝ) *
      (3 / (32 * Real.pi))) + 1 / (4 * Real.pi ^ 2) + 22
  let Sboundary : ℝ :=
    costaActualGTReconstructedPhysicalHessianPointwiseWeightScaleFactor ρ₀ η
  let Clow : ℝ := (C : ℝ) * Dxyz * Sboundary
  let Cglobal : ℝ := max Apoint Clow
  have hDxyz : 0 ≤ Dxyz := by dsimp [Dxyz]; positivity
  have hSboundary : 0 ≤ Sboundary := by
    dsimp [Sboundary,
      costaActualGTReconstructedPhysicalHessianPointwiseWeightScaleFactor]
    positivity
  have hClow : 0 ≤ Clow := by dsimp [Clow]; positivity
  have hCglobal : 0 < Cglobal := by
    dsimp [Cglobal]
    exact lt_of_lt_of_le hApoint (le_max_left _ _)
  refine ⟨Cglobal, ε₀, hCglobal, hε₀, ?_⟩
  intro ε hε hεscale hερ hεsmall u
  have hfrontNonempty : (frontier (costaPhysicalHoleDomain ε)).Nonempty :=
    costaPhysicalHoleDomain_frontier_nonempty hHM ε hε hεscale
  obtain ⟨pBoundary, hpBoundary⟩ := hfrontNonempty
  have hclosed : closure (costaPhysicalHoleDomain ε) = costaPhysicalHoleDomain ε :=
    closure_eq_iff_isClosed.mpr (costaPhysicalHoleDomain_isClosed ε)
  have hpDomain : pBoundary ∈ costaPhysicalHoleDomain ε :=
    hclosed ▸ frontier_subset_closure hpBoundary
  let qBoundary : CostaPhysicalHoleCarrier ε := ⟨pBoundary, hpDomain⟩
  have hqBoundaryWeight : costaPhysicalHoleWeight hHM ε qBoundary = ε :=
    costaPhysicalHoleWeight_on_frontier hHM ε hεscale qBoundary hpBoundary
  have hboundaryBranches := hcover ε hε hεscale hερ hεsmall u qBoundary
  have hboundaryLow :
      costaPhysicalHoleWeight hHM ε qBoundary ≤ (1 + η) * ε := by
    rw [hqBoundaryWeight]
    nlinarith [hε, hη]
  obtain ⟨Wboundary, _, _, _, _⟩ := hboundaryBranches.1 hboundaryLow
  let hεop : ε < costaWeightedRobinOperatorRadius hHM := Wboundary.epsilon_robin
  refine ⟨hεop, ?_⟩
  intro q
  let w := costaPhysicalHoleWeight hHM ε q
  let U : ℝ := ‖u.val.1‖
  let T : ℝ := ‖costaWeightedHoleJacobi hHM ε hε hερ α
    (le_of_lt hαlt1) u‖
  let Z : ℝ := costaActualGTArticleRobinZData hHM ε hε hεop α
    (le_of_lt hαlt1) u
  let N : ℝ := U + T + Z
  have hw : 0 < w := costaPhysicalHoleWeight_pos hHM ε hε q
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hZ : 0 ≤ Z := by
    dsimp [Z, costaActualGTArticleRobinZData]
    positivity
  have hN : 0 ≤ N := by dsimp [N]; linarith
  have hbranches := hcover ε hε hεscale hερ hεsmall u q
  rcases hbranches with ⟨hboundary, _hinteriorCover⟩
  by_cases hlow : w ≤ (1 + η) * ε
  · obtain ⟨W, hWρ, _hWcurve, _hHolder, hpointwise⟩ :=
      hboundary hlow
    have hqball : q ∈ ball q (c * w) :=
      Metric.mem_ball_self (mul_pos hc hw)
    have hraw := hpointwise q hqball
    let Dlocal : ℝ :=
      ((1 + (nnHolderNorm 1 (costaArticleSaddleWeightCMap hHM) : ℝ) *
          (3 / (32 * Real.pi))) * ‖u.val.1‖) +
        (1 / (4 * Real.pi ^ 2)) *
          ‖costaWeightedHoleJacobi hHM ε hε W.epsilon_target α
            (W.alpha_eq ▸ K.alpha_lt_one).le u‖ +
        22 * (W.problem.boundarySup : ℝ)
    have hWdata :
        costaActualGTReconstructedPhysicalHessianArticleDataSize
            hHM ε hε K α u 0 W = Real.toNNReal Dlocal := by
      rfl
    have hDlocal :
        Dlocal =
          (costaActualGTReconstructedPhysicalHessianArticleDataSize
            hHM ε hε K α u 0 W : ℝ) := by
      rw [hWdata, Real.coe_toNNReal _ (by dsimp [Dlocal]; positivity)]
    have hscaled :=
      costaActualGTReconstructedPhysicalHessianPointwiseArticleDataBoundOfSource_weight_le
        hε C α u 0 W η w hlow
    have hscaled' :
        w * costaActualGTReconstructedPhysicalHessianPointwiseArticleDataBoundOfSource
            hHM ε hε K C α u 0 W ≤
          (C : ℝ) * Dlocal *
            costaActualGTReconstructedPhysicalHessianPointwiseWeightScaleFactor
              W.rho η := by
      simpa [Dlocal] using hscaled
    have hdata :=
      costaActualGTReconstructedPhysicalHessianArticleDataSize_le_common_XYZ_data
        hHM ε hε α u 0 K W
    have hproof : hεop = W.epsilon_robin := Subsingleton.elim _ _
    have hdata' :
        (costaActualGTReconstructedPhysicalHessianArticleDataSize
          hHM ε hε K α u 0 W : ℝ) ≤ Dxyz * N := by
      simpa [Dxyz, N, U, T, Z, hproof] using hdata
    have hDlocal' : Dlocal ≤ Dxyz * N := by
      calc
        Dlocal =
            (costaActualGTReconstructedPhysicalHessianArticleDataSize
              hHM ε hε K α u 0 W : ℝ) := hDlocal
        _ ≤ Dxyz * N := hdata'
    have hCnonneg : 0 ≤ (C : ℝ) := C.coe_nonneg
    have hSlocal : 0 ≤
        costaActualGTReconstructedPhysicalHessianPointwiseWeightScaleFactor
          W.rho η := by
      have hb : 0 ≤ 4 * Real.pi / W.rho :=
        (div_pos (by positivity) W.rho_pos).le
      have hm : 0 ≤ (128 / Real.pi) * W.rho ^ 2 := by positivity
      unfold costaActualGTReconstructedPhysicalHessianPointwiseWeightScaleFactor
      positivity
    have hscaled'' :
        (C : ℝ) * Dlocal *
            costaActualGTReconstructedPhysicalHessianPointwiseWeightScaleFactor
              W.rho η ≤ Clow * N := by
      calc
        _ ≤ (C : ℝ) * (Dxyz * N) *
            costaActualGTReconstructedPhysicalHessianPointwiseWeightScaleFactor
              W.rho η := by
          apply mul_le_mul_of_nonneg_right _ hSlocal
          exact mul_le_mul_of_nonneg_left hDlocal' hCnonneg
        _ = Clow * N := by
          rw [hWρ]
          dsimp [Clow, Sboundary]
          ring
    calc
      w * ‖costaActualGTPhysicalHessianCarrierField hHM ε hε α u q‖ ≤
          w * costaActualGTReconstructedPhysicalHessianPointwiseArticleDataBoundOfSource
              hHM ε hε K C α u 0 W :=
        mul_le_mul_of_nonneg_left hraw hw.le
      _ ≤ (C : ℝ) * Dlocal *
          costaActualGTReconstructedPhysicalHessianPointwiseWeightScaleFactor
            W.rho η := hscaled'
      _ ≤ Clow * N := hscaled''
      _ ≤ Cglobal * N :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hN
  · have hhigh : (1 + η) * ε ≤ w :=
      le_of_not_gt (fun h => hlow h.le)
    have hseparatedI : (1 + ηI) * ε ≤ w := by
      dsimp [ηI] at hηIη ⊢
      nlinarith [hε, hηIη, hhigh]
    have hinter := hinterior ε hε hεscale hερ u q hseparatedI
    have hUT : 0 ≤ U + T := add_nonneg hU hT
    have hUTN : U + T ≤ N := by
      dsimp [N]
      exact le_add_of_nonneg_right hZ
    calc
      w * ‖costaActualGTPhysicalHessianCarrierField hHM ε hε α u q‖ ≤
          Apoint * (U + T) := by simpa [w, U, T] using hinter
      _ ≤ Apoint * N := mul_le_mul_of_nonneg_left hUTN hApoint.le
      _ ≤ Cglobal * N :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hN

/-- The actual weighted Hessian Holder pairs are controlled by the article's
three global data terms. This combines the all-center local Holder estimate
with the global first-power pointwise supremum, rescaling the common data
majorant once so both hypotheses of the generic pair-gluing theorem use the
same bound. -/

theorem costaActualGT_actual_source_article_pairs_controlled_by_XYZ_data_corrected
    (hGTInterior : GilbargTrudinger1983InteriorSchauder)
    (hGTBoundary : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (α : ℝ≥0) (hαpos : 0 < α) (hαlt1 : α < 1) :
    ∃ εpair Cpair : ℝ, 0 < εpair ∧
      ∀ ε : ℝ, (hε : 0 < ε) →
        (hεscale : ε < costaArticleScaleRadius hHM) →
        (hερ : ε < costaWeightedSourceValueHolderRadius hHM) →
        ε < εpair →
        ∀ u : CostaPhysicalHoleWeightedSource hHM ε hε α,
          ∃ hεop : ε < costaWeightedRobinOperatorRadius hHM,
            ∀ p : LocalWeightedHolderPairs (CostaPhysicalHoleCarrier ε)
              (fun x => costaPhysicalHoleWeight hHM ε x / (8 * Real.pi)),
              ‖localWeightedHolderDifference α
                (fun x => costaPhysicalHoleWeight hHM ε x ^ (1 + (α : ℝ)))
                (fun x => costaPhysicalHoleWeight hHM ε x / (8 * Real.pi))
                (costaActualGTPhysicalHessianCarrierField hHM ε hε α u) p‖ ≤
                Cpair *
                  (‖u.val.1‖ +
                    ‖costaWeightedHoleJacobi hHM ε hε hερ α
                      (le_of_lt hαlt1) u‖ +
                    costaActualGTArticleRobinZData hHM ε hε hεop α
                      (le_of_lt hαlt1) u) := by
  obtain ⟨c, εlocal, Klocal, hc, hεlocal, hKlocal, hlocal⟩ :=
    costaActualGTStep1_local_hessian_holder_by_article_XYZ_data_corrected
      hGTInterior hGTBoundary hHM α hαpos hαlt1
  obtain ⟨Csup, εsup, _hCsup, hεsup, hglobal⟩ :=
    costaActualGTStep1_global_weighted_hessian_pointwise_bound_by_article_XYZ_data_corrected
      hGTInterior hGTBoundary hHM α hαpos hαlt1
  let εpair : ℝ := min εlocal εsup
  let Cscale : ℝ := max Csup 1
  let Kpair : ℝ := max (Klocal * 2 ^ (1 + (α : ℝ)))
    (4 * (2 / c) ^ (α : ℝ))
  let Cpair : ℝ := Kpair * Cscale
  have hεpair : 0 < εpair := by
    dsimp [εpair]
    exact lt_min hεlocal hεsup
  refine ⟨εpair, Cpair, hεpair, ?_⟩
  intro ε hε hεscale hερ hεsmall u
  have hεlocal : ε < εlocal :=
    lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεglobal : ε < εsup :=
    lt_of_lt_of_le hεsmall (min_le_right _ _)
  obtain ⟨hεop, hlocalBound⟩ := hlocal ε hε hεscale hερ hεlocal u
  obtain ⟨hεopGlobal, hglobalBound⟩ :=
    hglobal ε hε hεscale hερ hεglobal u
  have hproof : hεop = hεopGlobal := Subsingleton.elim _ _
  let D : ℝ :=
    ‖u.val.1‖ +
      ‖costaWeightedHoleJacobi hHM ε hε hερ α (le_of_lt hαlt1) u‖ +
      costaActualGTArticleRobinZData hHM ε hε hεop α (le_of_lt hαlt1) u
  let Nlarge : ℝ := Cscale * D
  have hD : 0 ≤ D := by
    dsimp [D, costaActualGTArticleRobinZData]
    positivity
  have hCscale : 1 ≤ Cscale := by dsimp [Cscale]; exact le_max_right _ _
  have hDleNlarge : D ≤ Nlarge := by
    calc
      D = 1 * D := by ring
      _ ≤ Cscale * D := mul_le_mul_of_nonneg_right hCscale hD
      _ = Nlarge := rfl
  have hNlarge : 0 ≤ Nlarge := by dsimp [Nlarge]; positivity
  have hpoint : ∀ q : CostaPhysicalHoleCarrier ε,
      costaPhysicalHoleWeight hHM ε q *
          ‖costaActualGTPhysicalHessianCarrierField hHM ε hε α u q‖ ≤ Nlarge := by
    intro q
    have hglobal' :
        costaPhysicalHoleWeight hHM ε q *
        ‖costaActualGTPhysicalHessianCarrierField hHM ε hε α u q‖ ≤
          Csup * D := by
      simpa [D, hproof] using hglobalBound q
    calc
      _ ≤ Csup * D := hglobal'
      _ ≤ Cscale * D :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hD
      _ = Nlarge := rfl
  have hlocal' : ∀ q x y,
      x ∈ ball q (c * costaPhysicalHoleWeight hHM ε q) →
      y ∈ ball q (c * costaPhysicalHoleWeight hHM ε q) →
        ‖costaActualGTPhysicalHessianCarrierField hHM ε hε α u x -
            costaActualGTPhysicalHessianCarrierField hHM ε hε α u y‖ ≤
          (Klocal * Nlarge /
            (costaPhysicalHoleWeight hHM ε q) ^ (1 + (α : ℝ))) *
            dist x y ^ (α : ℝ) := by
    intro q x y hx hy
    have hq : 0 < costaPhysicalHoleWeight hHM ε q :=
      costaPhysicalHoleWeight_pos hHM ε hε q
    have hqpow : 0 < (costaPhysicalHoleWeight hHM ε q) ^
        (1 + (α : ℝ)) := Real.rpow_pos_of_pos hq _
    have hraw := hlocalBound q x y hx hy
    have hcoeff :
        Klocal * D / (costaPhysicalHoleWeight hHM ε q) ^
            (1 + (α : ℝ)) ≤
          Klocal * Nlarge / (costaPhysicalHoleWeight hHM ε q) ^
            (1 + (α : ℝ)) := by
      apply div_le_div_of_nonneg_right _ hqpow.le
      exact mul_le_mul_of_nonneg_left hDleNlarge hKlocal
    calc
      _ ≤ (Klocal * D /
          (costaPhysicalHoleWeight hHM ε q) ^ (1 + (α : ℝ))) *
            dist x y ^ (α : ℝ) := by simpa [D] using hraw
      _ ≤ (Klocal * Nlarge /
          (costaPhysicalHoleWeight hHM ε q) ^ (1 + (α : ℝ))) *
            dist x y ^ (α : ℝ) :=
        mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg (dist_nonneg) _)
  have hpair :=
    costaActualGT_local_weighted_hessian_holder_controls_article_pairs
      α (costaPhysicalHoleWeight hHM ε)
      (costaActualGTPhysicalHessianCarrierField hHM ε hε α u)
      c Klocal Nlarge hαpos hc hKlocal hNlarge
      (fun q => costaPhysicalHoleWeight_pos hHM ε hε q)
      (by
        intro q x hx
        have hxval : dist x.val q.val <
            costaPhysicalHoleWeight hHM ε q / (8 * Real.pi) := by
          simpa only [Subtype.dist_eq] using hx
        exact costaPhysicalHole_weight_le_two_of_article_holder_ball
          hHM ε hε q x
          (by simpa only [Metric.mem_ball, dist_comm] using hxval))
      hpoint hlocal'
  refine ⟨hεop, ?_⟩
  intro p
  calc
    ‖localWeightedHolderDifference α
        (fun x => costaPhysicalHoleWeight hHM ε x ^ (1 + (α : ℝ)))
        (fun x => costaPhysicalHoleWeight hHM ε x / (8 * Real.pi))
        (costaActualGTPhysicalHessianCarrierField hHM ε hε α u) p‖ ≤
      Kpair * Nlarge := hpair p
    _ = Cpair * D := by
      dsimp [Cpair, Kpair, Nlarge, Cscale]
      ring


theorem costaActualGTStep1_article_X_norm_bound_by_XYZ_data_corrected
    (hGTInterior : GilbargTrudinger1983InteriorSchauder)
    (hGTBoundary : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (α : ℝ≥0) (hαpos : 0 < α) (hαlt1 : α < 1) :
    ∃ Cstep ε₀ : ℝ, 0 < Cstep ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, (hε : 0 < ε) →
        (hεscale : ε < costaArticleScaleRadius hHM) →
        (hερ : ε < costaWeightedSourceValueHolderRadius hHM) →
        ε < ε₀ →
        ∀ u : CostaPhysicalHoleWeightedSource hHM ε hε α,
          ∃ hεop : ε < costaWeightedRobinOperatorRadius hHM,
            costaPhysicalHoleWeightedArticleSize hHM ε hε α u ≤
              Cstep *
                (‖u.val.1‖ +
                  ‖costaWeightedHoleJacobi hHM ε hε hερ α
                    (le_of_lt hαlt1) u‖ +
                  costaActualGTArticleRobinZData hHM ε hε hεop α
                    (le_of_lt hαlt1) u) := by
  obtain ⟨Cgrad, εgrad, hCgrad, hεgrad, hglobalGrad⟩ :=
    costaActualGTStep1_global_gradient_bound_by_article_XYZ_data_corrected
      hGTInterior hGTBoundary hHM α hαpos hαlt1
  obtain ⟨Chessian, εhessian, hChessian, hεhessian, hglobalHessian⟩ :=
    costaActualGTStep1_global_weighted_hessian_pointwise_bound_by_article_XYZ_data_corrected
      hGTInterior hGTBoundary hHM α hαpos hαlt1
  obtain ⟨εpair, Cpair, hεpair, hglobalPairs⟩ :=
    costaActualGT_actual_source_article_pairs_controlled_by_XYZ_data_corrected
      hGTInterior hGTBoundary hHM α hαpos hαlt1
  let Cbase : ℝ := max 1 (max Cgrad (max Chessian Cpair))
  let Cstep : ℝ := 4 * Cbase
  let ε₀ : ℝ := min εgrad (min εhessian εpair)
  have hCbase : 0 < Cbase := by
    dsimp [Cbase]
    positivity
  have hCbaseOne : 1 ≤ Cbase := by
    dsimp [Cbase]
    exact le_max_left _ _
  have hCgradBase : Cgrad ≤ Cbase := by
    dsimp [Cbase]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hChessianBase : Chessian ≤ Cbase := by
    dsimp [Cbase]
    exact (le_max_left _ _).trans (le_max_right _ _) |>.trans (le_max_right _ _)
  have hCpairBase : Cpair ≤ Cbase := by
    dsimp [Cbase]
    exact (le_max_right _ _).trans (le_max_right _ _) |>.trans (le_max_right _ _)
  have hCstep : 0 < Cstep := by dsimp [Cstep]; positivity
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min hεgrad (lt_min hεhessian hεpair)
  refine ⟨Cstep, ε₀, hCstep, hε₀, ?_⟩
  intro ε hε hεscale hερ hεsmall u
  have hεgrad' : ε < εgrad :=
    lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεinner : ε < min εhessian εpair :=
    lt_of_lt_of_le hεsmall (min_le_right _ _)
  have hεhessian' : ε < εhessian :=
    lt_of_lt_of_le hεinner (min_le_left _ _)
  have hεpair' : ε < εpair :=
    lt_of_lt_of_le hεinner (min_le_right _ _)
  obtain ⟨hεop, hgradient⟩ :=
    hglobalGrad ε hε hεscale hερ hεgrad' u
  obtain ⟨hεopHessian, hhessian⟩ :=
    hglobalHessian ε hε hεscale hερ hεhessian' u
  obtain ⟨hεopPair, hpairs⟩ :=
    hglobalPairs ε hε hεscale hερ hεpair' u
  have hproofHessian : hεop = hεopHessian := Subsingleton.elim _ _
  have hproofPair : hεop = hεopPair := Subsingleton.elim _ _
  refine ⟨hεop, ?_⟩
  let w := costaPhysicalHoleWeight hHM ε
  let U : ℝ := ‖u.val.1‖
  let T : ℝ := ‖costaWeightedHoleJacobi hHM ε hε hερ α
    (le_of_lt hαlt1) u‖
  let Z : ℝ := costaActualGTArticleRobinZData hHM ε hε hεop α
    (le_of_lt hαlt1) u
  let N : ℝ := U + T + Z
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hZ : 0 ≤ Z := by
    dsimp [Z, costaActualGTArticleRobinZData]
    positivity
  have hN : 0 ≤ N := by dsimp [N]; linarith
  have hUleN : U ≤ N := by dsimp [N]; linarith
  have hCbaseN : 0 ≤ Cbase * N := mul_nonneg hCbase.le hN
  have hUbound : U ≤ Cbase * N := by
    calc
      U ≤ N := hUleN
      _ = 1 * N := by ring
      _ ≤ Cbase * N := mul_le_mul_of_nonneg_right hCbaseOne hN
  have hgradientPoint : ∀ q : CostaPhysicalHoleCarrier ε,
      ‖u.val.2.1 q‖ ≤ Cgrad * N := by
    intro q
    simpa only [U, T, Z, N] using hgradient q
  have hgradientNorm : ‖u.val.2.1‖ ≤ Cgrad * N := by
    apply (ContinuousMap.norm_le _ (mul_nonneg hCgrad.le hN)).mpr
    exact hgradientPoint
  have hgradientBound : ‖u.val.2.1‖ ≤ Cbase * N :=
    hgradientNorm.trans (mul_le_mul_of_nonneg_right hCgradBase hN)
  have hHessianBase : ∀ q : CostaPhysicalHoleCarrier ε,
      w q * ‖costaActualGTPhysicalHessianCarrierField hHM ε hε α u q‖ ≤
        Chessian * N := by
    intro q
    simpa only [U, T, Z, N, hproofHessian] using hhessian q
  have hHessianPoint : ∀ q : CostaPhysicalHoleCarrier ε,
      w q * ‖scaledLocalHolderToContinuous α w
        (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 q‖ ≤
        Cbase * N := by
    intro q
    calc
      w q * ‖scaledLocalHolderToContinuous α w
          (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 q‖ ≤
          Chessian * N := by
            simpa only [costaActualGTPhysicalHessianCarrierField] using hHessianBase q
      _ ≤ Cbase * N := mul_le_mul_of_nonneg_right hChessianBase hN
  have hPairBase : ∀ p : LocalWeightedHolderPairs
      (CostaPhysicalHoleCarrier ε)
        (fun q => w q / (8 * Real.pi)),
      ‖localWeightedHolderDifference α
        (fun q => w q ^ (1 + (α : ℝ)))
        (fun q => w q / (8 * Real.pi))
        (costaActualGTPhysicalHessianCarrierField hHM ε hε α u) p‖ ≤
        Cpair * N := by
    intro p
    simpa only [U, T, Z, N, hproofPair] using hpairs p
  have hPairPoint : ∀ p : LocalWeightedHolderPairs
      (CostaPhysicalHoleCarrier ε)
        (fun q => w q / (8 * Real.pi)),
      ‖localWeightedHolderDifference α
        (fun q => w q ^ (1 + (α : ℝ)))
        (fun q => w q / (8 * Real.pi))
        (scaledLocalHolderToContinuous α w
          (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2) p‖ ≤
        Cbase * N := by
    intro p
    change ‖localWeightedHolderDifference α
        (fun q => w q ^ (1 + (α : ℝ)))
        (fun q => w q / (8 * Real.pi))
        (costaActualGTPhysicalHessianCarrierField hHM ε hε α u) p‖ ≤
      Cbase * N
    calc
      ‖localWeightedHolderDifference α
          (fun q => w q ^ (1 + (α : ℝ)))
          (fun q => w q / (8 * Real.pi))
          (costaActualGTPhysicalHessianCarrierField hHM ε hε α u) p‖ ≤
          Cpair * N := hPairBase p
      _ ≤ Cbase * N := mul_le_mul_of_nonneg_right hCpairBase hN
  have hvalueNorm : ‖u.val.1‖ ≤ Cbase * N := by
    simpa only [U] using hUbound
  have hvaluePoint : ∀ q : CostaPhysicalHoleCarrier ε,
      ‖u.val.1 q‖ ≤ Cbase * N :=
    (ContinuousMap.norm_le _ hCbaseN).mp hvalueNorm
  have hgradientPoint' : ∀ q : CostaPhysicalHoleCarrier ε,
      ‖u.val.2.1 q‖ ≤ Cbase * N :=
    (ContinuousMap.norm_le _ hCbaseN).mp hgradientBound
  have hgraphNorm : ‖u‖ ≤ Cbase * N := by
    apply (weightedOpenC2Graph_norm_iff α w
      (costaPhysicalHoleWeight_pos hHM ε hε)
      (costaPhysicalHoleInteriorLift ε) (costaPhysicalHoleInteriorReading ε)
      u (Cbase * N) hCbaseN).mpr
    exact ⟨hvaluePoint, hgradientPoint', hHessianPoint, hPairPoint⟩
  have harticleComparison :=
    costaPhysicalHoleWeightedArticleSize_comparison hHM ε hε α u
  calc
    costaPhysicalHoleWeightedArticleSize hHM ε hε α u ≤ 4 * ‖u‖ :=
      harticleComparison.2
    _ ≤ 4 * (Cbase * N) :=
      mul_le_mul_of_nonneg_left hgraphNorm (by norm_num)
    _ = Cstep * N := by dsimp [Cstep]; ring


theorem costaActualGTStep1_graph_norm_bound_by_intrinsic_residual_corrected
    (hGTInterior : GilbargTrudinger1983InteriorSchauder)
    (hGTBoundary : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (α : ℝ≥0) (hαpos : 0 < α) (hαlt1 : α < 1) :
    ∃ Cstep ε₀ : ℝ, 0 < Cstep ∧ 0 < ε₀ ∧
      ∀ e : CostaSmallParameter (costaUniformSequenceCutoff hHM),
        (e : ℝ) < ε₀ →
        ∀ v : CostaUniformSequenceSource hHM α e,
          ‖v‖ ≤ Cstep * (‖v.val.val.1‖ +
            costaUniformIntrinsicArticleResidual hHM α hαlt1.le e v) := by
  obtain ⟨Cstep, ε₀, hCstep, hε₀, hStep1⟩ :=
    costaActualGTStep1_article_X_norm_bound_by_XYZ_data_corrected
      hGTInterior hGTBoundary hHM α hαpos hαlt1
  refine ⟨Cstep, ε₀, hCstep, hε₀, ?_⟩
  intro e hsmall v
  let hε := e.property.1
  have hεscale : (e : ℝ) < costaArticleScaleRadius hHM :=
    costaUniformSequenceParameter_lt_articleScaleRadius hHM e
  have hερ : (e : ℝ) < costaWeightedSourceValueHolderRadius hHM :=
    (costaUniformSequenceParameter_lt_boundaryRadius hHM e).trans_le
      (costaWeightedHoleBoundaryRadius_le_value hHM)
  obtain ⟨hεop, harticle⟩ := hStep1 (e : ℝ) hε hεscale hερ hsmall v.val
  let hεopCanonical :=
    (costaUniformSequenceParameter_lt_boundaryRadius hHM e).trans_le
      (costaWeightedHoleBoundaryRadius_le_Robin hHM)
  have hεopEq : hεopCanonical = hεop := Subsingleton.elim _ _
  have hresidual :
      costaUniformIntrinsicArticleResidual hHM α hαlt1.le e v =
        ‖costaWeightedHoleJacobi hHM (e : ℝ) hε hερ α hαlt1.le
          v.val‖ + costaActualGTArticleRobinZData hHM (e : ℝ) hε hεop α
            hαlt1.le v.val := by
    rfl
  have hcomparison := costaPhysicalHoleWeightedArticleSize_comparison
    hHM (e : ℝ) hε α v.val
  calc
    ‖v‖ = ‖v.val‖ := rfl
    _ ≤ costaPhysicalHoleWeightedArticleSize hHM (e : ℝ) hε α v.val :=
      hcomparison.1
    _ ≤ Cstep * (‖v.val.val.1‖ +
        costaUniformIntrinsicArticleResidual hHM α hαlt1.le e v) := by
      simpa [hresidual, add_assoc] using harticle

/-- If the exact article estimate failed while its proved Step 1 reduction
holds, one obtains a normalized sequence with vanishing intrinsic residual
and the same Step 1 inequality at every index. A finite shift ensures every
member lies in the small-scale range where the geometric Schauder reduction
applies. -/

theorem costa_no_uniform_intrinsic_estimate_has_step1_sequence_corrected
    (hGTInterior : GilbargTrudinger1983InteriorSchauder)
    (hGTBoundary : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (α : ℝ≥0) (hαpos : 0 < α) (hαlt1 : α < 1)
    (hno : ¬ ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ e : CostaSmallParameter (costaUniformSequenceCutoff hHM),
        (e : ℝ) < δ →
        ∀ u : CostaUniformSequenceSource hHM α e,
          costaPhysicalHoleWeightedArticleSize hHM e.val e.property.1 α u.val ≤
            C * costaUniformIntrinsicArticleResidual hHM α hαlt1.le e u) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
    ∃ e : ℕ → CostaSmallParameter (costaUniformSequenceCutoff hHM),
      ∃ u : ∀ n, CostaUniformSequenceSource hHM α (e n),
        (∀ n, ‖u n‖ = 1) ∧
        Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0) ∧
        Tendsto (fun n => costaUniformIntrinsicArticleResidual hHM α hαlt1.le
          (e n) (u n)) atTop (𝓝 0) ∧
        ∀ n, ‖u n‖ ≤ C₀ * (‖(u n).val.val.1‖ +
          costaUniformIntrinsicArticleResidual hHM α hαlt1.le (e n) (u n)) := by
  obtain ⟨C₀, ε₀, hC₀, hε₀, hStep1⟩ :=
    costaActualGTStep1_graph_norm_bound_by_intrinsic_residual_corrected
      hGTInterior hGTBoundary hHM α hαpos hαlt1
  obtain ⟨e₀, u₀, hunit₀, hε₀lim, hR₀⟩ :=
    costa_exists_unit_sequence_of_no_uniform_intrinsic_article_estimate
      hHM α hαlt1.le hno
  have hsmall : ∀ᶠ n in atTop, (e₀ n : ℝ) < ε₀ :=
    hε₀lim.eventually (Iio_mem_nhds hε₀)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hsmall
  let e : ℕ → CostaSmallParameter (costaUniformSequenceCutoff hHM) :=
    fun n => e₀ (N + n)
  let u : ∀ n, CostaUniformSequenceSource hHM α (e n) :=
    fun n => u₀ (N + n)
  have hshift : Tendsto (fun n : ℕ => N + n) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [Filter.eventually_ge_atTop b] with n hn
    omega
  have hunit : ∀ n, ‖u n‖ = 1 := by
    intro n
    exact hunit₀ (N + n)
  have hεlim : Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0) := by
    simpa [e, Function.comp_def] using hε₀lim.comp hshift
  have hR : Tendsto
      (fun n => costaUniformIntrinsicArticleResidual hHM α hαlt1.le
        (e n) (u n)) atTop (𝓝 0) := by
    simpa [e, u, Function.comp_def] using hR₀.comp hshift
  have hStep1' (n : ℕ) : ‖u n‖ ≤ C₀ *
      (‖(u n).val.val.1‖ +
        costaUniformIntrinsicArticleResidual hHM α hαlt1.le (e n) (u n)) := by
    apply hStep1 (e n)
    exact hN (N + n) (by omega)
  exact ⟨C₀, hC₀, e, u, hunit, hεlim, hR, hStep1'⟩


end SteklovLean.Costa
