module

public import SteklovLean.Costa.PositiveWeightGlobalJacobiLimit
public import SteklovLean.Costa.PositiveWeightSaddlePoissonSource
public import SteklovLean.Costa.PuncturedCompactJacobiClassification

@[expose] public section

/-! The actual positive-weight branch contradicts Costa nondegeneracy once
the punctured candidate is identified with its exact mean-zero Poisson solve. -/
noncomputable section
namespace SteklovLean.Costa

open Filter InnerProductSpace Laplacian
open scoped NNReal Topology Manifold ContDiff

attribute [local instance] weightedRobinSourceNormedAddCommGroup
  weightedRobinSourceNormedSpace weightedRobinSourceCompleteSpace

set_option maxHeartbeats 6000000

/-- The actual positive-weight sequence selected from a failed article
estimate has a canonical compact C² extension once its actual Holder Jacobi
residuals decay. The residual targets and their exact readback are constructed
by the same diagonal argument, not postulated as an equation for the limit. -/
theorem costa_positive_weight_article_sequence_has_compact_C2_global_limit
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (hαpos : 0 < (α : ℝ)) (hα : α ≤ 1)
    (R : ∀ e : CostaSmallParameter (costaUniformSequenceCutoff hHM),
      CostaUniformSequenceSource hHM α e → ℝ)
    (e : ℕ → CostaSmallParameter (costaUniformSequenceCutoff hHM))
    (u : ∀ n, CostaUniformSequenceSource hHM α (e n))
    (hunit : ∀ n, ‖u n‖ = 1)
    (hεlim : Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0))
    (q : ∀ n, CostaPhysicalHoleCarrier (e n : ℝ))
    (thetaLimit : ℝ) (htheta : 0 < thetaLimit)
    (hweight : Tendsto (fun n => costaPhysicalHoleWeight hHM
      (e n : ℝ) (q n)) atTop (𝓝 thetaLimit))
    (a : ℝ) (ha : 0 < a)
    (hsource : ∀ᶠ n in atTop,
      a ≤ ‖(u n).val.val.1 (q n)‖)
    (hJacobiBound : ∀ n,
      ‖costaWeightedHoleJacobi hHM (e n : ℝ) (e n).property.1
        ((costaUniformSequenceParameter_lt_boundaryRadius hHM (e n)).trans_le
          (costaWeightedHoleBoundaryRadius_le_value hHM)) α hα (u n).val‖ ≤
        R (e n) (u n))
    (hresidual : Tendsto
      (fun n => R (e n) (u n))
      atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, ∃ hε : ∀ n, 0 < ε n,
    ∃ source : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α,
      Tendsto ε atTop (𝓝 0) ∧
      (∀ n, ‖source n‖ ≤ 1) ∧
      (∀ n, source n ∈ costaPhysicalHoleArticleWeightedSource hHM
        (ε n) (hε n) α) ∧
      ∃ D : CostaActualSaddleAwayDiagonalData hHM α ε hε source,
      ∃ anchor : ℂ,
        anchor ∈ costaSaddleAwayLiftDomain ∧
        0 < ‖costaActualSaddleAwayLimitValue D anchor‖ ∧
        (∀ z, z ∈ costaSaddleAwayLiftDomain →
          laplacian (costaActualSaddleAwayLimitValue D) z +
            costaCompactifiedPotential (costaTorusProjection z) *
              costaActualSaddleAwayLimitValue D z = 0) ∧
        (∀ e q, costaActualSaddleAwayLimitValueOnTorus D
            (costaArticleFullTorusAction e q) =
          costaArticleCharacter e * costaActualSaddleAwayLimitValueOnTorus D q) ∧
        ∃ v : costaCompactC2ScalarDomain,
          costaSaddleZeroExtension (costaActualSaddleAwayLimitValueOnTorus D) =
            v.val := by
  obtain ⟨ε, hε, source, hεlim', hsourceNorm, hequiv,
      D, anchor, hanchor, hnonzero, hjacobi, harticle, _hC2,
      hresidualTargets⟩ :=
    costa_positive_weight_article_sequence_has_global_nonzero_equivariant_jacobi_limit
      hHM α hαpos hα R e u hunit hεlim q thetaLimit htheta hweight a ha hsource
      hJacobiBound hresidual
  obtain ⟨jacobiTarget, hjacobiNorm, hjacobiRead⟩ := hresidualTargets
  have hcompact := costaPositiveWeightGlobalLimit_has_compact_C2_extension_of_target_decay
    hHM α ε hε source hsourceNorm hequiv D jacobiTarget hjacobiNorm hjacobiRead
  exact ⟨ε, hε, source, hεlim', hsourceNorm, hequiv, D, anchor, hanchor,
    hnonzero, hjacobi, harticle, hcompact⟩


/-- A positive-weight failed-uniform-estimate sequence cannot exist when the
article's actual equivariant Costa Jacobi kernel is zero. The global diagonal
limit is first extended through the saddle by its exact Poisson comparison;
the resulting nonzero compact C² Jacobi field contradicts the premise
`CostaNoEquivariantKernel`. -/
theorem costa_positive_weight_article_sequence_contradicts_nayatani
    (hN : CostaNoEquivariantKernel)
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (hαpos : 0 < (α : ℝ)) (hα : α ≤ 1)
    (R : ∀ e : CostaSmallParameter (costaUniformSequenceCutoff hHM),
      CostaUniformSequenceSource hHM α e → ℝ)
    (e : ℕ → CostaSmallParameter (costaUniformSequenceCutoff hHM))
    (u : ∀ n, CostaUniformSequenceSource hHM α (e n))
    (hunit : ∀ n, ‖u n‖ = 1)
    (hεlim : Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0))
    (q : ∀ n, CostaPhysicalHoleCarrier (e n : ℝ))
    (thetaLimit : ℝ) (htheta : 0 < thetaLimit)
    (hweight : Tendsto (fun n => costaPhysicalHoleWeight hHM
      (e n : ℝ) (q n)) atTop (𝓝 thetaLimit))
    (a : ℝ) (ha : 0 < a)
    (hsource : ∀ᶠ n in atTop,
      a ≤ ‖(u n).val.val.1 (q n)‖)
    (hJacobiBound : ∀ n,
      ‖costaWeightedHoleJacobi hHM (e n : ℝ) (e n).property.1
        ((costaUniformSequenceParameter_lt_boundaryRadius hHM (e n)).trans_le
          (costaWeightedHoleBoundaryRadius_le_value hHM)) α hα (u n).val‖ ≤
        R (e n) (u n))
    (hresidual : Tendsto
      (fun n => R (e n) (u n))
      atTop (𝓝 0)) :
    False := by
  obtain ⟨ε, hε, source, hεlim', hsourceNorm, hequiv,
      D, anchor, hanchor, hnonzero, hjacobi, harticle, hcompact⟩ :=
    costa_positive_weight_article_sequence_has_compact_C2_global_limit
      hHM α hαpos hα R e u hunit hεlim q thetaLimit htheta hweight a ha hsource
      hJacobiBound hresidual
  let torusValue : CostaParameterTorus → ℝ :=
    costaActualSaddleAwayLimitValueOnTorus D
  obtain ⟨v, hcompactEq⟩ := hcompact
  have hC2 := hcompactEq ▸ v.property
  have hEquiv : ∀ e : costaArticleSymmetryGroup, ∀ q,
      q ≠ costaTorusProjection omega →
        torusValue (costaArticleFullTorusAction e q) =
          costaArticleCharacter e * torusValue q := by
    intro e q _
    exact harticle e q
  have hJacobi : ∀ q : CostaParameterTorus,
      q ≠ costaTorusProjection omega →
        laplacian (costaSaddleZeroExtension torusValue ∘ costaTorusProjection)
            (Quotient.out q) +
          costaCompactifiedPotential q * costaSaddleZeroExtension torusValue q = 0 := by
    intro q hq
    let z : ℂ := Quotient.out q
    have hzproj : costaTorusProjection z = q := Quotient.out_eq q
    have hzprojAway : costaTorusProjection z ≠ costaTorusProjection omega := by
      rw [hzproj]
      exact hq
    have hz : z ∈ costaSaddleAwayLiftDomain := by
      change costaTorusProjection z ≠ costaTorusProjection omega
      rw [hzproj]
      exact hq
    have hreading : (costaSaddleZeroExtension torusValue ∘ costaTorusProjection) =ᶠ[𝓝 z]
        costaActualSaddleAwayLimitValue D := by
      filter_upwards [costaSaddleAwayLiftDomain_isOpen.mem_nhds hz] with w hw
      change costaTorusProjection w ≠ costaTorusProjection omega at hw
      change costaSaddleZeroExtension torusValue (costaTorusProjection w) =
        costaActualSaddleAwayLimitValue D w
      calc
        costaSaddleZeroExtension torusValue (costaTorusProjection w) =
            torusValue (costaTorusProjection w) := by
              simp [costaSaddleZeroExtension, torusValue, hw]
        _ = costaActualSaddleAwayLimitValue D w :=
          costaActualSaddleAwayLimitValueOnTorus_lift D w
    have hlap := (laplacian_congr_nhds hreading).eq_of_nhds
    have hvalue : costaSaddleZeroExtension torusValue (costaTorusProjection z) =
        costaActualSaddleAwayLimitValue D z := by
      calc
        costaSaddleZeroExtension torusValue (costaTorusProjection z) =
            torusValue (costaTorusProjection z) := by
              simp [costaSaddleZeroExtension, hzprojAway]
        _ = costaActualSaddleAwayLimitValue D z :=
          costaActualSaddleAwayLimitValueOnTorus_lift D z
    calc
      laplacian (costaSaddleZeroExtension torusValue ∘ costaTorusProjection) z +
          costaCompactifiedPotential q * costaSaddleZeroExtension torusValue q =
        laplacian (costaActualSaddleAwayLimitValue D) z +
          costaCompactifiedPotential (costaTorusProjection z) *
            costaActualSaddleAwayLimitValue D z := by
              rw [hlap, ← hzproj, hvalue]
      _ = 0 := hjacobi z hz
  have hzero := costaSaddleZeroExtension_eq_zero_of_punctured_jacobi_and_C2
    hN torusValue hC2 hEquiv hJacobi
  have hanchorRegular : costaTorusProjection anchor ≠ costaTorusProjection omega := by
    change anchor ∈ costaSaddleAwayLiftDomain at hanchor
    exact hanchor
  have hanchorValue : costaActualSaddleAwayLimitValue D anchor =
      costaSaddleZeroExtension torusValue (costaTorusProjection anchor) := by
    calc
      costaActualSaddleAwayLimitValue D anchor =
          torusValue (costaTorusProjection anchor) :=
        (costaActualSaddleAwayLimitValueOnTorus_lift D anchor).symm
      _ = costaSaddleZeroExtension torusValue (costaTorusProjection anchor) := by
        simp [costaSaddleZeroExtension, hanchorRegular]
  have hvalue : costaActualSaddleAwayLimitValue D anchor = 0 := by
    rw [hanchorValue]
    exact congrFun hzero (costaTorusProjection anchor)
  rw [hvalue, norm_zero] at hnonzero
  exact (lt_irrefl 0) hnonzero


end SteklovLean.Costa
