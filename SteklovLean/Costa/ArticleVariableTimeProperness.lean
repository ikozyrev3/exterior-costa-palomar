module

public import SteklovLean.Costa.ArticleCutoffFlowHomeomorph

@[expose] public section

/-! A bounded variable-time perturbation of a proper position map remains
proper. Applied to the article's actual Costa flow, this proves properness of
the deformed position whenever the source time function is bounded. -/
noncomputable section
namespace SteklovLean.Costa

open Set
open scoped Topology ContDiff

/-- A map at uniformly bounded distance from a proper map into a proper metric
space is proper. The proof controls each compact preimage by a compact
preimage of a sufficiently large closed ball. -/
theorem isProperMap_of_uniform_distance_from_proper
    {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y] [ProperSpace Y]
    [T2Space Y] [CompactlyCoherentSpace Y]
    {f g : X → Y} (hf : IsProperMap f) (hg : Continuous g)
    (M : ℝ)
    (hdist : ∀ x, dist (g x) (f x) ≤ M) :
    IsProperMap g := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hg, ?_⟩
  intro K hK
  obtain ⟨r, hr⟩ := hK.isBounded.exists_norm_le
  let R := r + M
  have hpre : IsCompact (f ⁻¹' Metric.closedBall (0 : Y) R) :=
    hf.isCompact_preimage (isCompact_closedBall _ _)
  have hclosed : IsClosed (g ⁻¹' K) := hK.isClosed.preimage hg
  apply hpre.of_isClosed_subset hclosed
  intro x hx
  have hxK : g x ∈ K := hx
  have hdist' : dist (f x) (g x) ≤ M := by
    simpa only [dist_comm] using hdist x
  have hfx : dist (f x) 0 ≤ R := by
    calc
      dist (f x) 0 ≤ dist (f x) (g x) + dist (g x) 0 := dist_triangle _ _ _
      _ ≤ M + r := add_le_add hdist' (by simpa [dist_zero_right] using hr _ hxK)
      _ = R := by dsimp [R]; simp [add_comm]
  exact Metric.mem_closedBall.mpr hfx

/-- The article's actual variable-time cutoff-flow image is proper when the
initial position is proper and the time choices are uniformly bounded. The
flow displacement estimate supplies the required uniform-distance bound. -/
theorem costaArticleCutoffFlowAmbientMap_isProper_of_bounded_time
    {X : Type*} [TopologicalSpace X]
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension)
    (initial : X → CostaAmbient) (time : X → ℝ)
    (hinitial : Continuous initial) (htime : Continuous time)
    (hproper : IsProperMap initial)
    (T : ℝ)
    (htimeBound : ∀ x, |time x| ≤ T) :
    IsProperMap (fun x => costaArticleCutoffFlowAmbientMap
      ρ R hρ hgap normalExtension hF (time x) (initial x)) := by
  let F : X → CostaAmbient := fun x =>
    costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF (time x) (initial x)
  have hFcontinuous : Continuous F := by
    exact costaArticleCutoffFlowAmbientMap_continuous_variable_time
      ρ R hρ hgap normalExtension hF initial time hinitial htime
  obtain ⟨B, hB, hdist⟩ := costaArticleCutoffFlowAmbientMap_time_distance_bound
    ρ R hρ hgap normalExtension hF
  have hBnonneg : 0 ≤ B := le_trans (by norm_num : (0 : ℝ) ≤ 1) hB
  have hmove (x : X) : dist (F x) (initial x) ≤ B * T := by
    have hzero : costaArticleCutoffFlowAmbientMap
        ρ R hρ hgap normalExtension hF 0 (initial x) = initial x := by
      by_cases hx : initial x = 0
      · simp [costaArticleCutoffFlowAmbientMap, hx]
      · simp [costaArticleCutoffFlowAmbientMap, hx,
          costaArticleCutoffFlow_zero]
    calc
      dist (F x) (initial x) = dist (F x)
          (costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
            0 (initial x)) := by rw [hzero]
      _ ≤ B * |time x - 0| := hdist (initial x) (time x) 0
      _ = B * |time x| := by simp
      _ ≤ B * T := mul_le_mul_of_nonneg_left (htimeBound x) hBnonneg
  exact isProperMap_of_uniform_distance_from_proper hproper hFcontinuous
    (B * T) hmove

end SteklovLean.Costa
