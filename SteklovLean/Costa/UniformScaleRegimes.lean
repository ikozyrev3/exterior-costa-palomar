module

public import SteklovLean.Costa.PhysicalHoleHolderTarget

@[expose] public section

/-! Sequential scale trichotomy for actual points in the moving Costa hole. -/

noncomputable section

namespace SteklovLean.Costa

open Filter Topology

set_option maxHeartbeats 1200000

/-- Along a subsequence, any choice of points in the actual Costa hole falls
into one of the three geometric regimes from Step 2 of `prop:uniform`.

The reciprocal scale ratio in the last two branches is retained as a limit,
so a positive limit gives a bounded-hole-scale sequence and a zero limit gives
the intermediate scale. No point is assumed to maximize or nearly maximize a
source field. -/
theorem costa_actual_hole_point_scale_trichotomy
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hεlim : Tendsto ε atTop (𝓝 0))
    (hεscale : ∀ n, ε n < costaArticleScaleRadius hHM)
    (p : ∀ n, CostaPhysicalHoleCarrier (ε n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => ε (φ n)) atTop (𝓝 0) ∧
      ((∃ thetaLimit : ℝ, 0 < thetaLimit ∧
          Tendsto (fun n => costaPhysicalHoleWeight hHM (ε (φ n)) (p (φ n)))
            atTop (𝓝 thetaLimit)) ∨
        ((Tendsto (fun n => costaPhysicalHoleWeight hHM (ε (φ n)) (p (φ n)))
            atTop (𝓝 0) ∧
          ∃ r : ℝ, 0 < r ∧
            Tendsto (fun n => ε (φ n) /
              costaPhysicalHoleWeight hHM (ε (φ n)) (p (φ n))) atTop (𝓝 r)) ∨
        (Tendsto (fun n => costaPhysicalHoleWeight hHM (ε (φ n)) (p (φ n)))
            atTop (𝓝 0) ∧
          Tendsto (fun n => ε (φ n) /
            costaPhysicalHoleWeight hHM (ε (φ n)) (p (φ n))) atTop (𝓝 0)))) := by
  let θ : ℕ → ℝ := fun n => costaPhysicalHoleWeight hHM (ε n) (p n)
  have hθpos (n : ℕ) : 0 < θ n :=
    costaPhysicalHoleWeight_pos hHM (ε n) (hε n) (p n)
  have hθupper (n : ℕ) : θ n ≤ 3 * costaArticleScaleRadius hHM :=
    costaPhysicalHoleWeight_upper_bound hHM (ε n) (p n)
  have hθmem (n : ℕ) : θ n ∈ Set.Icc (0 : ℝ) (3 * costaArticleScaleRadius hHM) :=
    ⟨(hθpos n).le, hθupper n⟩
  have hθfreq : ∃ᶠ n in atTop,
      θ n ∈ Set.Icc (0 : ℝ) (3 * costaArticleScaleRadius hHM) :=
    (Filter.Eventually.of_forall hθmem).frequently
  obtain ⟨thetaLimit, hThetaLimitMem, κ, hκmono, hθκ⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ)
      (3 * costaArticleScaleRadius hHM))).tendsto_subseq' hθfreq
  have hεlimκ : Tendsto (fun n => ε (κ n)) atTop (𝓝 0) :=
    hεlim.comp hκmono.tendsto_atTop
  by_cases hThetaLimitPos : 0 < thetaLimit
  · refine ⟨κ, hκmono, hεlimκ, Or.inl ⟨thetaLimit, hThetaLimitPos, ?_⟩⟩
    simpa [θ, Function.comp_def] using hθκ
  · have hThetaLimitZero : thetaLimit = 0 :=
      le_antisymm (not_lt.mp hThetaLimitPos) hThetaLimitMem.1
    let r : ℕ → ℝ := fun n => ε (κ n) / θ (κ n)
    have hrpos (n : ℕ) : 0 < r n := div_pos (hε (κ n)) (hθpos (κ n))
    have hrle (n : ℕ) : r n ≤ 1 :=
      div_le_one_of_le₀
        (costaPhysicalHoleWeight_lower_bound hHM (ε (κ n)) (hεscale (κ n)) (p (κ n)))
        (hθpos (κ n)).le
    have hrmem (n : ℕ) : r n ∈ Set.Icc (0 : ℝ) 1 := ⟨(hrpos n).le, hrle n⟩
    have hrfreq : ∃ᶠ n in atTop, r n ∈ Set.Icc (0 : ℝ) 1 :=
      (Filter.Eventually.of_forall hrmem).frequently
    obtain ⟨rLimit, hrLimitMem, ψ, hψmono, hrψ⟩ :=
      (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).tendsto_subseq' hrfreq
    let φ : ℕ → ℕ := κ ∘ ψ
    have hφmono : StrictMono φ := hκmono.comp hψmono
    have hεlimφ : Tendsto (fun n => ε (φ n)) atTop (𝓝 0) :=
      hεlim.comp hφmono.tendsto_atTop
    have hθlimφ : Tendsto (fun n => θ (φ n)) atTop (𝓝 0) := by
      simpa [φ, Function.comp_def, θ, hThetaLimitZero] using hθκ.comp hψmono.tendsto_atTop
    have hrlimφ : Tendsto (fun n => ε (φ n) / θ (φ n)) atTop (𝓝 rLimit) := by
      simpa [φ, Function.comp_def, r] using hrψ
    by_cases hrLimitPos : 0 < rLimit
    · refine ⟨φ, hφmono, hεlimφ, Or.inr (Or.inl ⟨hθlimφ, rLimit, hrLimitPos, ?_⟩)⟩
      simpa [θ] using hrlimφ
    · have hrLimitZero : rLimit = 0 := le_antisymm (not_lt.mp hrLimitPos) hrLimitMem.1
      refine ⟨φ, hφmono, hεlimφ, Or.inr (Or.inr ⟨hθlimφ, ?_⟩)⟩
      simpa [θ, hrLimitZero] using hrlimφ


/-- The three asymptotic alternatives in Step 2, for any positive scale and
any positive weight sequence. -/
def costaActualHoleWeightScaleRegime (ε θ : ℕ → ℝ) : Prop :=
  (∃ thetaLimit : ℝ, 0 < thetaLimit ∧
    Tendsto θ atTop (𝓝 thetaLimit)) ∨
  ((Tendsto θ atTop (𝓝 0) ∧
    ∃ r : ℝ, 0 < r ∧ Tendsto (fun n => ε n / θ n) atTop (𝓝 r)) ∨
   (Tendsto θ atTop (𝓝 0) ∧
    Tendsto (fun n => ε n / θ n) atTop (𝓝 0)))


end SteklovLean.Costa
