module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Tactic

@[expose] public section

/-! Hausdorff measure comparison for parametrizations with controlled
pairwise distance distortion. -/
noncomputable section
namespace SteklovLean.Costa
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

/-- A distance comparison through an injective parametrization bounds
Hausdorff measure of the image. -/
theorem indexHausdorff_image_le_of_dist {A B C : Type*}
    [MetricSpace A] [MetricSpace B] [MetricSpace C] [Nonempty A]
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace C] [BorelSpace C]
    (f : A → C) (g : A → B) (hg : Function.Injective g)
    (K : ℝ≥0) (hd : ∀ x y, dist (f x) (f y) ≤ K * dist (g x) (g y))
    {d : ℝ} (hd0 : 0 ≤ d) (s : Set A) :
    (Measure.hausdorffMeasure d) (f '' s) ≤
      (K : ℝ≥0∞)^d * (Measure.hausdorffMeasure d) (g '' s) := by
  let h : B → C := f ∘ Function.invFun g
  have hh (x : A) : h (g x) = f x := congrArg f (Function.leftInverse_invFun hg x)
  have hl : LipschitzOnWith K h (Set.range g) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro x ⟨a, rfl⟩ y ⟨b, rfl⟩
    simpa only [hh] using hd a b
  have he : h '' (g '' s) = f '' s := by
    rw [Set.image_image]
    exact Set.image_congr (fun x _ ↦ hh x)
  rw [← he]
  exact (hl.mono (Set.image_subset_range _ _)).hausdorffMeasure_image_le hd0

/-- Two-sided distortion gives two-sided Hausdorff measure bounds. -/
theorem indexHausdorff_image_bounds {A B C : Type*}
    [MetricSpace A] [MetricSpace B] [MetricSpace C] [Nonempty A]
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace C] [BorelSpace C]
    (f : A → C) (g : A → B) (hg : Function.Injective g)
    (K L : ℝ≥0) (hL : 0 < L)
    (hlo : ∀ x y, (L : ℝ) * dist (g x) (g y) ≤ dist (f x) (f y))
    (hhi : ∀ x y, dist (f x) (f y) ≤ (K : ℝ) * dist (g x) (g y))
    {d : ℝ} (hd : 0 ≤ d) (s : Set A) :
    (L : ℝ≥0∞)^d * (Measure.hausdorffMeasure d) (g '' s) ≤
        (Measure.hausdorffMeasure d) (f '' s) ∧
      (Measure.hausdorffMeasure d) (f '' s) ≤
        (K : ℝ≥0∞)^d * (Measure.hausdorffMeasure d) (g '' s) := by
  have hf : Function.Injective f := by
    intro x y h
    apply hg
    have hh := hlo x y
    rw [h, dist_self] at hh
    have : dist (g x) (g y) = 0 := by
      have hp : 0 < (L : ℝ) := hL
      nlinarith [dist_nonneg (x := g x) (y := g y)]
    exact dist_eq_zero.mp this
  have hh (x y : A) : dist (g x) (g y) ≤ (↑(L⁻¹) : ℝ) * dist (f x) (f y) := by
    rw [NNReal.coe_inv]
    exact (le_inv_mul_iff₀ (show 0 < (L : ℝ) from hL)).mpr (by simpa [mul_comm] using hlo x y)
  have hb := indexHausdorff_image_le_of_dist g f hf L⁻¹ hh hd s
  have hn : (L : ℝ≥0∞)^d ≠ 0 := by positivity
  have ht : (L : ℝ≥0∞)^d ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hd (by simp)
  rw [ENNReal.coe_inv (ne_of_gt hL), ENNReal.inv_rpow] at hb
  constructor
  · exact (ENNReal.mul_le_iff_le_inv hn ht).mpr hb
  · exact indexHausdorff_image_le_of_dist f g hg K hhi hd s

/-- Additive relative distance errors give multiplicative Hausdorff
bounds when the reference parametrization has a positive lower bound. -/
theorem indexHausdorff_image_bounds_approx {A B C : Type*}
    [MetricSpace A] [MetricSpace B] [MetricSpace C] [Nonempty A]
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace C] [BorelSpace C]
    (f : A → C) (g : A → B) (hg : Function.Injective g)
    (m δ : ℝ≥0) (hm : δ < m)
    (hmin : ∀ x y, (m : ℝ) * dist x y ≤ dist (g x) (g y))
    (herr : ∀ x y, |dist (f x) (f y) - dist (g x) (g y)| ≤ (δ : ℝ) * dist x y)
    {d : ℝ} (hd : 0 ≤ d) (s : Set A) :
    ((1 - δ / m : ℝ≥0) : ℝ≥0∞)^d * (Measure.hausdorffMeasure d) (g '' s) ≤
        (Measure.hausdorffMeasure d) (f '' s) ∧
      (Measure.hausdorffMeasure d) (f '' s) ≤
        ((1 + δ / m : ℝ≥0) : ℝ≥0∞)^d * (Measure.hausdorffMeasure d) (g '' s) := by
  have hm0 : 0 < m := lt_of_le_of_lt (bot_le : 0 ≤ δ) hm
  have hr : δ / m < 1 := (div_lt_one hm0).mpr hm
  have hL : 0 < 1 - δ / m := tsub_pos_of_lt hr
  apply indexHausdorff_image_bounds f g hg (1 + δ / m) (1 - δ / m) hL
    (d := d) (hd := hd) (s := s)
  · intro x y
    have h1 := (abs_le.mp (herr x y)).1
    have h2 := hmin x y
    have h3 : (δ : ℝ) / m * dist (g x) (g y) ≥ (δ : ℝ) * dist x y := by
      have h := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (δ : ℝ) / m by positivity)
      have he : (δ : ℝ) / m * (m : ℝ) = δ := div_mul_cancel₀ _ (by exact_mod_cast hm0.ne')
      rwa [← mul_assoc, he] at h
    rw [NNReal.coe_sub hr.le, NNReal.coe_one, NNReal.coe_div]
    linarith
  · intro x y
    have h1 := (abs_le.mp (herr x y)).2
    have h2 := hmin x y
    have h3 : (δ : ℝ) / m * dist (g x) (g y) ≥ (δ : ℝ) * dist x y := by
      have h := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (δ : ℝ) / m by positivity)
      have he : (δ : ℝ) / m * (m : ℝ) = δ := div_mul_cancel₀ _ (by exact_mod_cast hm0.ne')
      rwa [← mul_assoc, he] at h
    rw [NNReal.coe_add, NNReal.coe_one, NNReal.coe_div]
    linarith


/-- The same estimates hold for the Euclidean normalization of
Hausdorff measure. -/
theorem indexEuclideanHausdorff_image_bounds_approx {A B C : Type*}
    [MetricSpace A] [Nonempty A] [NormedAddCommGroup B]
    [InnerProductSpace ℝ B] [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace C] [BorelSpace C]
    (f : A → C) (g : A → B) (hg : Function.Injective g)
    (m δ : ℝ≥0) (hm : δ < m)
    (hmin : ∀ x y, (m : ℝ) * dist x y ≤ dist (g x) (g y))
    (herr : ∀ x y, |dist (f x) (f y) - dist (g x) (g y)| ≤ (δ : ℝ) * dist x y)
    (d : ℕ) (s : Set A) :
    ((1 - δ / m : ℝ≥0) : ℝ≥0∞)^(d : ℝ) * (Measure.euclideanHausdorffMeasure d) (g '' s) ≤
        (Measure.euclideanHausdorffMeasure d) (f '' s) ∧
      (Measure.euclideanHausdorffMeasure d) (f '' s) ≤
        ((1 + δ / m : ℝ≥0) : ℝ≥0∞)^(d : ℝ) * (Measure.euclideanHausdorffMeasure d) (g '' s) := by
  have h := indexHausdorff_image_bounds_approx f g hg m δ hm hmin herr (d := (d : ℝ))
    (by positivity) s
  simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply,
    ENNReal.smul_def, smul_eq_mul]
  constructor
  · calc
      _ = (volume.addHaarScalarFactor (Measure.hausdorffMeasure (d : ℝ)) : ℝ≥0∞) *
          (((1 - δ / m : ℝ≥0) : ℝ≥0∞)^(d : ℝ) * (Measure.hausdorffMeasure (d : ℝ)) (g '' s)) := by ac_rfl
      _ ≤ _ := by gcongr; exact h.1
  · calc
      _ ≤ (volume.addHaarScalarFactor (Measure.hausdorffMeasure (d : ℝ)) : ℝ≥0∞) *
          (((1 + δ / m : ℝ≥0) : ℝ≥0∞)^(d : ℝ) * (Measure.hausdorffMeasure (d : ℝ)) (g '' s)) :=
            by gcongr; exact h.2
      _ = _ := by ac_rfl

/-- On a convex coordinate patch, a bound on the derivative difference
controls Hausdorff area relative to the tangent map. -/
theorem indexEuclideanHausdorff_image_derivative_bound {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [InnerProductSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
    (f : A → B) (L : A →L[ℝ] B) (s : Set A) (hs : Convex ℝ s)
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x) (m δ : ℝ≥0) (hm : δ < m)
    (hL : ∀ x : A, (m : ℝ) * ‖x‖ ≤ ‖L x‖)
    (hD : ∀ x ∈ s, ‖fderiv ℝ f x - L‖ ≤ δ) (t : Set s) (d : ℕ) :
    ((1 - δ / m : ℝ≥0) : ℝ≥0∞)^(d : ℝ) *
        (Measure.euclideanHausdorffMeasure d) (L '' (Subtype.val '' t)) ≤
        (Measure.euclideanHausdorffMeasure d) (f '' (Subtype.val '' t)) ∧
      (Measure.euclideanHausdorffMeasure d) (f '' (Subtype.val '' t)) ≤
        ((1 + δ / m : ℝ≥0) : ℝ≥0∞)^(d : ℝ) *
          (Measure.euclideanHausdorffMeasure d) (L '' (Subtype.val '' t)) := by
  classical
  cases isEmpty_or_nonempty s with
  | inl hempty =>
    have ht : t = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun x ↦ isEmptyElim x)
    simp [ht]
  | inr hnonempty =>
    let _ := hnonempty
    let f' : s → B := fun x ↦ f x
    let g' : s → B := fun x ↦ L x
    have hpos : 0 < (m : ℝ) := by exact_mod_cast (lt_of_le_of_lt (bot_le : 0 ≤ δ) hm)
    have hmin (x y : s) : (m : ℝ) * dist x y ≤ dist (g' x) (g' y) := by
      simpa only [Subtype.dist_eq, dist_eq_norm, g', ← map_sub] using hL (x.val - y.val)
    have hg : Function.Injective g' := by
      intro x y he
      have hh := hmin x y
      rw [he, dist_self] at hh
      exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := x) (y := y)])
    have herr (x y : s) :
        |dist (f' x) (f' y) - dist (g' x) (g' y)| ≤ (δ : ℝ) * dist x y := by
      have hh := hs.norm_image_sub_le_of_norm_fderiv_le' hf hD y.property x.property
      have ha := abs_norm_sub_norm_le (f x - f y) (L (x.val - y.val))
      simpa only [f', g', Subtype.dist_eq, dist_eq_norm, ← map_sub] using ha.trans hh
    have hh := indexEuclideanHausdorff_image_bounds_approx f' g' hg m δ hm hmin herr d t
    simpa only [f', g', Set.image_image] using hh

/-- A continuously differentiable immersion admits arbitrarily accurate
linear area bounds on a sufficiently small ball about each point. -/
theorem indexEuclideanHausdorff_image_local {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [InnerProductSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
    (f : A → B) (z : A) (hf : ContDiffAt ℝ 1 f z)
    (m δ : ℝ≥0) (hδ : 0 < δ) (hm : δ < m)
    (hL : ∀ x : A, (m : ℝ) * ‖x‖ ≤ ‖fderiv ℝ f z x‖) :
    ∃ r > 0, ∀ (t : Set A), t ⊆ Metric.ball z r → ∀ d : ℕ,
      ((1 - δ / m : ℝ≥0) : ℝ≥0∞)^(d : ℝ) *
        (Measure.euclideanHausdorffMeasure d) ((fderiv ℝ f z) '' t) ≤
        (Measure.euclideanHausdorffMeasure d) (f '' t) ∧
      (Measure.euclideanHausdorffMeasure d) (f '' t) ≤
        ((1 + δ / m : ℝ≥0) : ℝ≥0∞)^(d : ℝ) *
          (Measure.euclideanHausdorffMeasure d) ((fderiv ℝ f z) '' t) := by
  have hc : ContinuousAt (fderiv ℝ f) z := hf.continuousAt_fderiv (by norm_num)
  have he : ∀ᶠ x in 𝓝 z, ‖fderiv ℝ f x - fderiv ℝ f z‖ ≤ (δ : ℝ) := by
    have h : ContinuousAt (fun x ↦ ‖fderiv ℝ f x - fderiv ℝ f z‖) z :=
      (hc.sub continuousAt_const).norm
    exact (h.eventually_lt continuousAt_const (by simpa using (show (0 : ℝ) < δ from hδ))).mono (fun _ hx ↦ hx.le)
  have hd : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ f x :=
    (hf.eventually (by norm_num)).mono (fun _ hx ↦ hx.differentiableAt (by norm_num))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (he.and hd)
  refine ⟨r, hr, ?_⟩
  intro t ht d
  let t' : Set (Metric.ball z r) := Subtype.val ⁻¹' t
  have ht' : Subtype.val '' t' = t := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, t']
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, ht hx⟩, hx, rfl⟩
  have h := indexEuclideanHausdorff_image_derivative_bound f (fderiv ℝ f z)
    (Metric.ball z r) (convex_ball _ _) (fun x hx ↦ (hsub hx).2) m δ hm hL
    (fun x hx ↦ (hsub hx).1) t' d
  simpa only [ht'] using h

end SteklovLean.Costa
