module

public import SteklovLean.Costa.ActualGTHessianChartPullback

@[expose] public section

/-! Holder control for a bilinear field after composition with a varying
continuous-linear direction field. -/

noncomputable section
namespace SteklovLean.Costa

open scoped NNReal ContDiff
open Set

lemma costaCmlmFin2_sub_first
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) G)
    (x y z : E) :
    A ![x - y, z] = A ![x, z] - A ![y, z] := by
  have hvec (a : E) : (![a, z] : Fin 2 → E) =
      Function.update (![0, z] : Fin 2 → E) 0 a := by
    funext i
    fin_cases i <;> simp [Function.update_self, Function.update_of_ne]
  have h := A.toMultilinearMap.map_update_add (![0, z] : Fin 2 → E) 0 (x - y) y
  rw [← hvec ((x - y) + y), ← hvec (x - y), ← hvec y] at h
  have hs : (x - y) + y = x := by abel
  rw [hs] at h
  change A.toMultilinearMap (![x - y, z] : Fin 2 → E) = _
  change A.toMultilinearMap (![x, z] : Fin 2 → E) =
      A.toMultilinearMap (![x - y, z] : Fin 2 → E) +
        A.toMultilinearMap (![y, z] : Fin 2 → E) at h
  exact sub_eq_iff_eq_add.mpr h |>.symm

lemma costaCmlmFin2_sub_second
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) G)
    (x y z : E) :
    A ![x, y - z] = A ![x, y] - A ![x, z] := by
  have hvec (a : E) : (![x, a] : Fin 2 → E) =
      Function.update (![x, 0] : Fin 2 → E) 1 a := by
    funext i
    fin_cases i <;> simp [Function.update_self, Function.update_of_ne]
  have h := A.toMultilinearMap.map_update_add (![x, 0] : Fin 2 → E) 1 (y - z) z
  rw [← hvec ((y - z) + z), ← hvec (y - z), ← hvec z] at h
  have hs : (y - z) + z = y := by abel
  rw [hs] at h
  change A.toMultilinearMap (![x, y - z] : Fin 2 → E) = _
  change A.toMultilinearMap (![x, y] : Fin 2 → E) =
      A.toMultilinearMap (![x, y - z] : Fin 2 → E) +
        A.toMultilinearMap (![x, z] : Fin 2 → E) at h
  exact sub_eq_iff_eq_add.mpr h |>.symm

/-- Composing a Hölder continuous bilinear field with a bounded Hölder
continuous field of directions preserves its exponent. The estimate is
explicit in both direction bounds and both Hölder moduli. -/
theorem costa_holderOnWith_cmlm_fin2_compContinuousLinearMap
    {X E F G : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (s : Set X) (α K_A K_B M_A M_B : ℝ≥0)
    (A : X → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) G)
    (B : X → F →L[ℝ] E)
    (hA : HolderOnWith K_A α A s)
    (hB : LipschitzOnWith K_B B s)
    (hA_bound : ∀ p ∈ s, ‖A p‖ ≤ (M_A : ℝ))
    (hB_bound : ∀ p ∈ s, ‖B p‖ ≤ (M_B : ℝ))
    (hdiam : ∀ p ∈ s, ∀ q ∈ s, edist p q ≤ 1)
    (hα : α ≤ 1) :
    HolderOnWith
      (Real.toNNReal
        (((K_A : ℝ) * (M_B : ℝ) ^ 2 +
          (M_A : ℝ) * 2 * (K_B : ℝ) * (M_B : ℝ))))
      α (fun p => (A p).compContinuousLinearMap (fun _ => B p)) s := by
  let C : ℝ := (K_A : ℝ) * (M_B : ℝ) ^ 2 +
    (M_A : ℝ) * 2 * (K_B : ℝ) * (M_B : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hBα : HolderOnWith K_B α B s := by
    simpa using hB.holderOnWith.of_le hdiam hα
  intro p hp q hq
  let d : ℝ := dist p q
  let r : ℝ := d ^ (α : ℝ)
  have hd : 0 ≤ d := by dsimp [d]; exact dist_nonneg
  have hr : 0 ≤ r := by dsimp [r]; exact Real.rpow_nonneg hd _
  have hAd : ‖A p - A q‖ ≤ (K_A : ℝ) * r := by
    have h := hA.dist_le hp hq
    simpa [d, r, dist_eq_norm] using h
  have hBd : ‖B p - B q‖ ≤ (K_B : ℝ) * r := by
    have h := hBα.dist_le hp hq
    simpa [d, r, dist_eq_norm] using h
  have hBp := hB_bound p hp
  have hBq := hB_bound q hq
  have hterms (m : Fin 2 → F) :
      ‖((A p).compContinuousLinearMap (fun _ => B p) -
          (A q).compContinuousLinearMap (fun _ => B q)) m‖ ≤
        C * r * (‖m 0‖ * ‖m 1‖) := by
    let m₀ := m 0
    let m₁ := m 1
    let bp₀ := B p m₀
    let bp₁ := B p m₁
    let bq₀ := B q m₀
    let bq₁ := B q m₁
    have hbp₀ : ‖bp₀‖ ≤ (M_B : ℝ) * ‖m₀‖ := by
      dsimp [bp₀, m₀]
      calc
        ‖B p (m 0)‖ ≤ ‖B p‖ * ‖m 0‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M_B : ℝ) * ‖m 0‖ := mul_le_mul_of_nonneg_right hBp (norm_nonneg _)
    have hbp₁ : ‖bp₁‖ ≤ (M_B : ℝ) * ‖m₁‖ := by
      dsimp [bp₁, m₁]
      calc
        ‖B p (m 1)‖ ≤ ‖B p‖ * ‖m 1‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M_B : ℝ) * ‖m 1‖ := mul_le_mul_of_nonneg_right hBp (norm_nonneg _)
    have hbq₀ : ‖bq₀‖ ≤ (M_B : ℝ) * ‖m₀‖ := by
      dsimp [bq₀, m₀]
      calc
        ‖B q (m 0)‖ ≤ ‖B q‖ * ‖m 0‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M_B : ℝ) * ‖m 0‖ := mul_le_mul_of_nonneg_right hBq (norm_nonneg _)
    have hdelta₀ : ‖bp₀ - bq₀‖ ≤ (K_B : ℝ) * r * ‖m₀‖ := by
      dsimp [bp₀, bq₀, m₀]
      calc
        ‖(B p - B q) (m 0)‖ ≤ ‖B p - B q‖ * ‖m 0‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((K_B : ℝ) * r) * ‖m 0‖ :=
          mul_le_mul_of_nonneg_right hBd (norm_nonneg _)
        _ = _ := by ring
    have hdelta₁ : ‖bp₁ - bq₁‖ ≤ (K_B : ℝ) * r * ‖m₁‖ := by
      dsimp [bp₁, bq₁, m₁]
      calc
        ‖(B p - B q) (m 1)‖ ≤ ‖B p - B q‖ * ‖m 1‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((K_B : ℝ) * r) * ‖m 1‖ :=
          mul_le_mul_of_nonneg_right hBd (norm_nonneg _)
        _ = _ := by ring
    have hdecomp :
        ((A p).compContinuousLinearMap (fun _ => B p) -
          (A q).compContinuousLinearMap (fun _ => B q)) m =
          (A p - A q) ![bp₀, bp₁] +
          (A q) ![bp₀ - bq₀, bp₁] +
            (A q) ![bq₀, bp₁ - bq₁] := by
      change (A p) (fun i => B p (m i)) - (A q) (fun i => B q (m i)) = _
      have hargp : (fun i : Fin 2 => B p (m i)) = ![bp₀, bp₁] := by
        funext i
        fin_cases i <;> rfl
      have hargq : (fun i : Fin 2 => B q (m i)) = ![bq₀, bq₁] := by
        funext i
        fin_cases i <;> rfl
      rw [hargp, hargq]
      change (A p) ![bp₀, bp₁] - (A q) ![bq₀, bq₁] = _
      have hfirst := costaCmlmFin2_sub_first (A q) bp₀ bq₀ bp₁
      have hsecond := costaCmlmFin2_sub_second (A q) bq₀ bp₁ bq₁
      calc
        _ = ((A p) ![bp₀, bp₁] - (A q) ![bp₀, bp₁]) +
            ((A q) ![bp₀, bp₁] - (A q) ![bq₀, bq₁]) := by abel
        _ = (A p - A q) ![bp₀, bp₁] +
            (A q) ![bp₀ - bq₀, bp₁] + (A q) ![bq₀, bp₁ - bq₁] := by
          rw [hfirst, hsecond]
          simp only [sub_apply]
          abel
    have hterm₁ :
        ‖(A p - A q) ![bp₀, bp₁]‖ ≤
          ((K_A : ℝ) * r) * ((M_B : ℝ) * ‖m₀‖) *
            ((M_B : ℝ) * ‖m₁‖) := by
      calc
        _ ≤ ‖A p - A q‖ * (‖bp₀‖ * ‖bp₁‖) := by
          simpa [Fin.prod_univ_two] using
            (ContinuousMultilinearMap.le_opNorm (A p - A q) ![bp₀, bp₁])
        _ ≤ ((K_A : ℝ) * r) *
            ((M_B : ℝ) * ‖m₀‖) * ((M_B : ℝ) * ‖m₁‖) := by
          have hprod := mul_le_mul hbp₀ hbp₁ (norm_nonneg _) (by positivity)
          calc
            ‖A p - A q‖ * (‖bp₀‖ * ‖bp₁‖) ≤
                ((K_A : ℝ) * r) * ((M_B : ℝ) * ‖m₀‖ * ((M_B : ℝ) * ‖m₁‖)) :=
              mul_le_mul hAd hprod (by positivity) (by positivity)
            _ = _ := by ring
    have hterm₂ :
        ‖(A q) ![bp₀ - bq₀, bp₁]‖ ≤
          (M_A : ℝ) * ((K_B : ℝ) * r * ‖m₀‖) *
            ((M_B : ℝ) * ‖m₁‖) := by
      calc
        _ ≤ ‖A q‖ * (‖bp₀ - bq₀‖ * ‖bp₁‖) := by
          simpa [Fin.prod_univ_two] using
            (ContinuousMultilinearMap.le_opNorm (A q) ![bp₀ - bq₀, bp₁])
        _ ≤ (M_A : ℝ) * ((K_B : ℝ) * r * ‖m₀‖) *
            ((M_B : ℝ) * ‖m₁‖) := by
          have hprod := mul_le_mul hdelta₀ hbp₁ (norm_nonneg _) (by positivity)
          calc
            ‖A q‖ * (‖bp₀ - bq₀‖ * ‖bp₁‖) ≤
                (M_A : ℝ) * ((K_B : ℝ) * r * ‖m₀‖ * ((M_B : ℝ) * ‖m₁‖)) :=
              mul_le_mul (hA_bound q hq) hprod (by positivity) (by positivity)
            _ = _ := by ring
    have hterm₃ :
        ‖(A q) ![bq₀, bp₁ - bq₁]‖ ≤
          (M_A : ℝ) * ((M_B : ℝ) * ‖m₀‖) *
            ((K_B : ℝ) * r * ‖m₁‖) := by
      calc
        _ ≤ ‖A q‖ * (‖bq₀‖ * ‖bp₁ - bq₁‖) := by
          simpa [Fin.prod_univ_two] using
            (ContinuousMultilinearMap.le_opNorm (A q) ![bq₀, bp₁ - bq₁])
        _ ≤ (M_A : ℝ) * ((M_B : ℝ) * ‖m₀‖) *
            ((K_B : ℝ) * r * ‖m₁‖) := by
          have hprod := mul_le_mul hbq₀ hdelta₁ (norm_nonneg _) (by positivity)
          calc
            ‖A q‖ * (‖bq₀‖ * ‖bp₁ - bq₁‖) ≤
                (M_A : ℝ) * ((M_B : ℝ) * ‖m₀‖ * ((K_B : ℝ) * r * ‖m₁‖)) :=
              mul_le_mul (hA_bound q hq) hprod (by positivity) (by positivity)
            _ = _ := by ring
    calc
      _ = ‖(A p - A q) ![bp₀, bp₁] +
            (A q) ![bp₀ - bq₀, bp₁] +
            (A q) ![bq₀, bp₁ - bq₁]‖ := by rw [hdecomp]
      _ ≤ ‖(A p - A q) ![bp₀, bp₁]‖ +
          ‖(A q) ![bp₀ - bq₀, bp₁]‖ +
          ‖(A q) ![bq₀, bp₁ - bq₁]‖ := by
        calc
          _ ≤ ‖(A p - A q) ![bp₀, bp₁] +
              (A q) ![bp₀ - bq₀, bp₁]‖ +
                ‖(A q) ![bq₀, bp₁ - bq₁]‖ := norm_add_le _ _
          _ ≤ _ := by gcongr; exact norm_add_le _ _
      _ ≤ ((K_A : ℝ) * r) * ((M_B : ℝ) * ‖m₀‖) *
            ((M_B : ℝ) * ‖m₁‖) +
          (M_A : ℝ) * ((K_B : ℝ) * r * ‖m₀‖) *
            ((M_B : ℝ) * ‖m₁‖) +
          (M_A : ℝ) * ((M_B : ℝ) * ‖m₀‖) *
            ((K_B : ℝ) * r * ‖m₁‖) := by
        exact add_le_add (add_le_add hterm₁ hterm₂) hterm₃
      _ = C * r * (‖m 0‖ * ‖m 1‖) := by
        dsimp [C, m₀, m₁]
        ring
  have hnorm :
      dist ((A p).compContinuousLinearMap (fun _ => B p))
          ((A q).compContinuousLinearMap (fun _ => B q)) ≤
        C * dist p q ^ (α : ℝ) := by
    rw [dist_eq_norm]
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro m
    simpa [C, r, d, Fin.prod_univ_two, mul_assoc] using hterms m
  have hK : 0 ≤ C := hC
  change edist ((A p).compContinuousLinearMap (fun _ => B p))
      ((A q).compContinuousLinearMap (fun _ => B q)) ≤
      (Real.toNNReal C : ENNReal) * edist p q ^ (α : ℝ)
  calc
    _ = ENNReal.ofReal (dist
        ((A p).compContinuousLinearMap (fun _ => B p))
        ((A q).compContinuousLinearMap (fun _ => B q))) := edist_dist _ _
    _ ≤ ENNReal.ofReal (C * dist p q ^ (α : ℝ)) :=
      ENNReal.ofReal_le_ofReal hnorm
    _ = (Real.toNNReal C : ENNReal) * edist p q ^ (α : ℝ) := by
      rw [edist_dist]
      rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_eq_coe_nnreal hK]
      congr 1
      · exact congrArg (fun z : ℝ≥0 => (z : ENNReal))
          (Real.toNNReal_of_nonneg hK).symm
      · exact (ENNReal.ofReal_rpow_of_nonneg (dist_nonneg : 0 ≤ dist p q)
          (NNReal.coe_nonneg α)).symm

/-- On an actual Costa GT chart, the flat Hessian's Holder modulus transfers
through the inverse chart differential to the unscaled bilinear factor in the
physical principal term. Multiplication by the article scale epsilon recovers
that term in the physical-Hessian identity. The flat Hessian supremum and
Holder bounds are explicit inputs, while the inverse-chart estimates retain
the actual article scale and geometric chart hypotheses. -/
local instance costaGTPlanePseudoEMetricSpace : PseudoEMetricSpace CostaGTPlane :=
  PseudoMetricSpace.toPseudoEMetricSpace

theorem costaActualGTWeightedSource_flat_hessian_inverse_pullback_holderOnWith
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (hα : α ≤ 1)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ) (t₀ ρ δ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8)
    (hδ : 0 < δ) (hρeq : ρ = 16 * δ) (hδsmall : δ ≤ 1 / 128)
    (hclosed : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε ≤ (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r ≤ c.graphFunction x))
    (hinterior : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε < (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r < c.graphFunction x))
    (hspeed : (1 / 2 : ℝ) ≤ ‖deriv γ t₀‖)
    (hspeedUpper : ‖deriv γ t₀‖ ≤ 2)
    (hsecond : ∀ t : ℝ, ‖deriv (deriv γ) t‖ ≤ 2)
    (s : Set CostaGTPlane) (hs : s ⊆ costaGTOuterHalfSquare)
    (hdiam : ∀ p ∈ s, ∀ q ∈ s, edist p q ≤ 1)
    (M_Hessian : ℝ≥0)
    (hA_bound : ∀ p ∈ s,
      ‖costaGTClosedSquareHessian
        (costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c) p‖ ≤
          (M_Hessian : ℝ))
    (K_H : ℝ≥0)
    (hH : HolderOnWith K_H α
      (costaGTClosedSquareHessian
        (costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c)) s) :
    let M_A : ℝ≥0 := M_Hessian
    let M_B : ℝ≥0 := Real.toNNReal (4 * Real.pi / (ε * ρ))
    let K_B : ℝ≥0 := Real.toNNReal (2048 * Real.pi / ε)
    ∃ B : CostaGTPlane → ℂ →L[ℝ] CostaGTPlane,
      (∀ p (hp : p ∈ costaGTOuterHalfSquare),
        B p = (costaGTPhysicalArticleMap_fderivEquiv
          ε hε ρ hρ hρle γ hγ t₀ c hspeed hsecond p hp).symm.toContinuousLinearMap) ∧
      HolderOnWith
        (Real.toNNReal
          ((K_H : ℝ) * (M_B : ℝ) ^ 2 +
            (M_A : ℝ) * 2 * (K_B : ℝ) * (M_B : ℝ)))
        α (fun p => ContinuousMultilinearMap.compContinuousLinearMap
          (costaGTClosedSquareHessian
            (costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c) p)
          (fun _ => B p)) s := by
  let ψ : CostaGTPlane → ℂ := costaGTPhysicalArticleMap γ t₀ ε ρ c
  let U : CostaGTPlane → ℝ :=
    costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c
  let jets : CostaGTClosedOneSidedJets U :=
    costaGTClosedOneSidedJets_of_contDiffOn U
      (costaActualGTWeightedSource_contDiffOn hHM ε hε α u γ t₀ ρ δ c
        hρ hδ hρeq hδsmall hclosed hinterior)
  let M_A : ℝ≥0 := M_Hessian
  let M_B : ℝ≥0 := Real.toNNReal (4 * Real.pi / (ε * ρ))
  let K_B : ℝ≥0 := Real.toNNReal (2048 * Real.pi / ε)
  have hM_B : 0 ≤ 4 * Real.pi / (ε * ρ) := by positivity
  have hA_bound' : ∀ p ∈ s, ‖costaGTClosedSquareHessian U p‖ ≤ (M_A : ℝ) := by
    intro p hp
    simpa [U, M_A] using hA_bound p hp
  obtain ⟨B, hBspec, hBlip⟩ := costaGTPhysicalArticleMap_fderivInverse_lipschitzOnWith
    ε hε ρ hρ hρle γ hγ t₀ c hspeed hspeedUpper hsecond
  have hB_bound : ∀ p ∈ costaGTOuterHalfSquare, ‖B p‖ ≤ (M_B : ℝ) := by
    intro p hp
    rw [hBspec p hp]
    let E := costaGTPhysicalArticleMap_fderivEquiv
      ε hε ρ hρ hρle γ hγ t₀ c hspeed hsecond p hp
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro z
    obtain ⟨v, hv, hvNorm⟩ := costaGTPhysicalArticleMap_fderiv_preimage_bound
      ε hε ρ hρ hρle γ hγ t₀ c hspeed hsecond p hp z
    have hv' : E v = z := by
      change fderiv ℝ ψ p v = z
      simpa [E, ψ] using hv
    have hvEq : E.symm z = v := by
      calc
        E.symm z = E.symm (E v) := by rw [hv']
        _ = v := E.symm_apply_apply v
    calc
      ‖E.symm.toContinuousLinearMap z‖ = ‖v‖ := by
        change ‖E.symm z‖ = ‖v‖
        rw [hvEq]
      _ ≤ (4 * Real.pi / (ε * ρ)) * ‖z‖ := hvNorm
      _ = (M_B : ℝ) * ‖z‖ := by
        rw [Real.coe_toNNReal (4 * Real.pi / (ε * ρ)) hM_B]
  have hdiamOuter : ∀ p ∈ s, ∀ q ∈ s, edist p q ≤ 1 := hdiam
  have hcomp := costa_holderOnWith_cmlm_fin2_compContinuousLinearMap
    s α K_H K_B M_A M_B (costaGTClosedSquareHessian U) B hH (hBlip.mono hs)
    (fun p hp => hA_bound' p hp)
    (fun p hp => hB_bound p (hs hp)) hdiamOuter hα
  refine ⟨B, hBspec, ?_⟩
  simpa [jets, U, M_A, M_B, K_B,
    costaGTPlanePseudoEMetricSpace] using hcomp

/-- A flat GT conclusion supplies the Holder estimate required by the
actual-source inverse-chart transfer once its solution and Hessian fields are
identified with the actual Costa chart solution and its closed-square
one-sided Hessian. The equalities are explicit so this adapter cannot turn a
generic GT solution into a geometric one by declaration alone. -/
theorem costaActualGTWeightedSource_flat_hessian_holderOnWith_of_GTConclusion
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (K : CostaGTFlatObliqueControls)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε K.alpha)
    (γ : ℝ → ℂ) (t₀ ρ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (P : CostaGTFlatObliqueProblem K) (C : ℝ≥0)
    (hConclusion : costaGTFlatObliqueConclusion K P C)
    (hSolution : P.solution =
      costaActualGTWeightedSourceLocalSolution hHM ε hε K.alpha u γ t₀ ρ c)
    (hHessian : P.solutionHessian = costaGTClosedSquareHessian P.solution)
    (s : Set CostaGTPlane) (hs : s ⊆ costaGTInnerHalfSquare) :
    HolderOnWith
      (C * (P.solutionSup + P.sourceSup + P.sourceHolder + P.boundarySup +
        P.boundaryDerivativeSup + P.boundaryDerivativeHolder))
      K.alpha
      (costaGTClosedSquareHessian
        (costaActualGTWeightedSourceLocalSolution hHM ε hε K.alpha u γ t₀ ρ c)) s := by
  have h := hConclusion.2.mono hs
  rw [hHessian] at h
  rw [hSolution] at h
  exact h

theorem costaGTInnerHalfSquare_dist_le
    (p q : CostaGTPlane) (hp : p ∈ costaGTInnerHalfSquare)
    (hq : q ∈ costaGTInnerHalfSquare) : dist p q ≤ 1 / 32 := by
  rw [dist_eq_norm]
  apply (norm_prod_le_iff).2
  constructor
  · rw [Real.norm_eq_abs]
    rcases hp with ⟨hp₁, hp₂⟩
    rcases hq with ⟨hq₁, hq₂⟩
    change |p.1 - q.1| ≤ 1 / 32
    rw [abs_le]
    constructor <;> linarith [hp₁.1, hp₁.2, hq₁.1, hq₁.2]
  · rw [Real.norm_eq_abs]
    rcases hp with ⟨hp₁, hp₂⟩
    rcases hq with ⟨hq₁, hq₂⟩
    change |p.2 - q.2| ≤ 1 / 32
    rw [abs_le]
    constructor <;> linarith [hp₂.1, hp₂.2, hq₂.1, hq₂.2]

/-- The actual GT conclusion can be fed directly into the inverse-chart
composition estimate on the inner square. The `P` fields are tied to the
actual weighted-source solution by explicit equalities, and the metric
diameter used to retain the Hölder exponent is proved for that square. -/
theorem costaActualGTWeightedSource_flat_hessian_inverse_pullback_from_GTConclusion
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (K : CostaGTFlatObliqueControls) (hα : K.alpha ≤ 1)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε K.alpha)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ) (t₀ ρ δ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8)
    (hδ : 0 < δ) (hρeq : ρ = 16 * δ) (hδsmall : δ ≤ 1 / 128)
    (hclosed : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε ≤ (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r ≤ c.graphFunction x))
    (hinterior : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε < (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r < c.graphFunction x))
    (hspeed : (1 / 2 : ℝ) ≤ ‖deriv γ t₀‖)
    (hspeedUpper : ‖deriv γ t₀‖ ≤ 2)
    (hsecond : ∀ t : ℝ, ‖deriv (deriv γ) t‖ ≤ 2)
    (P : CostaGTFlatObliqueProblem K) (C : ℝ≥0)
    (hConclusion : costaGTFlatObliqueConclusion K P C)
    (hSolution : P.solution =
      costaActualGTWeightedSourceLocalSolution hHM ε hε K.alpha u γ t₀ ρ c)
    (hHessian : P.solutionHessian = costaGTClosedSquareHessian P.solution)
    (s : Set CostaGTPlane) (hs : s ⊆ costaGTInnerHalfSquare) :
    let U := costaActualGTWeightedSourceLocalSolution hHM ε hε K.alpha u γ t₀ ρ c
    let M_B : ℝ≥0 := Real.toNNReal (4 * Real.pi / (ε * ρ))
    let K_B : ℝ≥0 := Real.toNNReal (2048 * Real.pi / ε)
    let R : ℝ≥0 := P.solutionSup + P.sourceSup + P.sourceHolder + P.boundarySup +
      P.boundaryDerivativeSup + P.boundaryDerivativeHolder
    let M_A : ℝ≥0 := C * R
    ∃ B : CostaGTPlane → ℂ →L[ℝ] CostaGTPlane,
      (∀ p (hp : p ∈ costaGTOuterHalfSquare),
        B p = (costaGTPhysicalArticleMap_fderivEquiv
          ε hε ρ hρ hρle γ hγ t₀ c hspeed hsecond p hp).symm.toContinuousLinearMap) ∧
      HolderOnWith
        (Real.toNNReal
          ((((C * R : ℝ≥0) : ℝ) * (M_B : ℝ) ^ 2 +
            (M_A : ℝ) * 2 * (K_B : ℝ) * (M_B : ℝ))))
        K.alpha (fun p => ContinuousMultilinearMap.compContinuousLinearMap
          (costaGTClosedSquareHessian U p) (fun _ => B p)) s := by
  dsimp only
  let U : CostaGTPlane → ℝ :=
    costaActualGTWeightedSourceLocalSolution hHM ε hε K.alpha u γ t₀ ρ c
  let R : ℝ≥0 := P.solutionSup + P.sourceSup + P.sourceHolder + P.boundarySup +
    P.boundaryDerivativeSup + P.boundaryDerivativeHolder
  have hH := costaActualGTWeightedSource_flat_hessian_holderOnWith_of_GTConclusion
    hHM ε hε K u γ t₀ ρ c P C hConclusion hSolution hHessian s hs
  have hsOuter : s ⊆ costaGTOuterHalfSquare := by
    intro p hp
    have hpInner := hs hp
    rcases hpInner with ⟨hx, hy⟩
    constructor
    · constructor <;> linarith [hx.1, hx.2]
    · constructor <;> linarith [hy.1, hy.2]
  have hdiam : ∀ p ∈ s, ∀ q ∈ s, edist p q ≤ ((1 : ℝ≥0) : ENNReal) := by
    intro p hp q hq
    have hpInner := hs hp
    have hqInner := hs hq
    have hdist := costaGTInnerHalfSquare_dist_le p q hpInner hqInner
    calc
      edist p q = ENNReal.ofReal (dist p q) := edist_dist _ _
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (hdist.trans (by norm_num))
      _ = ((1 : ℝ≥0) : ENNReal) := by norm_num
  have hA_bound : ∀ p ∈ s,
      ‖costaGTClosedSquareHessian U p‖ ≤ (C * R : ℝ≥0) := by
    intro p hp
    have hpInner := hs hp
    have h := hConclusion.1 p hpInner
    rw [hHessian, hSolution] at h
    simpa [R] using h.2.2
  have hpullback := costaActualGTWeightedSource_flat_hessian_inverse_pullback_holderOnWith
    hHM ε hε K.alpha hα u γ hγ t₀ ρ δ c hρ hρle hδ hρeq hδsmall
    hclosed hinterior hspeed hspeedUpper hsecond s hsOuter hdiam (C * R)
    hA_bound (C * R) hH
  simpa [U, R] using hpullback

end SteklovLean.Costa
