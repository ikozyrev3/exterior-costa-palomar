module

public import SteklovLean.Costa.IndexDirichletLimit
public import SteklovLean.Costa.IndexGraphAreaHessian

@[expose] public section

noncomputable section
namespace SteklovLean.Costa

theorem costaIndex_sqrt_quartic_general (D C E F : ℝ) (hD : 0 < D) :
    deriv (deriv (fun t : ℝ => Real.sqrt (D+C*t^2+E*t^3+F*t^4))) 0 =
      C / Real.sqrt D := by
  let g := fun t : ℝ => Real.sqrt (1+C/D*t^2+E/D*t^3+F/D*t^4)
  have he : (fun t : ℝ => Real.sqrt (D+C*t^2+E*t^3+F*t^4)) =
      fun t => Real.sqrt D * g t := by
    funext t
    unfold g
    rw [← Real.sqrt_mul hD.le]
    congr 1
    field_simp
  have hd : deriv (fun t => Real.sqrt D * g t) = fun t => Real.sqrt D * deriv g t := by
    funext t
    rw [deriv_const_mul_field]
  rw [he, hd, deriv_const_mul_field, show deriv (deriv g) 0 = C/D from
    sqrt_quartic_second _ _ _]
  have hp := Real.sqrt_pos.mpr hD
  field_simp
  rw [Real.sq_sqrt hD.le]
  ring

/-- The Gram entries of a normal variation have linear part −2u II and
quadratic part given by the Gram matrix of the velocity derivatives. -/
theorem costaIndex_metric_hessian (a b c d e f u p q A B C : ℝ)
    (hD : 0 < indexMetricDet a b c) (hmin : c*d - 2*b*e + a*f = 0)
    (hvel : indexMetricDet a b c * (c*A - 2*b*B + a*C) =
      indexMetricDet a b c * (c*p^2 - 2*b*p*q + a*q^2) +
      u^2 * indexSecondFormNumerator a b c d e f) :
    deriv (deriv (fun t : ℝ => Real.sqrt (indexMetricDet
      (a-2*t*u*d+t^2*A) (b-2*t*u*e+t^2*B) (c-2*t*u*f+t^2*C)))) 0 =
    costaDirichletDensity ![a,b,c,d,e,f] p q -
      costaIndexAreaWeightedSecondFormNormSqExact a b c d e f * u^2 := by
  let D := indexMetricDet a b c
  let H := c*A - 2*b*B + a*C + 4*u^2*(d*f-e^2)
  have he : (fun t : ℝ => indexMetricDet
      (a-2*t*u*d+t^2*A) (b-2*t*u*e+t^2*B) (c-2*t*u*f+t^2*C)) =
      fun t => D + H*t^2 + (-2*u*(A*f-2*B*e+C*d))*t^3 + (A*C-B^2)*t^4 := by
    funext t
    unfold H D indexMetricDet
    linear_combination -2*t*u*hmin
  have hnum : indexSecondFormNumerator a b c d e f = -2*D*(d*f-e^2) := by
    unfold indexSecondFormNumerator D indexMetricDet
    linear_combination (c*d-2*b*e+a*f)*hmin
  have hH : D*H = D*(c*p^2-2*b*p*q+a*q^2) -
      u^2 * indexSecondFormNumerator a b c d e f := by
    change D * _ = D * _ + _ at hvel
    unfold H
    linear_combination hvel + 2*u^2*hnum
  simp only [congrFun he, costaIndex_sqrt_quartic_general D _ _ _ hD]
  simp [costaDirichletDensity, costaDirichletRatio, costaIndexAreaWeightedSecondFormNormSqExact,
    costaIndexSecondFormNormSqExact, ← show D = indexMetricDet a b c from rfl]
  have hp : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hd : 0 < D := hD
  rw [abs_of_pos hd]
  field_simp
  rw [Real.sq_sqrt hd.le]
  linear_combination D*hH

local notation "E" => CostaChallenge.Space
local notation "ip" => inner ℝ

/-- Resolution of the ambient scalar product into the two oblique tangent
directions and their unnormalized cross product. -/
theorem costaIndex_oblique_pairing (X Y V W : E) :
    indexMetricDet (ip X X) (ip X Y) (ip Y Y) * ip V W =
      ip Y Y * ip X V * ip X W - ip X Y * (ip X V * ip Y W + ip Y V * ip X W) +
      ip X X * ip Y V * ip Y W + ip (costaIndexCross X Y) V * ip (costaIndexCross X Y) W := by
  simp [indexMetricDet, costaIndexCross, PiLp.inner_apply, Fin.sum_univ_succ,
    crossProduct, EuclideanSpace.real_norm_sq_eq]
  ring

theorem costaIndex_oblique_normal_hessian (X Y V W : E) (d e f u p q : ℝ)
    (hD : 0 < indexMetricDet (ip X X) (ip X Y) (ip Y Y))
    (hmin : ip Y Y*d - 2*ip X Y*e + ip X X*f = 0)
    (hxv : ip X V = -u*d) (hyv : ip Y V = -u*e)
    (hxw : ip X W = -u*e) (hyw : ip Y W = -u*f)
    (hp : ip (costaIndexCross X Y) V = ‖costaIndexCross X Y‖*p)
    (hq : ip (costaIndexCross X Y) W = ‖costaIndexCross X Y‖*q) :
    deriv (deriv (fun t : ℝ => Real.sqrt (indexMetricDet
      (ip (X + t • V) (X + t • V)) (ip (X + t • V) (Y + t • W))
      (ip (Y + t • W) (Y + t • W))))) 0 =
    costaDirichletDensity ![ip X X,ip X Y,ip Y Y,d,e,f] p q -
      costaIndexAreaWeightedSecondFormNormSqExact (ip X X) (ip X Y) (ip Y Y) d e f * u^2 := by
  have h := costaIndex_metric_hessian (ip X X) (ip X Y) (ip Y Y) d e f u p q
    (ip V V) (ip V W) (ip W W) hD hmin
  have hvv := costaIndex_oblique_pairing X Y V V
  have hvw := costaIndex_oblique_pairing X Y V W
  have hww := costaIndex_oblique_pairing X Y W W
  simp only [hxv, hyv, hxw, hyw, hp, hq, costaIndexCross_gramDet] at hvv hvw hww
  refine Eq.trans ?_ (h ?_)
  · congr 2
    funext t
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      ← real_inner_comm V X, ← real_inner_comm V Y, ← real_inner_comm W Y, hxv, hyv, hxw, hyw]
    congr 2 <;> ring
  · rw [costaIndexCross_gramDet]
    unfold indexSecondFormNumerator
    linear_combination (ip Y Y)*hvv - 2*(ip X Y)*hvw + (ip X X)*hww

/-- Normal speed u, coordinate derivatives p,q and derivatives R,S of
the oriented unit normal. No orthogonality between X and Y is required. -/
theorem costaIndex_normal_velocity_hessian (X Y N R S : E) (u p q : ℝ)
    (hD : 0 < indexMetricDet (ip X X) (ip X Y) (ip Y Y))
    (hor : costaIndexCross X Y = ‖costaIndexCross X Y‖ • N)
    (hn : ip N N = 1) (hx : ip X N = 0) (hy : ip Y N = 0)
    (hr : ip N R = 0) (hs : ip N S = 0) (hsym : ip X S = ip Y R)
    (hmin : ip Y Y * ip X R - 2 * ip X Y * ip Y R + ip X X * ip Y S = 0) :
    let V := p • N + u • R
    let W := q • N + u • S
    deriv (deriv (fun t : ℝ => Real.sqrt (indexMetricDet
      (ip (X + t • V) (X + t • V)) (ip (X + t • V) (Y + t • W))
      (ip (Y + t • W) (Y + t • W))))) 0 =
    costaDirichletDensity ![ip X X,ip X Y,ip Y Y,-ip X R,-ip Y R,-ip Y S] p q -
      costaIndexAreaWeightedSecondFormNormSqExact (ip X X) (ip X Y) (ip Y Y)
        (-ip X R) (-ip Y R) (-ip Y S) * u^2 := by
  dsimp only
  apply costaIndex_oblique_normal_hessian _ _ _ _ _ _ _ _ _ _ hD
  · linear_combination -hmin
  all_goals
    try nth_rw 1 [hor]
    simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hn,hx,hy,hr,hs,hsym]
    ring

end SteklovLean.Costa
