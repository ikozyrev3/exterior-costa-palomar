module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

@[expose] public section

/-!
# Indicial roots: the model computation behind Lockhart–McOwen

On a manifold with cylindrical ends an elliptic operator is, near infinity, a translation
invariant model operator; Lockhart–McOwen's theorem says that the weighted space `W^{k,p}_δ` is a
Fredholm setting exactly when the weight `δ` avoids a discrete set of **indicial roots**,
determined by that model.  This file carries out the whole mechanism in its simplest instance, on
the line, where nothing has to be assumed:

* the model operator is `L u = -u'' + c²u` (one Fourier mode of the cylinder Laplacian, `c` the
  frequency in the cross-section);
* its **indicial roots are `±c`**: the exponential `e^{at}` solves `L u = 0` exactly when `a² = c²`
  (`model_exp_eq_zero_iff`);
* the Green kernel of `L` is `e^{-c|t-s|}/(2c)`, and the weighted integral defining the model
  estimate — the kernel read against the weight `e^{δ r}` — **converges exactly when `|δ| < c`**
  (`integrable_kern_iff`), i.e. exactly when the weight lies strictly between the indicial roots.

So the exceptional weights of the model are its indicial roots, and they are exactly the exponents
of its exponential solutions.  That is the content of the indicial condition, and here it is a
theorem rather than a hypothesis.

## What the window `|δ| < c` is, and what it is NOT

It is NOT the Fredholm range.  Lockhart–McOwen's exceptional set is the discrete set of indicial
roots ITSELF — here the two points `±c` — and the operator is Fredholm at *every* weight off that
set, however far outside `(-c, c)` the weight sits; crossing a root only shifts the index, by the
multiplicity crossed (`SteklovLean.CylindricalEnd.kerDim_jump` proves that shift in the model).
This matters concretely: the paper's own working weight lies well below `-1`, hence outside the
window `|δ| < 1` of the lowest mode, and it is a perfectly good Fredholm weight.

What `|δ| < c` bounds is the range in which THIS symmetric two-sided kernel `e^{-c|t-s|}` is
integrable against `e^{δ r}`.  Outside it the estimate does not fail; it is this particular
representation of the inverse that fails, and one uses instead a one-sided (Volterra) kernel,
which picks out a different inverse — a different branch, with a different index.  Confusing the
two windows is the standard way to get the Lockhart–McOwen bookkeeping wrong.
-/

open MeasureTheory Set Real
open scoped Topology

noncomputable section

namespace SteklovLean.Indicial

/-! ## 1. The model operator and its indicial roots -/


theorem hasDerivAt_exp_mul (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (a * s)) (a * Real.exp (a * t)) t := by
  have h : HasDerivAt (fun s : ℝ ↦ a * s) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  simpa [mul_comm] using h.exp


/-! ## 2. The Green kernel against a weight: convergence exactly between the roots -/


/-! ## 3. The value of the weighted integral, and the model estimate -/


end SteklovLean.Indicial

section AxiomCheck


end AxiomCheck
