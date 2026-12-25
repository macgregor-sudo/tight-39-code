module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-
# Shared unitary-error-basis definitions

First-party.

This module defines these six shared declarations once in the proof import graph.
A standalone statement must reproduce their exact definitions without importing
a second declaration of the same names. No analytic, residual, derivative
or dimension definition is included.

The four imports above are dependencies of these definitions, from pinned
mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55:
https://github.com/leanprover-community/mathlib4. Their source and Apache-2.0
notices remain unchanged. No mathlib proof body is copied.
License: Apache-2.0, as declared for this package in formalization.yaml. Thanks to the Lean and
mathlib contributors for the matrix and modular-index interfaces.
“If I have seen further it is by standing on the sholders of Giants.” — Isaac Newton, letter to Robert Hooke, 1676.
Quotation source: https://www.newtonproject.ox.ac.uk/view/texts/normalized/OTHE00018
-/


@[expose] public section
noncomputable section

namespace UnitaryErrorBases

/-- Cyclic row, column and phase index of order three. -/
abbrev Index := ZMod 3
/-- Complex three-by-three matrices. -/
abbrev Mat := Matrix Index Index ℂ
/-- The nine ordered matrix labels, with clock index first. -/
abbrev Label := Index × Index
/-- An unrestricted labeled family of nine complex matrices. -/
abbrev Family := Label → Mat

/-- A unitary matrix of determinant one. -/
def IsSpecialUnitary (U : Mat) : Prop :=
  U.conjTranspose * U = 1 ∧ U.det = 1

/-- Nine determinant-one unitaries orthogonal for the trace pairing. -/
def IsUnitaryErrorBasis (U : Family) : Prop :=
  (∀ p, IsSpecialUnitary (U p)) ∧
  ∀ p q, p ≠ q → Matrix.trace ((U p).conjTranspose * U q) = 0

end UnitaryErrorBases

/- Declaration types and axiom dependencies of the six definitions. -/


#check @UnitaryErrorBases.Index
#print axioms UnitaryErrorBases.Index
#check @UnitaryErrorBases.Mat
#print axioms UnitaryErrorBases.Mat
#check @UnitaryErrorBases.Label
#print axioms UnitaryErrorBases.Label
#check @UnitaryErrorBases.Family
#print axioms UnitaryErrorBases.Family
#check @UnitaryErrorBases.IsSpecialUnitary
#print axioms UnitaryErrorBases.IsSpecialUnitary
#check @UnitaryErrorBases.IsUnitaryErrorBasis
#print axioms UnitaryErrorBases.IsUnitaryErrorBasis
