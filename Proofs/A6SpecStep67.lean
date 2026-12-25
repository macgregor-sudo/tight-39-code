module

public import MonoSound
public import QuadricRelations

@[expose] public section

/-!
# A6 compact route: the statement `StmtD7`

Few imports (`MonoSound` and `QuadricRelations` only). `A6Step67Main.lean` proves
`step67_bound : StmtD7` (namespace `A6Compact`). `ChainMid.quadricRelations` is the one definition
of the relation spaces, and `Mono.finrank_le_card_of_leadCerts` is stated with it.
-/

open MvPolynomial Module

namespace A6Compact

/-- (D7) the Hilbert function of `F[y₁..y₂₄]/(t)` is at most `4·C(m+5,5) + 1540·C(m+4,4)` in every degree. -/
abbrev StmtD7 : Prop :=
  ∀ m, finrank F (homogeneousSubmodule (Fin 24) F m ⧸ ChainMid.quadricRelations MonoSound.t m) ≤
    4 * (m + 5).choose 5 + 1540 * (m + 4).choose 4

end A6Compact
