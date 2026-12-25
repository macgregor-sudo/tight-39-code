module

public import HTPhaseKronCore

@[expose] public section

/-! # Data representation of the T covectors (first-party)
A row of the source data carries: original row index, Q12 coefficient `(A, B, C, D, N)`, twelve
exponents `m_j` and four u-exponents. The `m_j` are the exponents of the characters `χ_j` by which
`x − i y` is multiplied on coordinate plane `j`, `j = 0, …, 11`; the row has character
`∏_j χ_j^{m_j}`. The typed data module keeps the label (↦ row index through `fNumber`), the
coefficient and the u-exponents; `HTPCovRepXY` keeps row index and `m`.

`litPlaneChar j` is the character of plane `j` in the literal family: planes 2, 7, 9 ↦ u0⁻¹, u1,
u0·u1; planes 3, 5, 10 ↦ u2, u3⁻¹, u2·u3; planes 0, 1, 4, 6, 8, 11 (quartets 0, 1) ↦ 1.
`litPlaneChar_eq_planeExp` proves it is the map `planeExp` that defines the phased configuration `PhiR`. -/

set_option autoImplicit false
namespace Option2.NativeStress.HTPhaseComplete
open HTPhaseKron

def Ex.zero : Ex := (0, 0, 0, 0)
def Ex.smul (a : Int) (x : Ex) : Ex := (a * x.1, a * x.2.1, a * x.2.2.1, a * x.2.2.2)

/-- Literal plane-character exponents of planes 0..11. -/
def litPlaneChar : List Ex :=
  [(0, 0, 0, 0), (0, 0, 0, 0), (-1, 0, 0, 0), (0, 0, 1, 0), (0, 0, 0, 0), (0, 0, 0, -1),
   (0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 1), (0, 0, 0, 0)]

/-- The literal map is the one used by the phased configuration (`planeExp`, `none` = character 1). -/
theorem litPlaneChar_eq_planeExp :
    ∀ j : Fin 12, (planeExp j.val).getD Ex.zero = litPlaneChar.getD j.val Ex.zero := by
  decide

/-- One row as kept here: original row index and the twelve exponents `m_j`. -/
structure PRow where
  row : ℕ
  m : List Int

/-- Image of the exponents `m_j` under the literal plane-character map. -/
def litImage (m : List Int) : Ex :=
  (List.zipWith Ex.smul m litPlaneChar).foldr Ex.add Ex.zero

end Option2.NativeStress.HTPhaseComplete
