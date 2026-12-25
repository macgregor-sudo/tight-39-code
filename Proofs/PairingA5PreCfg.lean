module
public import PairingDefinitions
public import A5Defs
public import GPCode
@[expose] public section

noncomputable section
/- The definitions for 3 by 3 matrices are in PairingDefinitions.lean. -/
open scoped BigOperators Matrix.Norms.Elementwise
noncomputable section
namespace Option2StatementA3Matrix
end Option2StatementA3Matrix

/- The data of the four quartets are defined in PairingDefinitions.lean, at every parameter.
Hypotheses on the parameter (coordinates of modulus one, nonresonance) stand in the
theorems that need them. The data were extracted from selected A3/A5 sources. -/
namespace Option2StatementA5Anchor
open Glennie NativePolynomial CompactAlbert
open UnitaryErrorBases.ComplexQuartet
open scoped Matrix
namespace Anchor0
end Anchor0

namespace Anchor1
end Anchor1

namespace Anchor2
end Anchor2

namespace Anchor3
end Anchor3

end Option2StatementA5Anchor

/- The points of the four quartets and the configurations containing quartet `H`
 (`preCfg`) are defined in PairingDefinitions.lean, with the proofs that the
 matrices used are Hermitian. -/
namespace Option2StatementA5Anchor
open Glennie NativePolynomial CompactAlbert
open UnitaryErrorBases.ComplexQuartet
open scoped Matrix
namespace Anchor1
end Anchor1

namespace Anchor2
end Anchor2

namespace Anchor3
end Anchor3

end Option2StatementA5Anchor


namespace Option2StatementA5Anchor

theorem anchorPsi_eq_native (H : Fin 4) :
    anchorΨ H = CKM.NativeFourFamily.anchorΨ H := by rfl

theorem anchorPsiInv_eq_native (H : Fin 4) :
    anchorΨinv H = CKM.NativeFourFamily.anchorΨinv H := by rfl

theorem anchorRelabel_eq_native (H : Fin 4) :
    anchorRelabel H = CKM.NativeFourFamily.anchorRelabel H := by rfl

theorem preCfg_eq_native (ξ : Fin 4 → ℂ) (H : Fin 4) (g h : Mat) (d : PhaseTriple) :
    preCfg ξ H g h d = CKM.NativeFourFamily.preCfg ξ H g h d := by rfl

#print axioms preCfg_eq_native
end Option2StatementA5Anchor
