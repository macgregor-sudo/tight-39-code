module
public import PairingDefinitions
public import A3Main
public import PairingResidual
@[expose] public section
noncomputable section

namespace Option2StatementA3
open CKM.NativeFirstOrder
open scoped BigOperators

/- `resonanceCount`, defined at every parameter, is in PairingDefinitions.lean. -/
end Option2StatementA3

namespace Option2StatementA3
open CKM.NativeFirstOrder
open scoped BigOperators

/- The dimension of the kernel of the derivative of F at every parameter, resonant or
not. This does not replace the separate first-order normal form for all nine
matrices, `unrestricted_matrix_normal_form` in PairingA3Matrix.lean. -/
theorem finrank_original_derivative_kernel (ξ : Fin 4 → ℂ) (hξ : IsUnitPhase ξ) :
    Module.finrank ℝ
      (LinearMap.ker (fderiv ℝ Option2StatementResidual.originalF (literalCfg ξ)).toLinearMap) =
      80 + 2 * ∑ H : Fin 4, resonanceCount ξ H := by
  have hf : Option2StatementResidual.originalF =
      Option2.NativeStress.AnalyticDerivative.originalF :=
    funext Option2StatementResidual.originalF_eq_native
  rw [hf]
  exact finrank_tangentSpace ξ hξ

end Option2StatementA3
