module

public import NativeHResidualQuadratic
public import NativeHBookQuadratic

@[expose] public section

/-! The variation of the contracted residual, as a homogeneous quadratic form in
the rows of F. Equality with the quadratic model H (`BookHT.H`) is not proved in
this file and is not assumed; see `native_H_blocks_eq` in HTRouteKron. -/

namespace Option2.NativeStress.NativeH.Reproduction

open scoped BigOperators
open BookHT.TangentCoordinates BookHT.Dictionary
open QuarticCertificate.RowBridge PolynomialJets
open NativePolynomial.ConfigurationResiduals Option2.BookNativeBase

set_option maxRecDepth 8192

noncomputable def nativeHQuadraticAlongRealV (z : BookHT.Blocks) : BookHT.Blocks :=
  fun i => WithLp.toLp 2 (fun a => homogeneousH i a (V (realCoordinates z)))

/-- Residual variation at the configuration P(ξ_*), for all four triples z and all twelve
covectors h_{ia}. No tangent or reproduction premise. -/
theorem native_H_quadratic_variation (z : BookHT.Blocks) :
    residualContraction (Option2.NativeStress.originalF (bookBase+realV z)) =
      nativeHQuadraticAlongRealV z := by
  funext i
  ext a
  rw [residual_eq_homogeneous]
  have hv : (fun c => ((realV z c : ℝ) : ℂ)) = V (realCoordinates z) :=
    funext (realV_complex z)
  rw [hv]
  rfl

/-- The evaluator is the degree-two part of every original residual row after
translation by the configuration P(ξ_*), with the exact native half/third. -/
theorem native_quadratic_original_rows (z : BookHT.Blocks) (i : Fin 4) (a : Fin 3) :
    nativeHQuadraticAlongRealV z i a =
      ∑ r : Fin 2184, weightC i a r * MvPolynomial.eval (V (realCoordinates z))
        (MvPolynomial.homogeneousComponent 2
          (translate (fun c => ((bookBase c : ℝ) : ℂ))
            (fRow (1/2 : ℂ) (1/3 : ℂ) r))) := by
  simp only [eval_homogeneousComponent_two_translate_fRow]
  rfl

/-- The complete native evaluator has the proved sparse computation semantics. -/
theorem native_quadratic_sparse_evaluator (z : BookHT.Blocks) (i : Fin 4) (a : Fin 3) :
    nativeHQuadraticAlongRealV z i a =
      CoeffTree.evaluate Q12.toComplex (restrictionTree i a)
        (pairWeight (by decide) (realCoordinates z)) :=
  (restrictionTree_evaluate i a (realCoordinates z)).symm

/-- The full residual reproduces H if and only if its homogeneous quadratic part does.
Neither is assumed or proved here; see `native_H_blocks_eq` in HTRouteKron. -/
theorem reproduction_iff_homogeneous (z : BookHT.Blocks) :
    residualContraction (Option2.NativeStress.originalF (bookBase+realV z)) = BookHT.H z ↔
      nativeHQuadraticAlongRealV z = BookHT.H z := by
  rw [native_H_quadratic_variation]

end Option2.NativeStress.NativeH.Reproduction

#print axioms Option2.NativeStress.NativeH.Reproduction.native_H_quadratic_variation
#print axioms Option2.NativeStress.NativeH.Reproduction.native_quadratic_original_rows
#print axioms Option2.NativeStress.NativeH.Reproduction.native_quadratic_sparse_evaluator
#print axioms Option2.NativeStress.NativeH.Reproduction.reproduction_iff_homogeneous
