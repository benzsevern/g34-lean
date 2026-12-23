module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicGrassmannianDefs

@[expose] public noncomputable section

open AlgebraicGeometry MvPolynomial
open HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus (coefficientSpec)

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
namespace G34RetainedCubicMatrixStep

private theorem projection_coordinate_sum {N d k s : ℕ}
    (order : Fin k ⊕ Fin s ≃ RetainedCubicMonomial N d)
    (B : Fin s → Fin k → ℂ) (v : Fin (projectiveDegreeRank N d) → ℂ) :
    let e := degreeCoordinates N d
    let Q := retainedDegreeProjection order B
    (∑ j, v j • Q (e.symm (Pi.single j 1))) = Q (e.symm v) := by
  intro e Q
  have hv : (∑ j, v j • Pi.single j (1 : ℂ)) = v := by
    simpa only [Pi.basisFun_apply, Pi.basisFun_repr] using (Pi.basisFun ℂ _).sum_repr v
  calc
    _ = Q (e.symm (∑ j, v j • Pi.single j 1)) := by simp only [map_sum, map_smul]
    _ = Q (e.symm v) := congrArg (fun w => Q (e.symm w)) hv

theorem retainedDegreeQuotientMatrix_mulVec_aux
    {N d k s : ℕ} (order : Fin k ⊕ Fin s ≃ RetainedCubicMonomial N d)
    (B : Fin s → Fin k → ℂ) (a : homogeneousSubmodule (Fin (N + 1)) ℂ d) :
    let ρ := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
    (retainedDegreeQuotientMatrix order B).mulVec (fun j => ρ (degreeCoordinates N d a j)) =
      fun l => ρ (retainedDegreeProjection order B a l) := by
  let e := degreeCoordinates N d
  let Q := retainedDegreeProjection order B
  let ρ : ℂ →+* Γ((coefficientSpec ℂ).left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  let v := e a
  let column (j : Fin (projectiveDegreeRank N d)) : Fin k → ℂ :=
    Q (e.symm (Pi.single j 1))
  have hcols : (∑ j, v j • column j) = Q a :=
    (projection_coordinate_sum order B v).trans (congrArg Q (e.symm_apply_apply a))
  dsimp only
  funext l
  change (∑ j, ρ (column j l) * ρ (v j)) = ρ (Q a l)
  have hrow : (∑ j, v j • column j l) = Q a l := by
    simpa only [Finset.sum_apply, Pi.smul_apply] using congrFun hcols l
  have hentry (j : Fin (projectiveDegreeRank N d)) :
      ρ (column j l) * ρ (v j) = ρ (v j • column j l) :=
    (ρ.map_mul (column j l) (v j)).symm.trans (congrArg ρ (mul_comm (column j l) (v j)))
  calc
    _ = ∑ j, ρ (v j • column j l) := Finset.sum_congr rfl fun j _ => hentry j
    _ = ρ (∑ j, v j • column j l) := (map_sum ρ _ _).symm
    _ = ρ (Q a l) := congrArg ρ hrow

end G34RetainedCubicMatrixStep
end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
