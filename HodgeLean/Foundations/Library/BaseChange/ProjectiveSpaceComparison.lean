module

public import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceBaseChange

@[expose] public section

/-! # Comparison of the two projective-space constructions -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits
namespace AlgebraicGeometry.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
variable (R : Type u) [CommRing R] (n : ℕ)

/-- The polynomial model is the original pullback from integral projective space.
Source: Hartshorne, Algebraic Geometry, II.3, base change of projective space. -/
theorem integerProjectiveSpace_isPullback :
    IsPullback (π R n)
      (@map (ULift.{u} ℤ) _ R _ (integerCoefficientAlgebra R) n)
      (terminal.from (Spec (.of R)))
      (terminal.from (Proj (MvPolynomial.homogeneousSubmodule
        (Fin (n + 1)) (ULift.{u} ℤ)))) := by
  letI := integerCoefficientAlgebra R
  have h := (coefficientExtension_isPullback (ULift.{u} ℤ) R n).flip
  have hterm : IsTerminal (Spec (.of (ULift.{u} ℤ))) := specULiftZIsTerminal
  haveI : IsIso (terminal.from (Spec (.of (ULift.{u} ℤ)))) :=
    isIso_of_isTerminal hterm terminalIsTerminal _
  apply h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (asIso (terminal.from (Spec (.of (ULift.{u} ℤ)))))
  · rfl
  · rfl
  · exact terminal.hom_ext _ _
  · exact terminal.hom_ext _ _

/-- The canonical comparison, rather than an unspecified map, is an isomorphism. -/
instance projectiveSpaceComparison_isIso : IsIso (projectiveSpaceComparison R n) := by
  have he : (integerProjectiveSpace_isPullback R n).isoPullback.hom =
      projectiveSpaceComparison R n := by
    apply pullback.hom_ext
    · exact (integerProjectiveSpace_isPullback R n).isoPullback_hom_fst.trans
        (projectiveSpaceComparison_toBase R n).symm
    · exact (integerProjectiveSpace_isPullback R n).isoPullback_hom_snd.trans
        (projectiveSpaceComparison_snd R n).symm
  rw [← he]
  infer_instance

/-- The projective-space presentation and the native polynomial model are
isomorphic over the original coefficient ring.
Source: Hartshorne, Algebraic Geometry, II.3, projective base change. -/
def projectiveSpaceIso :
    ProjectiveSpace (Fin (n + 1)) (Spec (.of R)) ≅
      Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) :=
  (asIso (projectiveSpaceComparison R n)).symm

@[reassoc] theorem projectiveSpaceIso_hom_π :
    (projectiveSpaceIso R n).hom ≫ π R n =
      ProjectiveSpace.toBase (Fin (n + 1)) (Spec (.of R)) := by
  rw [← projectiveSpaceComparison_toBase R n, ← Category.assoc]
  exact Iso.inv_hom_id_assoc (asIso (projectiveSpaceComparison R n)) _

/-- The comparison type required by the original projective finiteness consumer. -/
theorem exists_projectiveSpaceIso_overBase :
    ∃ e : ProjectiveSpace (Fin (n + 1)) (Spec (.of R)) ≅
      Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R),
      e.hom ≫ π R n = ProjectiveSpace.toBase (Fin (n + 1)) (Spec (.of R)) :=
  ⟨projectiveSpaceIso R n, projectiveSpaceIso_hom_π R n⟩

#print axioms integerProjectiveSpace_isPullback
#print axioms projectiveSpaceComparison_isIso
#print axioms projectiveSpaceIso
#print axioms projectiveSpaceIso_hom_π
#print axioms exists_projectiveSpaceIso_overBase
end AlgebraicGeometry.ProjSpace
