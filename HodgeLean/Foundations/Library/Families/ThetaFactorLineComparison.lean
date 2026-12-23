module

public import HodgeLean.Foundations.Library.Families.ThetaAppellHumbertClassification

/-! # Identifying actual analytic lines using their common factor coordinates -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {M N : X.left.Modules} {u : MarkedUniformization X}
    {Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)} {k : ℕ}
    {a : b5_V (Fin u.rank → ℤ) u.filtration}
    (hM : HasFactorCoordinates X M u Q k a) (hN : HasFactorCoordinates X N u Q k a)

private def factorCoordinateEquivOn (U : Opens (ComplexPoint X)) :
    ((analytifyModules X).obj M).val.obj (op U) ≃+ ((analytifyModules X).obj N).val.obj (op U) :=
  (hM.sections U).trans (hN.sections U).symm

private theorem factorCoordinateEquivOn_apply (U : Opens (ComplexPoint X))
    (s : ((analytifyModules X).obj M).val.obj (op U)) (z : u.domain a U) :
    (hN.sections U (factorCoordinateEquivOn hM hN U s)).val z = (hM.sections U s).val z :=
  congrArg (fun t : u.factorSectionsOn Q k a U ↦ t.val z)
    ((hN.sections U).apply_symm_apply (hM.sections U s))

private def factorCoordinateHomOn (U : Opens (ComplexPoint X)) :
    ((analytifyModules X).obj M).val.obj (op U) →ₗ[(analyticRing X).obj.obj (op U)]
      ((analytifyModules X).obj N).val.obj (op U) where
  toFun := factorCoordinateEquivOn hM hN U
  map_add' := (factorCoordinateEquivOn hM hN U).map_add
  map_smul' r s := by
    apply (hN.sections U).injective
    apply Subtype.ext
    funext z
    change (hN.sections U (factorCoordinateEquivOn hM hN U (r • s))).val z =
      (hN.sections U (r • factorCoordinateEquivOn hM hN U s)).val z
    rw [factorCoordinateEquivOn_apply, hM.smul, hN.smul, factorCoordinateEquivOn_apply]

private def factorCoordinateHom :
    (analytifyModules X).obj M ⟶ (analytifyModules X).obj N where
  val :=
    { app := fun U ↦ ModuleCat.ofHom (factorCoordinateHomOn hM hN U.unop)
      naturality := by
        intro U V j
        ext s
        apply (hN.sections V.unop).injective
        apply Subtype.ext
        funext z
        change (hN.sections V.unop (factorCoordinateEquivOn hM hN V.unop
          (((analytifyModules X).obj M).val.map j s))).val z =
          (hN.sections V.unop (((analytifyModules X).obj N).val.map j
            (factorCoordinateEquivOn hM hN U.unop s))).val z
        let restricted : ((analytifyModules X).obj M).val.obj (op V.unop) :=
          ((analytifyModules X).obj M).val.map j s
        exact (factorCoordinateEquivOn_apply hM hN V.unop restricted z).trans
          ((hM.restrict j.unop.le s z).trans
          ((hN.restrict j.unop.le (factorCoordinateEquivOn hM hN U.unop s) z).trans
            (factorCoordinateEquivOn_apply hM hN U.unop s ⟨z.val, j.unop.le z.2⟩)).symm) }

/-- Two coordinate systems with the same factor and translated cover give an actual analytic
line isomorphism by matching their local coordinate functions.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Thm. 2.2.3 and §4.1
(checked against source). -/
def analyticLineIso_of_factorCoordinates :
    (analytifyModules X).obj M ≅ (analytifyModules X).obj N where
  hom := factorCoordinateHom hM hN
  inv := factorCoordinateHom hN hM
  hom_inv_id := by
    ext U s
    change factorCoordinateEquivOn hN hM U.unop (factorCoordinateEquivOn hM hN U.unop s) = s
    exact (factorCoordinateEquivOn hM hN U.unop).symm_apply_apply s
  inv_hom_id := by
    ext U s
    change factorCoordinateEquivOn hM hN U.unop (factorCoordinateEquivOn hN hM U.unop s) = s
    exact (factorCoordinateEquivOn hM hN U.unop).apply_symm_apply s

/-- The analytic line isomorphism sends a section to the same function on the translated cover. -/
theorem analyticLineIso_of_factorCoordinates_apply (U : Opens (ComplexPoint X))
    (s : ((analytifyModules X).obj M).val.obj (op U)) (z : u.domain a U) :
    (hN.sections U ((analyticLineIso_of_factorCoordinates hM hN).hom.val.app (op U) s)).val z =
      (hM.sections U s).val z :=
  factorCoordinateEquivOn_apply hM hN U s z

end HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

#print axioms HodgeLean.Foundations.Library.Families.ThetaAmpleComparison.analyticLineIso_of_factorCoordinates_apply
