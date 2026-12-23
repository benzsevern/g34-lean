module

public import HodgeLean.Foundations.Library.BaseChange.OpenSectionUnit
public import Mathlib.AlgebraicGeometry.Modules.Tilde

@[expose] public section

/-! # Linear coordinates on the sections of an affine chart -/
noncomputable section
universe u
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry Opposite
namespace HodgeLean.Foundations.Library.BaseChange

/-- The spectrum chart pulls its defining affine open back to the whole spectrum. -/
theorem affineChart_preimage {X : Scheme.{u}} (U : X.Opens) (hU : IsAffineOpen U) :
    hU.fromSpec ⁻¹ᵁ U = ⊤ := by
  exact (congrArg (fun V => hU.fromSpec ⁻¹ᵁ V) hU.opensRange_fromSpec.symm).trans
    (Scheme.Hom.preimage_opensRange hU.fromSpec)

/-- The original unit, followed by restriction to the whole spectrum chart. -/
def affineChartSections {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)
    (hU : IsAffineOpen U) :
    Γ(M, U) →ₗ[Γ(X, U)]
      (moduleSpecΓFunctor (R := Γ(X, U))).obj
        ((Scheme.Modules.pullback hU.fromSpec).obj M) := by
  let N := (Scheme.Modules.pullback hU.fromSpec).obj M
  let e : ⊤ ≤ hU.fromSpec ⁻¹ᵁ U := (affineChart_preimage U hU).ge
  let η : Γ(M, U) →+ Γ(N, hU.fromSpec ⁻¹ᵁ U) :=
    (((Scheme.Modules.pullbackPushforwardAdjunction hU.fromSpec).unit.app M).app U).hom
  refine { toFun := fun s => N.presheaf.map (homOfLE e).op (η s)
           map_add' := fun s t => by simp only [map_add]
           map_smul' := ?_ }
  intro r s
  change N.presheaf.map (homOfLE e).op (η (r • s)) =
    (Scheme.ΓSpecIso Γ(X, U)).inv r • N.presheaf.map (homOfLE e).op (η s)
  have hu : η (r • s) = hU.fromSpec.app U r • η s :=
    Scheme.Modules.Hom.app_smul
      ((Scheme.Modules.pullbackPushforwardAdjunction hU.fromSpec).unit.app M) r s
  rw [hu, N.map_smul]
  congr 1
  have h := hU.fromSpec_app_of_le U le_rfl
  have he := congrArg (fun φ : Γ(X, U) ⟶ Γ(Spec Γ(X, U), ⊤) => φ r)
    (show hU.fromSpec.app U ≫ (Spec Γ(X, U)).presheaf.map (homOfLE e).op =
      (Scheme.ΓSpecIso Γ(X, U)).inv from by
        rw [h]
        simp only [homOfLE_refl, op_id, Functor.map_id, Category.id_comp,
          Category.assoc, ← Functor.map_comp, ← op_comp]
        simp only [Subsingleton.elim (homOfLE e ≫ homOfLE le_top) (𝟙 _),
          op_id]
        rw [X.presheaf.map_id, (Spec Γ(X, U)).presheaf.map_id]
        simp only [Category.id_comp, Category.comp_id])
  exact he

/-- The linear affine-chart coordinates retain exactly the original sections. -/
theorem affineChartSections_bijective {X : Scheme.{u}} (M : X.Modules)
    (U : X.Opens) (hU : IsAffineOpen U) :
    Function.Bijective (affineChartSections M U hU) := by
  haveI : IsIso (homOfLE ((affineChart_preimage U hU).ge)) := by
    have he : homOfLE ((affineChart_preimage U hU).ge) =
      eqToHom (affineChart_preimage U hU).symm := Subsingleton.elim _ _
    rw [he]
    infer_instance
  change Function.Bijective (fun s =>
    ((Scheme.Modules.pullback hU.fromSpec).obj M).presheaf.map
      (homOfLE ((affineChart_preimage U hU).ge)).op
      (((Scheme.Modules.pullbackPushforwardAdjunction hU.fromSpec).unit.app M).app U s))
  exact (ConcreteCategory.bijective_of_isIso
    (((Scheme.Modules.pullback hU.fromSpec).obj M).presheaf.map
      (homOfLE ((affineChart_preimage U hU).ge)).op)).comp
    (affineChart_sectionUnit_bijective M U hU)

#print axioms affineChartSections
#print axioms affineChartSections_bijective
end HodgeLean.Foundations.Library.BaseChange
