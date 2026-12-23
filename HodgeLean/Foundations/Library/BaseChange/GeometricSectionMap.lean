module

public import HodgeLean.Foundations.Library.BaseChange.NativeTwoAffine
public import Mathlib.LinearAlgebra.TensorProduct.Lift

@[expose] public section

/-! # Canonical scalar comparison into sections of the actual pulled-back sheaf

The map is induced by the original pullback-pushforward adjunction unit.
No comparison isomorphism is assumed, and no cohomology hypothesis is used
in its construction. Bijectivity is a separate geometric assertion.
-/
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Opposite
open scoped TensorProduct
namespace AlgebraicGeometry.Scheme.Modules

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {X Y : Scheme.{u}} (f : X ⟶ Spec (.of R)) (g : Y ⟶ Spec (.of A))
  (p : Y ⟶ X)
  (h : p ≫ f = g ≫ Scheme.TwoAffineOpenCover.specMap R A)

include h

/-- Structural coefficients agree on every original open in a base-change square. -/
theorem baseChange_coefficient (U : X.Opens) (r : R) :
    p.app U ((f.constToPresheaf.app (op U)).hom r) =
      (g.constToPresheaf.app (op (p ⁻¹ᵁ U))).hom (algebraMap R A r) := by
  have hc : f.constToPresheaf.app (op U) ≫ p.app U =
      CommRingCat.ofHom (algebraMap R A) ≫ g.constToPresheaf.app (op (p ⁻¹ᵁ U)) := by
    dsimp only [Scheme.Hom.constToPresheaf]
    rw [Category.assoc, p.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, h]
    rw [← Scheme.Hom.appLE_comp_appLE g (Scheme.TwoAffineOpenCover.specMap R A)
      ⊤ ⊤ (p ⁻¹ᵁ U) (by simp) le_top]
    rw [← Category.assoc]
    change ((Scheme.ΓSpecIso (.of R)).inv ≫
      (Spec.map (CommRingCat.ofHom (algebraMap R A))).appTop) ≫ _ = _
    rw [← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  exact congrArg (fun k : CommRingCat.of R ⟶ Γ(Y, p ⁻¹ᵁ U) => k r) hc

/-- The adjunction unit on original sections, linear over the original base. -/
def pullbackSectionLinear (M : X.Modules) (U : X.Opens) :
    letI : Module R (sectionModuleOverBase g ((pullback p).obj M) (p ⁻¹ᵁ U)) :=
      Module.compHom _ (algebraMap R A)
    sectionModuleOverBase f M U →ₗ[R]
      sectionModuleOverBase g ((pullback p).obj M) (p ⁻¹ᵁ U) := by
  letI : Module R (sectionModuleOverBase g ((pullback p).obj M) (p ⁻¹ᵁ U)) :=
    Module.compHom _ (algebraMap R A)
  let η : Γ(M, U) →+ Γ((pullback p).obj M, p ⁻¹ᵁ U) :=
    (((pullbackPushforwardAdjunction p).unit.app M).app U).hom
  refine { toFun := fun s => η s
           map_add' := fun s t => η.map_add s t
           map_smul' := ?_ }
  intro r s
  change η ((f.constToPresheaf.app (op U)).hom r • (show Γ(M, U) from s)) =
    (g.constToPresheaf.app (op (p ⁻¹ᵁ U))).hom (algebraMap R A r) • η s
  rw [← baseChange_coefficient f g p h U r]
  exact Hom.app_smul ((pullbackPushforwardAdjunction p).unit.app M)
    ((f.constToPresheaf.app (op U)).hom r) s

/-- The actual geometric section comparison, with the actual pulled-back
module sheaf as target.
Source: Stacks Project, Tag 02KE, canonical cohomology base-change map in degree zero. -/
def geometricSectionComparison (M : X.Modules) (U : X.Opens) :
    A ⊗[R] sectionModuleOverBase f M U →ₗ[A]
      sectionModuleOverBase g ((pullback p).obj M) (p ⁻¹ᵁ U) := by
  letI : Module R (sectionModuleOverBase g ((pullback p).obj M) (p ⁻¹ᵁ U)) :=
    Module.compHom _ (algebraMap R A)
  letI : IsScalarTower R A
      (sectionModuleOverBase g ((pullback p).obj M) (p ⁻¹ᵁ U)) :=
    IsScalarTower.of_compHom R A _
  exact (pullbackSectionLinear f g p h M U).liftBaseChange A

/-- Pure tensors pull back the original section and multiply by the new coefficient. -/
theorem geometricSectionComparison_tmul (M : X.Modules) (U : X.Opens)
    (a : A) (s : sectionModuleOverBase f M U) :
    geometricSectionComparison f g p h M U (a ⊗ₜ[R] s) =
      a • (show sectionModuleOverBase g ((pullback p).obj M) (p ⁻¹ᵁ U) from
        ((pullbackPushforwardAdjunction p).unit.app M).app U s) := rfl

#print axioms baseChange_coefficient
#print axioms pullbackSectionLinear
#print axioms geometricSectionComparison
#print axioms geometricSectionComparison_tmul
end AlgebraicGeometry.Scheme.Modules
