module

public import HodgeLean.Foundations.Library.BaseChange.OrderedVertices

@[expose] public section

/-! # Pushforward retains the original structural scalar action -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory Opposite
namespace AlgebraicGeometry.Scheme.Modules
variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
    (g : X ⟶ Y) (f : Y ⟶ Spec (.of R)) (M : X.Modules)

/-- Pushforward sections identify with sections on the preimage, including
the original structural coefficient homomorphism.
Source: Hartshorne, Algebraic Geometry, II.5, definition of direct image. -/
def pushforwardSectionsEquiv (U : Y.Opens) :
    sectionModuleOverBase f ((pushforward g).obj M) U ≃ₗ[R]
      sectionModuleOverBase (g ≫ f) M (g ⁻¹ᵁ U) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a x := by
    change g.app U ((f.constToPresheaf.app (op U)).hom a) •
        (show Γ(M, g ⁻¹ᵁ U) from x) =
      ((g ≫ f).constToPresheaf.app (op (g ⁻¹ᵁ U))).hom a •
        (show Γ(M, g ⁻¹ᵁ U) from x)
    congr 1
    have hc : f.constToPresheaf.app (op U) ≫ g.app U =
        (g ≫ f).constToPresheaf.app (op (g ⁻¹ᵁ U)) := by
      unfold Scheme.Hom.constToPresheaf
      dsimp only
      rw [Category.assoc, Scheme.Hom.app_eq_appLE g (U := U),
        Scheme.Hom.appLE_comp_appLE]
    exact congrArg (fun k : CommRingCat.of R ⟶ Γ(X, g ⁻¹ᵁ U) => k a) hc

/-- The section comparison intertwines the actual restriction maps. -/
theorem pushforwardSectionsEquiv_res {U V : Y.Opens} (h : U ≤ V)
    (x : sectionModuleOverBase f ((pushforward g).obj M) V) :
    pushforwardSectionsEquiv g f M U
      (sectionRestrictionOverBase f ((pushforward g).obj M) h x) =
    sectionRestrictionOverBase (g ≫ f) M
      ((TopologicalSpace.Opens.map g.base).map (homOfLE h)).le
      (pushforwardSectionsEquiv g f M V x) := rfl

#print axioms pushforwardSectionsEquiv
#print axioms pushforwardSectionsEquiv_res
end AlgebraicGeometry.Scheme.Modules
