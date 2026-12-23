module

public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyDefs
public import HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObjDefs
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisationRosati
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_exists_tangentPoints_equiv_linearMap_cotangentSpace
public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawTranslate
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Descent.GlueOfCocycle
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The closed-fibre tangent and the logarithmic derivative of a line in Čech coordinates. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian NeronModelInfra
open Stacks.CategoryTheory.CechComplex (inter interπ)

namespace HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation

open Scheme.Modules.GlueOfCocycle (rO)
open AbelianDeformCohomology (structureCech structureSections)

universe u

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)
local notation "t" => SquareZero.toBase k k

/-- The scalar map to the stalk at the identity of the closed fibre.
Source: G34 v1.5 §2.1 (closed-fibre tangent, checked against source).
Coordinates: FLT port at 6e837e75, `Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace`. -/
abbrev identityStalkAlgebra (X : Over B) (G : RelativeGroupLaw k X.hom) :
    Algebra k (X.left.presheaf.stalk (((G.one (𝟙 B)).val).base (IsLocalRing.closedPoint k))) :=
  ((X.left.presheaf.germ ⊤ (((G.one (𝟙 B)).val).base (IsLocalRing.closedPoint k)) trivial).hom.comp
    (X.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)).toAlgebra

/-- The tangent space at the identity, in cotangent-dual coordinates.
Source: G34 v1.5 §2.1 (closed-fibre tangent, checked against source).
Coordinates: FLT port at 6e837e75, `Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace`. -/
abbrev Lie (X : Over B) (G : RelativeGroupLaw k X.hom) :=
  letI := identityStalkAlgebra X G
  IsLocalRing.CotangentSpace (X.left.presheaf.stalk (((G.one (𝟙 B)).val).base (IsLocalRing.closedPoint k))) →ₗ[k] k

/-- The dual-number point corresponding to the indicated cotangent-dual coordinate.
Source: G34 v1.5 §2.1 (closed-fibre tangent, checked against source).
Coordinates: FLT port at 6e837e75, `Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace`. -/
def tangentPoint (X : Over B) (G : RelativeGroupLaw k X.hom) :
    Lie X G ≃ TangentPoints X.hom ((G.one (𝟙 B)).val) k :=
  let γ := Classical.choose
    (Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace X.hom ((G.one (𝟙 B)).val) (G.one (𝟙 B)).2)
  (γ k).symm

/-- Pull back the dual-number generator to an open of the split thickening. -/
def epsilonSection (X : Over B) (U : (pullback X.hom t).Opens) :
    Γ(pullback X.hom t, U) :=
  rO (le_top : U ≤ ⊤)
    ((pullback.snd X.hom t).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k k))).inv.hom
      (TrivSqZeroExt.inr 1)))

/-- Čech coordinates for the infinitesimal translation difference of a line.
On each overlap, the translated transition unit divided by the original one
is one plus epsilon times the indicated cocycle coefficient. -/
structure TranslationCocycle (X : Over B) (G : RelativeGroupLaw k X.hom)
    {K : X.left.OrderedAffineCover} (g : Scheme.Modules.UnitCocycle K.U) where
  cycles : Lie X G →ₗ[k] (structureCech X K).cycles 1
  opens_eq (v : Lie X G) (U : X.left.Opens) :
    let p := tangentPoint X G v
    (pullback.fst X.hom t) ⁻¹ᵁ U = G.mulRight t ⟨p.val, p.property.1⟩ ⁻¹ᵁ U
  on_overlap (v : Lie X G) (ij : Fin 2 → K.ι) :
    let p := tangentPoint X G v
    let proj := pullback.fst X.hom t
    let tr := G.mulRight t ⟨p.val, p.property.1⟩
    let U := inter K.U ij
    let V := proj ⁻¹ᵁ U
    let unit := rO (le_inf (leOfHom (interπ K.U ij 0)) (leOfHom (interπ K.U ij 1)))
      (g.u (ij 0) (ij 1))
    let c := (Stacks.CategoryTheory.CechComplex.π K.U (structureSections X) 1 ij).hom
      (((structureCech X K).iCycles 1).hom (cycles v))
    (tr.appLE U V (opens_eq v U).le).hom unit =
      (1 + epsilonSection X V * (proj.app U).hom c) * (proj.app U).hom unit

/-- The closed-fibre class of the logarithmic derivative. -/
abbrev TranslationCocycle.onH {X : Over B} {G : RelativeGroupLaw k X.hom}
    {K : X.left.OrderedAffineCover} {g : Scheme.Modules.UnitCocycle K.U}
    (C : TranslationCocycle X G g) :
    Lie X G →ₗ[k] (structureCech X K).homology 1 :=
  ((structureCech X K).homologyπ 1).hom ∘ₗ C.cycles

/-- Factorization through the stabilizer represents the port's translation
condition on every test scheme over the closed field. -/
def RepresentsStabilizer {X : Over B} (G : RelativeGroupLaw k X.hom)
    (L : X.left.Modules) {S : Scheme.{u}} (i : S ⟶ X.left) : Prop :=
  ∀ (T : Scheme.{u}) (p : T ⟶ B) (x : SchemeHomOver p X.hom),
    G.IsInStabilizer L p x ↔ ∃ lift : T ⟶ S, lift ≫ i = x.1

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The standard open of projective matrix space where the determinant is
invertible, in its affine presentation. -/
abbrev projectiveLinearScheme (k : Type u) [Field k] (n : ℕ) : Scheme.{u} :=
  Spec (CommRingCat.of (HomogeneousLocalization.Away
    (MvPolynomial.homogeneousSubmodule (Fin n × Fin n) k)
    (Matrix.det (fun i j : Fin n => MvPolynomial.X (i, j)))))

example (X : Over B) (G : RelativeGroupLaw k X.hom) (v : Lie X G) :
    SquareZero.basePoint k k ≫ (tangentPoint X G v).val = (G.one (𝟙 B)).val :=
  (tangentPoint X G v).property.2

example (n : ℕ) : IsAffine (projectiveLinearScheme k n) := inferInstance

#print axioms identityStalkAlgebra
#print axioms tangentPoint
#print axioms epsilonSection
#print axioms RepresentsStabilizer
#print axioms projectiveLinearScheme

end HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation
