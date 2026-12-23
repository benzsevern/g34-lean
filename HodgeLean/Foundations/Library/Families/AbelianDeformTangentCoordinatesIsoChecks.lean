module

public import HodgeLean.Foundations.Library.Families.AbelianDeformTangentCoordinatesDefs

/-! # Components of the Čech isomorphisms of translated tensor coordinates

Evaluation of the four Čech isomorphisms of `AbelianDeformTangentCoordinatesDefs`
at a single index tuple: the projection of the image of a cochain onto the factor
of a tuple is the component isomorphism at the tuple intersection, followed by the
transport along the equality of the preimage of the intersection with the
intersection of the preimages. With identity components, the assembled
isomorphism is the identity.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformTangentCoordinatesIsoChecks

open AbelianDeformGluing AbelianDeformMorphism AbelianDeformCohomology AbelianDeformTangentCoordinates
open Stacks.CategoryTheory.CechComplex (inter interMap)

universe u

attribute [local instance 1100] Preorder.smallCategory

local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π

/-- The degree `n` component of `cechMapIso`, projected to the factor of a tuple,
is the image of the projection under the functor. -/
@[reassoc]
theorem cechMapIso_hom_f_comp_π {k S : Type u} [CommRing k] [CommRing S]
    (M : ModuleCat.{u} k ⥤ ModuleCat.{u} S) [M.Additive] [PreservesFiniteProducts M]
    {V : Scheme.{u}} {Ix : Type u} [Finite Ix] (U : Ix → V.Opens)
    (Q : V.Opensᵒᵖ ⥤ ModuleCat.{u} k) (n : ℕ) (s : Fin (n + 1) → Ix) :
    (cechMapIso M U Q).hom.f n ≫ cechπ U (Q ⋙ M) n s = M.map (cechπ U Q n s) :=
  piComparison_comp_π _ _ _

/-- The inverse of `cechMapIso`, followed by the image of the projection, is the
projection of the composite presheaf. -/
@[reassoc]
theorem cechMapIso_inv_f_comp_map_π {k S : Type u} [CommRing k] [CommRing S]
    (M : ModuleCat.{u} k ⥤ ModuleCat.{u} S) [M.Additive] [PreservesFiniteProducts M]
    {V : Scheme.{u}} {Ix : Type u} [Finite Ix] (U : Ix → V.Opens)
    (Q : V.Opensᵒᵖ ⥤ ModuleCat.{u} k) (n : ℕ) (s : Fin (n + 1) → Ix) :
    (cechMapIso M U Q).inv.f n ≫ M.map (cechπ U Q n s) = cechπ U (Q ⋙ M) n s := by
  rw [← cechMapIso_hom_f_comp_π, ← Category.assoc, ← HomologicalComplex.comp_f, Iso.inv_hom_id,
    HomologicalComplex.id_f, Category.id_comp]

/-- The degree `n` component of `cechIsoOfComponents`, projected to the factor of a
tuple, is the projection followed by the component isomorphism at the tuple. -/
@[reassoc]
theorem cechIsoOfComponents_hom_f_comp_π {A : Type*} [Category A] [Preadditive A]
    [HasProducts.{u} A] {C C' : Type*} [Category C] [Category C'] [HasFiniteProducts C]
    [HasFiniteProducts C'] {Ix : Type u} (U : Ix → C) (U' : Ix → C') (P : Cᵒᵖ ⥤ A)
    (P' : C'ᵒᵖ ⥤ A)
    (e : ∀ (n : ℕ) (s : Fin (n + 1) → Ix), P.obj (op (inter U s)) ≅ P'.obj (op (inter U' s)))
    (he : ∀ (n : ℕ) (y : Fin (n + 2) → Ix) (i : Fin (n + 2)),
      P.map (interMap U y i.succAbove).op ≫ (e (n + 1) y).hom =
        (e n (y ∘ i.succAbove)).hom ≫ P'.map (interMap U' y i.succAbove).op)
    (n : ℕ) (s : Fin (n + 1) → Ix) :
    (cechIsoOfComponents U U' P P' e he).hom.f n ≫ cechπ U' P' n s =
      cechπ U P n s ≫ (e n s).hom :=
  Stacks.CategoryTheory.CechComplex.lift_comp_π _ _ _ _

/-- With identity components, `cechIsoOfComponents` is the identity isomorphism.
This evaluates the assembly on a concrete family without the projection formula. -/
theorem cechIsoOfComponents_refl {A : Type*} [Category A] [Preadditive A]
    [HasProducts.{u} A] {C : Type*} [Category C] [HasFiniteProducts C] {Ix : Type u}
    (U : Ix → C) (P : Cᵒᵖ ⥤ A) :
    cechIsoOfComponents U U P P (fun _ s => Iso.refl (P.obj (op (inter U s))))
        (fun _ _ _ => by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]) =
      Iso.refl ((cechComplexFunctor U).obj P) := by
  ext n : 2
  refine Stacks.CategoryTheory.CechComplex.hom_ext U P fun s => ?_
  simp only [cechIsoOfComponents_hom_f_comp_π, Iso.refl_hom, HomologicalComplex.id_f,
    Category.comp_id, Category.id_comp]

section Families

variable {k S : Type u} [Field k] [CommRing S]

/-- The degree `n` component of `derivationCechIso`, followed by the image of the
projection of the closed-fibre Čech complex at a tuple, is the projection of the
derivation complex, then the coordinate isomorphism on the tuple intersection,
then the transport to the intersection of the preimages. -/
theorem derivationCechIso_hom_f_comp_π (ρ : S →+* k) (T : ModuleCat.{u} k)
    (X₀ : Over (Spec (CommRingCat.of k))) [X₀.left.IsSeparated] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of S)) (I : Type u) [AddCommGroup I] [Module S I]
    (φ : X₀.left ⟶ X) (hAffine : ∀ U : X.Opens, IsAffineOpen U → IsAffineOpen (φ ⁻¹ᵁ U))
    (K : X.OrderedAffineCover) (e : DerivationCoordinateFamily ρ T X₀ p I φ)
    (he : e.Natural) (n : ℕ) (s : Fin (n + 1) → K.ι) :
    (derivationCechIso ρ T X₀ p I φ hAffine K e he).hom.f n ≫
        (coefficientFunctor ρ T).map (cechπ
          (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K).U
          (structureSections X₀) n s) =
      cechπ K.U (derivationPresheaf p I) n s ≫
        (e _ (isAffineOpen_preimage_inter φ hAffine K s)).hom ≫
          (coefficientFunctor ρ T).map
            ((structureSections X₀).map (eqToHom (preimage_inter φ K.U s).symm).op) := by
  change ((cechIsoOfComponents K.U
      (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K).U
      (derivationPresheaf p I) (structureSections X₀ ⋙ coefficientFunctor ρ T) _ _).hom.f n ≫
      (cechMapIso (coefficientFunctor ρ T)
        (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K).U
        (structureSections X₀)).inv.f n) ≫ _ = _
  exact (Category.assoc _ _ _).trans ((whisker_eq _ (cechMapIso_inv_f_comp_map_π _ _ _ n s)).trans
    (cechIsoOfComponents_hom_f_comp_π _ _ _ _ _ _ n s))

/-- The degree `n` component of `morphismCechIso`, followed by the image of the
projection of the closed-fibre Čech complex at a tuple, is the projection of the
morphism complex, then the along-coordinate isomorphism on the paired tuple
intersection, then the transport to the intersection of the preimages. -/
theorem morphismCechIso_hom_f_comp_π (ρ : S →+* k) (T : ModuleCat.{u} k)
    (X₀ : Over (Spec (CommRingCat.of k))) [X₀.left.IsSeparated] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of S)) (I : Type u) [AddCommGroup I] [Module S I]
    (φ : X₀.left ⟶ X) (hAffine : ∀ U : X.Opens, IsAffineOpen U → IsAffineOpen (φ ⁻¹ᵁ U))
    (m : X ⟶ X) {K : X.OrderedAffineCover} (F : MorphismCover m K K)
    (e : AlongCoordinateFamily ρ T X₀ p I φ m) (he : e.Natural) (n : ℕ)
    (s : Fin (n + 1) → F.cover.ι) (hs : IsAffineOpen (φ ⁻¹ᵁ (inter F.opens s).1)) :
    (morphismCechIso ρ T X₀ p I φ hAffine m F e he).hom.f n ≫
        (coefficientFunctor ρ T).map (cechπ
          (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover).U
          (structureSections X₀) n s) =
      cechπ F.opens (derivationsAlongPresheaf (p := p) (q := p) m I) n s ≫
        (e _ (inter_opens_le_preimage F s) hs).hom ≫
          (coefficientFunctor ρ T).map
            ((structureSections X₀).map (eqToHom (preimage_inter_opens_fst φ F s).symm).op) := by
  change ((cechIsoOfComponents F.opens
      (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover).U
      (derivationsAlongPresheaf (p := p) (q := p) m I) (structureSections X₀ ⋙ coefficientFunctor ρ T) _ _).hom.f n ≫
      (cechMapIso (coefficientFunctor ρ T)
        (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover).U
        (structureSections X₀)).inv.f n) ≫ _ = _
  exact (Category.assoc _ _ _).trans ((whisker_eq _ (cechMapIso_inv_f_comp_map_π _ _ _ n s)).trans
    (cechIsoOfComponents_hom_f_comp_π _ _ _ _ _ _ n s))

end Families

#print axioms cechMapIso_hom_f_comp_π
#print axioms cechMapIso_inv_f_comp_map_π
#print axioms cechIsoOfComponents_hom_f_comp_π
#print axioms cechIsoOfComponents_refl
#print axioms derivationCechIso_hom_f_comp_π
#print axioms morphismCechIso_hom_f_comp_π

end HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformTangentCoordinatesIsoChecks
