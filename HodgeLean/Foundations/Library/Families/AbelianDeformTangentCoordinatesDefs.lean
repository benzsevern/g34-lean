module

public import HodgeLean.Foundations.Library.Families.AbelianDeformDoublingComparisonDefs
public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyDefs
public import HodgeLean.Foundations.Library.Families.AbelianDeformAffineCoordinatesProofs
public import HodgeLean.Ported.Stacks.StacksFrontier.CategoryTheory.Sites.CechComplex
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.RingTheory.Flat.CategoryTheory

/-! # Translated tensor coordinates on closed-fibre preimages

Compatible derivations on an open whose closed-fibre preimage is affine carry
tensor coordinates, given on each affine open below it by the translated chart
coordinates of the descended derivation. The same holds for derivations along an
endomorphism on paired opens. This file records these coordinate conditions and
transports coordinate families to the all-tuples Čech complexes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformTangentCoordinates

open AbelianDeformGluing AbelianDeformMorphism AbelianDeformCohomology
open Stacks.CategoryTheory.CechComplex (inter inter_eq_iInf interMap)

universe u

attribute [local instance 1100] Preorder.smallCategory

local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom
local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π

/-- Tensor with a coefficient space over the residue field, then restrict scalars
to the base ring.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
noncomputable abbrev coefficientFunctor {k S : Type u} [Field k] [CommRing S] (ρ : S →+* k)
    (T : ModuleCat.{u} k) : ModuleCat.{u} k ⥤ ModuleCat.{u} S :=
  MonoidalCategory.tensorRight T ⋙ ModuleCat.restrictScalars ρ

instance coefficientFunctor_additive {k S : Type u} [Field k] [CommRing S] (ρ : S →+* k)
    (T : ModuleCat.{u} k) : (coefficientFunctor ρ T).Additive :=
  Functor.instAdditiveComp _ _

instance coefficientFunctor_preservesFiniteLimits {k S : Type u} [Field k] [CommRing S]
    (ρ : S →+* k) (T : ModuleCat.{u} k) : PreservesFiniteLimits (coefficientFunctor ρ T) :=
  comp_preservesFiniteLimits _ _

/-- A functor preserving finite products commutes with the all-tuples Čech complex
of a finite family.
Source: Stacks Project, Tag 01ED (Čech complex as a product over index tuples). -/
noncomputable def cechMapIso {k S : Type u} [CommRing k] [CommRing S]
    (M : ModuleCat.{u} k ⥤ ModuleCat.{u} S) [M.Additive] [PreservesFiniteProducts M]
    {V : Scheme.{u}} {Ix : Type u} [Finite Ix] (U : Ix → V.Opens)
    (Q : V.Opensᵒᵖ ⥤ ModuleCat.{u} k) :
    (M.mapHomologicalComplex (ComplexShape.up ℕ)).obj ((cechComplexFunctor U).obj Q) ≅
      (cechComplexFunctor U).obj (Q ⋙ M) := by
  let C := (cechComplexFunctor U).obj Q
  let D := (cechComplexFunctor U).obj (Q ⋙ M)
  let e (n : ℕ) : M.obj (C.X n) ≅ D.X n :=
    PreservesProduct.iso M (fun s : Fin (n + 1) → Ix => Q.obj (op (inter U s)))
  have hπ (n : ℕ) (s : Fin (n + 1) → Ix) :
      (e n).hom ≫ cechπ U (Q ⋙ M) n s = M.map (cechπ U Q n s) :=
    piComparison_comp_π _ _ _
  refine HomologicalComplex.Hom.isoOfComponents e (fun i j hij => ?_)
  obtain rfl : i + 1 = j := hij
  apply Stacks.CategoryTheory.CechComplex.hom_ext U (Q ⋙ M)
  intro s
  change ((e i).hom ≫ D.d i (i + 1)) ≫ cechπ U (Q ⋙ M) (i + 1) s =
    (M.map (C.d i (i + 1)) ≫ (e (i + 1)).hom) ≫ cechπ U (Q ⋙ M) (i + 1) s
  rw [Category.assoc, Stacks.CategoryTheory.CechComplex.d_comp_π, Preadditive.comp_sum,
    Category.assoc, hπ, ← Functor.map_comp, Stacks.CategoryTheory.CechComplex.d_comp_π,
    Functor.map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Preadditive.comp_zsmul, ← Category.assoc, hπ, Functor.map_zsmul, Functor.map_comp,
    Functor.comp_map]

/-- Componentwise isomorphisms compatible with every face restriction give an
isomorphism of all-tuples Čech complexes.
Source: Stacks Project, Tag 01ED (Čech complex as a product over index tuples). -/
noncomputable def cechIsoOfComponents {A : Type*} [Category A] [Preadditive A]
    [HasProducts.{u} A] {C C' : Type*} [Category C] [Category C'] [HasFiniteProducts C]
    [HasFiniteProducts C'] {Ix : Type u} (U : Ix → C) (U' : Ix → C') (P : Cᵒᵖ ⥤ A)
    (P' : C'ᵒᵖ ⥤ A)
    (e : ∀ (n : ℕ) (s : Fin (n + 1) → Ix), P.obj (op (inter U s)) ≅ P'.obj (op (inter U' s)))
    (he : ∀ (n : ℕ) (y : Fin (n + 2) → Ix) (i : Fin (n + 2)),
      P.map (interMap U y i.succAbove).op ≫ (e (n + 1) y).hom =
        (e n (y ∘ i.succAbove)).hom ≫ P'.map (interMap U' y i.succAbove).op) :
    (cechComplexFunctor U).obj P ≅ (cechComplexFunctor U').obj P' := by
  let f (n : ℕ) : ((cechComplexFunctor U).obj P).X n ≅ ((cechComplexFunctor U').obj P').X n :=
    { hom := Stacks.CategoryTheory.CechComplex.lift U' P' fun s => cechπ U P n s ≫ (e n s).hom
      inv := Stacks.CategoryTheory.CechComplex.lift U P fun s => cechπ U' P' n s ≫ (e n s).inv
      hom_inv_id := Stacks.CategoryTheory.CechComplex.hom_ext U P fun s => by
        rw [Category.assoc, Stacks.CategoryTheory.CechComplex.lift_comp_π,
          Stacks.CategoryTheory.CechComplex.lift_comp_π_assoc, Category.assoc, Iso.hom_inv_id,
          Category.comp_id, Category.id_comp]
      inv_hom_id := Stacks.CategoryTheory.CechComplex.hom_ext U' P' fun s => by
        rw [Category.assoc, Stacks.CategoryTheory.CechComplex.lift_comp_π,
          Stacks.CategoryTheory.CechComplex.lift_comp_π_assoc, Category.assoc, Iso.inv_hom_id,
          Category.comp_id, Category.id_comp] }
  have hπ (n : ℕ) (s : Fin (n + 1) → Ix) :
      (f n).hom ≫ cechπ U' P' n s = cechπ U P n s ≫ (e n s).hom :=
    Stacks.CategoryTheory.CechComplex.lift_comp_π _ _ _ _
  refine HomologicalComplex.Hom.isoOfComponents f (fun i j hij => ?_)
  obtain rfl : i + 1 = j := hij
  apply Stacks.CategoryTheory.CechComplex.hom_ext U' P'
  intro y
  rw [Category.assoc, Stacks.CategoryTheory.CechComplex.d_comp_π, Preadditive.comp_sum,
    Category.assoc, hπ, ← Category.assoc, Stacks.CategoryTheory.CechComplex.d_comp_π,
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, ← Category.assoc, hπ, Category.assoc,
    Category.assoc, he]

/-- A presheaf on a preorder sends parallel morphisms to the same map.
Source: Mathlib v4.36.0, `CategoryTheory.Preorder` (thin categories). -/
private theorem map_eq_of_preorder {C : Type*} [Preorder C] {A : Type*} [Category A] (P : Cᵒᵖ ⥤ A)
    {a b : Cᵒᵖ} (f g : a ⟶ b) : P.map f = P.map g := by
  rw [show f = g from Quiver.Hom.unop_inj (Subsingleton.elim _ _)]

/-- A square through a presheaf on a preorder commutes after composing parallel restrictions.
Source: Mathlib v4.36.0, `CategoryTheory.Preorder` (thin categories). -/
theorem comp_square_of_preorder {A : Type*} [Category A] {O : Type*} [Preorder O]
    (G : Oᵒᵖ ⥤ A) {p₁ p₂ : A} {o₁ o₂ o₃ o₄ : Oᵒᵖ} (f : p₁ ⟶ p₂) (ey : p₂ ⟶ G.obj o₁)
    (es : p₁ ⟶ G.obj o₂) (a : o₁ ⟶ o₃) (b : o₂ ⟶ o₄) (g : o₄ ⟶ o₃) (c : o₂ ⟶ o₁)
    (h : f ≫ ey = es ≫ G.map c) : f ≫ ey ≫ G.map a = (es ≫ G.map b) ≫ G.map g := by
  rw [← Category.assoc, h, Category.assoc, Category.assoc, ← G.map_comp, ← G.map_comp,
    map_eq_of_preorder G (c ≫ a) (b ≫ g)]

/-- Preimages of scheme morphisms commute with finite infima of opens.
Source: Mathlib v4.36.0, `TopologicalSpace.Opens.coe_iInf`. -/
private theorem preimage_iInf_of_finite {X Y : Scheme.{u}} (f : X ⟶ Y) {Ix : Type*} [Finite Ix]
    (U : Ix → Y.Opens) : f ⁻¹ᵁ (⨅ i, U i) = ⨅ i, f ⁻¹ᵁ U i := by
  refine TopologicalSpace.Opens.ext ?_
  simp only [TopologicalSpace.Opens.coe_iInf, Scheme.Hom.coe_preimage, Set.preimage_iInter]

/-- Preimages commute with the tuple intersections of a family of opens.
Source: Mathlib v4.36.0, `TopologicalSpace.Opens.coe_iInf`. -/
theorem preimage_inter {X Y : Scheme.{u}} (f : X ⟶ Y) {Ix : Type u} (U : Ix → Y.Opens)
    {n : ℕ} (s : Fin n → Ix) : f ⁻¹ᵁ inter U s = inter (fun i => f ⁻¹ᵁ U i) s := by
  rw [inter_eq_iInf, inter_eq_iInf]
  exact preimage_iInf_of_finite f _

/-- On a separated closed fibre, every tuple intersection of the preimage cover is affine.
Source: Mathlib v4.36.0, `AlgebraicGeometry.IsAffineOpen.iInf`. -/
theorem isAffineOpen_preimage_inter {X₀ X : Scheme.{u}} [X₀.IsSeparated] (φ : X₀ ⟶ X)
    (hAffine : ∀ U : X.Opens, IsAffineOpen U → IsAffineOpen (φ ⁻¹ᵁ U))
    (K : X.OrderedAffineCover) {n : ℕ} (s : Fin (n + 1) → K.ι) :
    IsAffineOpen (φ ⁻¹ᵁ inter K.U s) := by
  rw [preimage_inter, inter_eq_iInf]
  exact IsAffineOpen.iInf fun a => hAffine _ (K.isAffineOpen (s a))

section Families

variable {k S : Type u} [Field k] [CommRing S]

/-- Coordinate isomorphisms for compatible derivations on the opens whose
closed-fibre preimage is affine.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
abbrev DerivationCoordinateFamily (ρ : S →+* k) (T : ModuleCat.{u} k)
    (X₀ : Over (Spec (CommRingCat.of k))) {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of S))
    (I : Type u) [AddCommGroup I] [Module S I] (φ : X₀.left ⟶ X) :=
  ∀ W : X.Opens, IsAffineOpen (φ ⁻¹ᵁ W) →
    ((derivationPresheaf p I).obj (op W) ≅
      (coefficientFunctor ρ T).obj ((structureSections X₀).obj (op (φ ⁻¹ᵁ W))))

/-- Naturality of a derivation coordinate family under restriction of opens.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
abbrev DerivationCoordinateFamily.Natural {ρ : S →+* k} {T : ModuleCat.{u} k}
    {X₀ : Over (Spec (CommRingCat.of k))} {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of S)}
    {I : Type u} [AddCommGroup I] [Module S I] {φ : X₀.left ⟶ X}
    (e : DerivationCoordinateFamily ρ T X₀ p I φ) : Prop :=
  ∀ (W W' : X.Opens) (f : W' ⟶ W) (hW : IsAffineOpen (φ ⁻¹ᵁ W))
    (hW' : IsAffineOpen (φ ⁻¹ᵁ W')),
    (derivationPresheaf p I).map f.op ≫ (e W' hW').hom =
      (e W hW).hom ≫ (coefficientFunctor ρ T).map
        ((structureSections X₀).map (homOfLE (φ.preimage_mono (leOfHom f))).op)

/-- Coordinate isomorphisms for derivations along an endomorphism on the paired
opens whose source lies over the target and has affine closed-fibre preimage.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
abbrev AlongCoordinateFamily (ρ : S →+* k) (T : ModuleCat.{u} k)
    (X₀ : Over (Spec (CommRingCat.of k))) {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of S))
    (I : Type u) [AddCommGroup I] [Module S I] (φ : X₀.left ⟶ X) (m : X ⟶ X) :=
  ∀ W : X.Opens × X.Opens, W.1 ≤ m ⁻¹ᵁ W.2 → IsAffineOpen (φ ⁻¹ᵁ W.1) →
    ((derivationsAlongPresheaf (p := p) (q := p) m I).obj (op W) ≅
      (coefficientFunctor ρ T).obj ((structureSections X₀).obj (op (φ ⁻¹ᵁ W.1))))

/-- Naturality of an along-coordinate family under restriction of paired opens.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
abbrev AlongCoordinateFamily.Natural {ρ : S →+* k} {T : ModuleCat.{u} k}
    {X₀ : Over (Spec (CommRingCat.of k))} {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of S)}
    {I : Type u} [AddCommGroup I] [Module S I] {φ : X₀.left ⟶ X} {m : X ⟶ X}
    (e : AlongCoordinateFamily ρ T X₀ p I φ m) : Prop :=
  ∀ (W W' : X.Opens × X.Opens) (hle : W' ≤ W) (h : W.1 ≤ m ⁻¹ᵁ W.2)
    (h' : W'.1 ≤ m ⁻¹ᵁ W'.2) (hW : IsAffineOpen (φ ⁻¹ᵁ W.1))
    (hW' : IsAffineOpen (φ ⁻¹ᵁ W'.1)),
    (derivationsAlongPresheaf (p := p) (q := p) m I).map
        (@Quiver.Hom.op _ (Preorder.smallCategory (X.Opens × X.Opens)).toQuiver W' W
          (homOfLE hle)) ≫ (e W' h' hW').hom =
      (e W h hW).hom ≫ (coefficientFunctor ρ T).map
        ((structureSections X₀).map (homOfLE (φ.preimage_mono (monotone_fst hle))).op)

/-- Transport a natural derivation coordinate family to the Čech complexes of a
cover and of its closed-fibre preimage.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
noncomputable def derivationCechIso (ρ : S →+* k) (T : ModuleCat.{u} k)
    (X₀ : Over (Spec (CommRingCat.of k))) [X₀.left.IsSeparated] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of S)) (I : Type u) [AddCommGroup I] [Module S I]
    (φ : X₀.left ⟶ X) (hAffine : ∀ U : X.Opens, IsAffineOpen U → IsAffineOpen (φ ⁻¹ᵁ U))
    (K : X.OrderedAffineCover) (e : DerivationCoordinateFamily ρ T X₀ p I φ)
    (he : e.Natural) :
    derivationCech p I K ≅ ((coefficientFunctor ρ T).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (structureCech X₀ (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K)) := by
  let M := coefficientFunctor ρ T
  let K₀ := AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K
  let c (n : ℕ) (s : Fin (n + 1) → K.ι) :
      (derivationPresheaf p I).obj (op (inter K.U s)) ≅
        (structureSections X₀ ⋙ M).obj (op (inter K₀.U s)) :=
    e _ (isAffineOpen_preimage_inter φ hAffine K s) ≪≫
      M.mapIso ((structureSections X₀).mapIso (eqToIso (preimage_inter φ K.U s).symm).op)
  refine cechIsoOfComponents K.U K₀.U (derivationPresheaf p I) (structureSections X₀ ⋙ M) c
    (fun n y i => ?_) ≪≫ (cechMapIso M K₀.U (structureSections X₀)).symm
  have h := he _ _ (interMap K.U y i.succAbove)
    (isAffineOpen_preimage_inter φ hAffine K (y ∘ i.succAbove))
    (isAffineOpen_preimage_inter φ hAffine K y)
  exact comp_square_of_preorder (structureSections X₀ ⋙ M) _ _ _
    (eqToIso (preimage_inter φ K.U y).symm).op.hom
    (eqToIso (preimage_inter φ K.U (y ∘ i.succAbove)).symm).op.hom _ _ h

/-- The paired tuple intersections of a morphism cover lie over their target parts.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem inter_opens_le_preimage {X : Scheme.{u}} {m : X ⟶ X} {K : X.OrderedAffineCover}
    (F : MorphismCover m K K) {n : ℕ} (s : Fin (n + 1) → F.cover.ι) :
    (inter F.opens s).1 ≤ m ⁻¹ᵁ (inter F.opens s).2 := by
  rw [inter_eq_iInf, Prod.fst_iInf, Prod.snd_iInf, preimage_iInf_of_finite]
  exact iInf_mono fun a => F.le_preimage (s a)

/-- The source parts of paired tuple intersections pull back to the preimage cover.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem preimage_inter_opens_fst {X₀ X : Scheme.{u}} (φ : X₀ ⟶ X) {m : X ⟶ X}
    {K : X.OrderedAffineCover} (F : MorphismCover m K K) {n : ℕ} (s : Fin (n + 1) → F.cover.ι) :
    φ ⁻¹ᵁ (inter F.opens s).1 = inter (fun i => φ ⁻¹ᵁ F.cover.U i) s := by
  rw [inter_eq_iInf, Prod.fst_iInf, inter_eq_iInf]
  exact preimage_iInf_of_finite φ _

/-- Transport a natural along-coordinate family to the Čech complexes of a
morphism cover and of the closed-fibre preimage of its source cover.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
noncomputable def morphismCechIso (ρ : S →+* k) (T : ModuleCat.{u} k)
    (X₀ : Over (Spec (CommRingCat.of k))) [X₀.left.IsSeparated] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of S)) (I : Type u) [AddCommGroup I] [Module S I]
    (φ : X₀.left ⟶ X) (hAffine : ∀ U : X.Opens, IsAffineOpen U → IsAffineOpen (φ ⁻¹ᵁ U))
    (m : X ⟶ X) {K : X.OrderedAffineCover} (F : MorphismCover m K K)
    (e : AlongCoordinateFamily ρ T X₀ p I φ m) (he : e.Natural) :
    morphismCech (p := p) (q := p) m I F ≅
      ((coefficientFunctor ρ T).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (structureCech X₀
          (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover)) := by
  let M := coefficientFunctor ρ T
  let F₀ := AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover
  have hAff (n : ℕ) (s : Fin (n + 1) → F.cover.ι) :
      IsAffineOpen (φ ⁻¹ᵁ (inter F.opens s).1) := by
    rw [preimage_inter_opens_fst, inter_eq_iInf]
    exact IsAffineOpen.iInf fun a => hAffine _ (F.cover.isAffineOpen (s a))
  let c (n : ℕ) (s : Fin (n + 1) → F.cover.ι) :
      (derivationsAlongPresheaf (p := p) (q := p) m I).obj (op (inter F.opens s)) ≅
        (structureSections X₀ ⋙ M).obj (op (inter F₀.U s)) :=
    e _ (inter_opens_le_preimage F s) (hAff n s) ≪≫
      M.mapIso ((structureSections X₀).mapIso (eqToIso (preimage_inter_opens_fst φ F s).symm).op)
  refine cechIsoOfComponents F.opens F₀.U (derivationsAlongPresheaf (p := p) (q := p) m I)
    (structureSections X₀ ⋙ M) c (fun n y i => ?_) ≪≫
      (cechMapIso M F₀.U (structureSections X₀)).symm
  have h := he _ _ (leOfHom (interMap F.opens y i.succAbove))
    (inter_opens_le_preimage F (y ∘ i.succAbove)) (inter_opens_le_preimage F y)
    (hAff n (y ∘ i.succAbove)) (hAff (n + 1) y)
  exact comp_square_of_preorder (structureSections X₀ ⋙ M) _ _ _
    (eqToIso (preimage_inter_opens_fst φ F y).symm).op.hom
    (eqToIso (preimage_inter_opens_fst φ F (y ∘ i.succAbove)).symm).op.hom _ _ h

end Families

section Predicates

variable {k S : Type u} [Field k] [CommRing S] [Algebra k S]

/-- A natural derivation coordinate family is given on every affine open below an
open by the translated chart coordinates of the descended derivation. The
descent is characterized through the coefficient map normalized on elementary
tensors and the restriction of sections to the closed fibre.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
structure IsDerivationTensorCoordinates (ρ : S →ₐ[k] k) (I : Ideal S)
    (X₀ : CommGrp (Over (Spec (CommRingCat.of k)))) {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of S)) (φ : X₀.X.left ⟶ X)
    {U : X₀.X.left.Opens} (hU : IsAffineOpen U)
    (ε : letI := sectionAlg X₀.X.hom U; Γ(X₀.X.left, U) →ₐ[k] k)
    (hunit : letI := sectionAlg X₀.X.hom U
      ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := AbelianDeformAffineCoordinatesProofs.commGroupOfPoints
          (AbelianDeformAffineCoordinatesProofs.affineOver k A) X₀
        AbelianDeformAffineCoordinatesProofs.affineOverMap ((Algebra.ofId k A).comp ε) ≫
          AbelianDeformAffineCoordinatesProofs.affineOpenOver X₀.X hU = 1)
    (coordinates : letI := sectionAlg X₀.X.hom U
      AugmentationDerivationCoordinates (I := I) ε)
    (e : letI := sectionAlg X₀.X.hom U
      DerivationCoordinateFamily (ρ : S →+* k) coordinates.coefficients X₀.X p I φ) :
    Prop where
  natural : e.Natural
  chart : ∀ (W : X.Opens) (hW : IsAffineOpen (φ ⁻¹ᵁ W)) (V : X.Opens) (hVW : V ≤ W)
      (hV : IsAffineOpen V) (hV₀ : IsAffineOpen (φ ⁻¹ᵁ V)),
    letI := sectionAlg X₀.X.hom U
    letI := sectionAlg p V
    letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ V)
    ∀ (c : Γ(X, V) ⊗[S] I →+ Γ(X₀.X.left, φ ⁻¹ᵁ V) ⊗[k] I),
      (∀ a i, c (a ⊗ₜ[S] i) = (φ.appLE V (φ ⁻¹ᵁ V) le_rfl).hom a ⊗ₜ[k] i) →
      ∀ (D : derivationsOn p I W)
        (d : Derivation k Γ(X₀.X.left, φ ⁻¹ᵁ V) (Γ(X₀.X.left, φ ⁻¹ᵁ V) ⊗[k] I)),
        (∀ a, d ((φ.appLE V (φ ⁻¹ᵁ V) le_rfl).hom a) = c (D.val ⟨V, hVW, hV⟩ a)) →
        coordinates.equiv Γ(X₀.X.left, φ ⁻¹ᵁ V)
            (((coefficientFunctor (ρ : S →+* k) coordinates.coefficients).map
              ((structureSections X₀.X).map (homOfLE (φ.preimage_mono hVW)).op)).hom
                ((e W hW).hom.hom D)) =
          AbelianDeformAffineCoordinatesProofs.translatedAffineChartCoordinates X₀
            (AbelianDeformAffineCoordinatesProofs.affineOpenOver X₀.X hU) ε
            (hunit Γ(X₀.X.left, φ ⁻¹ᵁ V))
            (AbelianDeformAffineCoordinatesProofs.affineOpenOver X₀.X hV₀) d

/-- A natural along-coordinate family is given on every affine pair below a paired
open by the translated chart coordinates of the descended derivation along the
closed-fibre endomorphism, on the target chart.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
structure IsAlongTensorCoordinates (ρ : S →ₐ[k] k) (I : Ideal S)
    (X₀ : CommGrp (Over (Spec (CommRingCat.of k)))) {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of S)) (φ : X₀.X.left ⟶ X) (m : X ⟶ X) (m₀ : X₀.X ⟶ X₀.X)
    {U : X₀.X.left.Opens} (hU : IsAffineOpen U)
    (ε : letI := sectionAlg X₀.X.hom U; Γ(X₀.X.left, U) →ₐ[k] k)
    (hunit : letI := sectionAlg X₀.X.hom U
      ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := AbelianDeformAffineCoordinatesProofs.commGroupOfPoints
          (AbelianDeformAffineCoordinatesProofs.affineOver k A) X₀
        AbelianDeformAffineCoordinatesProofs.affineOverMap ((Algebra.ofId k A).comp ε) ≫
          AbelianDeformAffineCoordinatesProofs.affineOpenOver X₀.X hU = 1)
    (coordinates : letI := sectionAlg X₀.X.hom U
      AugmentationDerivationCoordinates (I := I) ε)
    (e : letI := sectionAlg X₀.X.hom U
      AlongCoordinateFamily (ρ : S →+* k) coordinates.coefficients X₀.X p I φ m) :
    Prop where
  natural : e.Natural
  chart : ∀ (W : X.Opens × X.Opens) (hW : W.1 ≤ m ⁻¹ᵁ W.2) (hW₀ : IsAffineOpen (φ ⁻¹ᵁ W.1))
      (P : AffinePair m W) (ht : IsAffineOpen (φ ⁻¹ᵁ P.target))
      (h₀ : φ ⁻¹ᵁ P.source ≤ m₀.left ⁻¹ᵁ (φ ⁻¹ᵁ P.target)),
    letI := sectionAlg X₀.X.hom U
    letI := sectionAlg p P.source
    letI := sectionAlg p P.target
    letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ P.source)
    letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ P.target)
    let q := pullSections m₀.left m₀.w h₀
    letI : Algebra Γ(X₀.X.left, φ ⁻¹ᵁ P.target) Γ(X₀.X.left, φ ⁻¹ᵁ P.source) :=
      q.toRingHom.toAlgebra
    letI : IsScalarTower k Γ(X₀.X.left, φ ⁻¹ᵁ P.target) Γ(X₀.X.left, φ ⁻¹ᵁ P.source) :=
      IsScalarTower.of_algHom q
    ∀ (c : Γ(X, P.source) ⊗[S] I →+ Γ(X₀.X.left, φ ⁻¹ᵁ P.source) ⊗[k] I),
      (∀ a i, c (a ⊗ₜ[S] i) = (φ.appLE P.source (φ ⁻¹ᵁ P.source) le_rfl).hom a ⊗ₜ[k] i) →
      ∀ (D : derivationsAlongOn (p := p) (q := p) m I W)
        (d : Derivation k Γ(X₀.X.left, φ ⁻¹ᵁ P.target) (Γ(X₀.X.left, φ ⁻¹ᵁ P.source) ⊗[k] I)),
        (∀ a, d ((φ.appLE P.target (φ ⁻¹ᵁ P.target) le_rfl).hom a) = c ((D.val P).val a)) →
        coordinates.equiv Γ(X₀.X.left, φ ⁻¹ᵁ P.source)
            (((coefficientFunctor (ρ : S →+* k) coordinates.coefficients).map
              ((structureSections X₀.X).map (homOfLE (φ.preimage_mono P.le_source)).op)).hom
                ((e W hW hW₀).hom.hom D)) =
          AbelianDeformAffineCoordinatesProofs.translatedAffineChartCoordinates X₀
            (AbelianDeformAffineCoordinatesProofs.affineOpenOver X₀.X hU) ε
            (hunit Γ(X₀.X.left, φ ⁻¹ᵁ P.source))
            (AbelianDeformAffineCoordinatesProofs.affineOpenOver X₀.X ht) d

end Predicates

end HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformTangentCoordinates
