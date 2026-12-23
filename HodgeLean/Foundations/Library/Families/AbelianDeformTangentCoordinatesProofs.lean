module

public import HodgeLean.Foundations.Library.Families.AbelianDeformTangentCoordinatesDefs
public import HodgeLean.Foundations.Library.Families.AbelianDeformTangentCoordinatesGlue
public import HodgeLean.Foundations.Library.Families.AbelianDeformTangentCoordinatesAlongGlue
public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorFacesStepsDefs
import all HodgeLean.Foundations.Library.Families.AbelianDeformTangentCoordinatesDefs
import all HodgeLean.Foundations.Library.Families.AbelianDeformTangentCoordinatesGlue
import all HodgeLean.Foundations.Library.Families.AbelianDeformTangentCoordinatesAlongGlue

/-! # Proofs for translated tensor coordinates

Proofs for the coordinate families on closed-fibre preimages and for the
Čech face identities of doubling. The faces are stated for a closed-fibre endomorphism `m₀`
with a coefficient form `τ` of its differential; doubling is the case `m₀ = dbl`, `τ = 2 • 𝟙`.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformTangentCoordinates

open AbelianDeformGluing AbelianDeformMorphism AbelianDeformCohomology

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "dbl[" X "]" => CategoryTheory.CartesianMonoidalCategory.lift (𝟙 X) (𝟙 X) ≫ μ[X]
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom

theorem exists_closedFibre_derivationsOn_tensorCoordinates_aux
    {k S : Type u} [Field k] [CommRing S] [Algebra k S]
    (ρ : S →ₐ[k] k) (I : Ideal S) (hI : I * RingHom.ker ρ.toRingHom = ⊥)
    (X₀ : CommGrp (Over (Spec (CommRingCat.of k)))) {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of S)) (φ : X₀.X.left ⟶ X)
    (hφ : IsPullback φ X₀.X.hom p (σ[(ρ : S →+* k)]))
    {U : X₀.X.left.Opens} (hU : IsAffineOpen U)
    (ε : letI := sectionAlg X₀.X.hom U; Γ(X₀.X.left, U) →ₐ[k] k)
    (hunit : letI := sectionAlg X₀.X.hom U
      ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := AbelianDeformAffineCoordinatesProofs.commGroupOfPoints
          (AbelianDeformAffineCoordinatesProofs.affineOver k A) X₀
        AbelianDeformAffineCoordinatesProofs.affineOverMap ((Algebra.ofId k A).comp ε) ≫
          AbelianDeformAffineCoordinatesProofs.affineOpenOver X₀.X hU = 1)
    (coordinates : letI := sectionAlg X₀.X.hom U
      AugmentationDerivationCoordinates (I := I) ε) :
    letI := sectionAlg X₀.X.hom U
    ∃ e : DerivationCoordinateFamily (ρ : S →+* k) coordinates.coefficients X₀.X p I φ,
      IsDerivationTensorCoordinates ρ I X₀ p φ hU ε hunit coordinates e := by
  letI := sectionAlg X₀.X.hom U
  exact ⟨AbelianDeformTangentCoordinatesGlue.derivationTensorFamily ρ I hI X₀ p φ hφ hU ε hunit
      coordinates,
    AbelianDeformTangentCoordinatesGlue.derivationTensorFamily_natural ρ I hI X₀ p φ hφ hU ε hunit
      coordinates,
    AbelianDeformTangentCoordinatesGlue.derivationTensorFamily_chart ρ I hI X₀ p φ hφ hU ε hunit
      coordinates⟩

theorem exists_closedFibre_derivationsAlongOn_tensorCoordinates_aux
    {k S : Type u} [Field k] [CommRing S] [Algebra k S]
    (ρ : S →ₐ[k] k) (I : Ideal S) (hI : I * RingHom.ker ρ.toRingHom = ⊥)
    (X₀ : CommGrp (Over (Spec (CommRingCat.of k)))) {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of S)) (φ : X₀.X.left ⟶ X)
    (hφ : IsPullback φ X₀.X.hom p (σ[(ρ : S →+* k)]))
    (m : X ⟶ X) (hm : m ≫ p = p) (m₀ : X₀.X ⟶ X₀.X) (hm₀ : m₀.left ≫ φ = φ ≫ m)
    {U : X₀.X.left.Opens} (hU : IsAffineOpen U)
    (ε : letI := sectionAlg X₀.X.hom U; Γ(X₀.X.left, U) →ₐ[k] k)
    (hunit : letI := sectionAlg X₀.X.hom U
      ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := AbelianDeformAffineCoordinatesProofs.commGroupOfPoints
          (AbelianDeformAffineCoordinatesProofs.affineOver k A) X₀
        AbelianDeformAffineCoordinatesProofs.affineOverMap ((Algebra.ofId k A).comp ε) ≫
          AbelianDeformAffineCoordinatesProofs.affineOpenOver X₀.X hU = 1)
    (coordinates : letI := sectionAlg X₀.X.hom U
      AugmentationDerivationCoordinates (I := I) ε) :
    letI := sectionAlg X₀.X.hom U
    ∃ e : AlongCoordinateFamily (ρ : S →+* k) coordinates.coefficients X₀.X p I φ m,
      IsAlongTensorCoordinates ρ I X₀ p φ m m₀ hU ε hunit coordinates e := by
  letI := sectionAlg X₀.X.hom U
  exact ⟨AbelianDeformTangentCoordinatesAlongGlue.alongTensorFamily ρ I hI X₀ p φ hφ m hm m₀ hm₀
      hU ε hunit coordinates,
    AbelianDeformTangentCoordinatesAlongGlue.alongTensorFamily_natural ρ I hI X₀ p φ hφ m hm m₀
      hm₀ hU ε hunit coordinates,
    AbelianDeformTangentCoordinatesAlongGlue.alongTensorFamily_chart ρ I hI X₀ p φ hφ m hm m₀ hm₀
      hU ε hunit coordinates⟩

section DoublingFaces

open Stacks.CategoryTheory.CechComplex (inter inter_eq_iInf interMap)
open AbelianDeformGeneratorFacesSteps (IsCoefficientDifferential)

attribute [local instance 1100] Preorder.smallCategory

local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π

private theorem cechIsoOfComponents_trans_hom_f_comp {k S : Type u} [CommRing k] [CommRing S]
    (M : ModuleCat.{u} k ⥤ ModuleCat.{u} S) [M.Additive] [PreservesFiniteProducts M]
    {C : Type*} [Category C] [HasFiniteProducts C] {V : Scheme.{u}} {Ix : Type u} [Finite Ix]
    (U : Ix → C) (U' : Ix → V.Opens) (P : Cᵒᵖ ⥤ ModuleCat.{u} S)
    (Q : V.Opensᵒᵖ ⥤ ModuleCat.{u} k)
    (e : ∀ (n : ℕ) (s : Fin (n + 1) → Ix),
      P.obj (op (inter U s)) ≅ (Q ⋙ M).obj (op (inter U' s)))
    (he : ∀ (n : ℕ) (y : Fin (n + 2) → Ix) (i : Fin (n + 2)),
      P.map (interMap U y i.succAbove).op ≫ (e (n + 1) y).hom =
        (e n (y ∘ i.succAbove)).hom ≫ (Q ⋙ M).map (interMap U' y i.succAbove).op)
    (n : ℕ) (s : Fin (n + 1) → Ix) :
    (cechIsoOfComponents U U' P (Q ⋙ M) e he ≪≫ (cechMapIso M U' Q).symm).hom.f n ≫
        M.map (cechπ U' Q n s) = cechπ U P n s ≫ (e n s).hom := by
  have hmap : (cechMapIso M U' Q).hom.f n ≫ cechπ U' (Q ⋙ M) n s = M.map (cechπ U' Q n s) :=
    piComparison_comp_π _ _ _
  have hinv : (cechMapIso M U' Q).inv.f n ≫ M.map (cechπ U' Q n s) = cechπ U' (Q ⋙ M) n s := by
    rw [← hmap, ← Category.assoc, ← HomologicalComplex.comp_f, Iso.inv_hom_id,
      HomologicalComplex.id_f, Category.id_comp]
  rw [Iso.trans_hom, Iso.symm_hom, HomologicalComplex.comp_f, Category.assoc, hinv]
  exact Stacks.CategoryTheory.CechComplex.lift_comp_π _ _ _ _

private theorem map_cechπ_ext {k S : Type u} [CommRing k] [CommRing S]
    (M : ModuleCat.{u} k ⥤ ModuleCat.{u} S) [M.Additive] [PreservesFiniteProducts M]
    {V : Scheme.{u}} {Ix : Type u} [Finite Ix] (U : Ix → V.Opens)
    (Q : V.Opensᵒᵖ ⥤ ModuleCat.{u} k) {n : ℕ} {Z : ModuleCat.{u} S}
    (f g : Z ⟶ M.obj (((cechComplexFunctor U).obj Q).X n))
    (h : ∀ s, f ≫ M.map (cechπ U Q n s) = g ≫ M.map (cechπ U Q n s)) : f = g := by
  have hmap (s : Fin (n + 1) → Ix) :
      (HomologicalComplex.Hom.isoApp (cechMapIso M U Q) n).hom ≫ cechπ U (Q ⋙ M) n s =
        M.map (cechπ U Q n s) :=
    piComparison_comp_π _ _ _
  refine (cancel_mono (HomologicalComplex.Hom.isoApp (cechMapIso M U Q) n).hom).1 ?_
  exact Stacks.CategoryTheory.CechComplex.hom_ext U (Q ⋙ M) fun s => by
    rw [Category.assoc, Category.assoc, hmap, h]

private theorem isAffineOpen_preimage_inter_fst {X₀ X : Scheme.{u}} [X₀.IsSeparated]
    (φ : X₀ ⟶ X) (hAffine : ∀ U : X.Opens, IsAffineOpen U → IsAffineOpen (φ ⁻¹ᵁ U))
    {m : X ⟶ X} {K : X.OrderedAffineCover} (F : MorphismCover m K K) {n : ℕ}
    (s : Fin (n + 1) → F.cover.ι) :
    IsAffineOpen (φ ⁻¹ᵁ (inter F.opens s).1) := by
  rw [preimage_inter_opens_fst, inter_eq_iInf]
  exact IsAffineOpen.iInf fun a => hAffine _ (F.cover.isAffineOpen (s a))

private theorem morphismCechIso_hom_f_comp {k S : Type u} [Field k] [CommRing S]
    (ρ : S →+* k) (Tc : ModuleCat.{u} k) (X₀ : Over (Spec (CommRingCat.of k)))
    [X₀.left.IsSeparated] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of S)) (I : Type u)
    [AddCommGroup I] [Module S I] (φ : X₀.left ⟶ X)
    (hAffine : ∀ U : X.Opens, IsAffineOpen U → IsAffineOpen (φ ⁻¹ᵁ U))
    (m : X ⟶ X) {K : X.OrderedAffineCover} (F : MorphismCover m K K)
    (e : AlongCoordinateFamily ρ Tc X₀ p I φ m) (he : e.Natural) (n : ℕ)
    (s : Fin (n + 1) → F.cover.ι) :
    (morphismCechIso ρ Tc X₀ p I φ hAffine m F e he).hom.f n ≫
        (coefficientFunctor ρ Tc).map (cechπ
          (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover).U
          (structureSections X₀) n s) =
      cechπ F.opens (derivationsAlongPresheaf (p := p) (q := p) m I) n s ≫
        (e (inter F.opens s) (inter_opens_le_preimage F s)
          (isAffineOpen_preimage_inter_fst φ hAffine F s)).hom ≫
        (coefficientFunctor ρ Tc).map ((structureSections X₀).map
          (eqToIso (preimage_inter_opens_fst φ F s).symm).op.hom) :=
  cechIsoOfComponents_trans_hom_f_comp _ _ _ _ _ _ _ n s

private theorem derivationCechIso_hom_f_comp {k S : Type u} [Field k] [CommRing S]
    (ρ : S →+* k) (Tc : ModuleCat.{u} k) (X₀ : Over (Spec (CommRingCat.of k)))
    [X₀.left.IsSeparated] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of S)) (I : Type u)
    [AddCommGroup I] [Module S I] (φ : X₀.left ⟶ X)
    (hAffine : ∀ U : X.Opens, IsAffineOpen U → IsAffineOpen (φ ⁻¹ᵁ U))
    (K : X.OrderedAffineCover) (e : DerivationCoordinateFamily ρ Tc X₀ p I φ) (he : e.Natural)
    (n : ℕ) (t : Fin (n + 1) → K.ι) :
    (derivationCechIso ρ Tc X₀ p I φ hAffine K e he).hom.f n ≫
        (coefficientFunctor ρ Tc).map (cechπ
          (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K).U
          (structureSections X₀) n t) =
      cechπ K.U (derivationPresheaf p I) n t ≫
        (e (inter K.U t) (isAffineOpen_preimage_inter φ hAffine K t)).hom ≫
        (coefficientFunctor ρ Tc).map ((structureSections X₀).map
          (eqToIso (preimage_inter φ K.U t).symm).op.hom) :=
  cechIsoOfComponents_trans_hom_f_comp _ _ _ _ _ _ _ n t

private theorem faces_of_components {k S : Type u} [Field k] [CommRing S] (ρ : S →+* k)
    (Tc : ModuleCat.{u} k) (X₀ : Over (Spec (CommRingCat.of k))) [X₀.left.IsSeparated]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of S)) (I : Type u) [AddCommGroup I]
    [Module S I] (φ : X₀.left ⟶ X)
    (hAffine : ∀ U : X.Opens, IsAffineOpen U → IsAffineOpen (φ ⁻¹ᵁ U))
    (m : X ⟶ X) {K : X.OrderedAffineCover} (F : MorphismCover m K K)
    (e : DerivationCoordinateFamily ρ Tc X₀ p I φ) (he : e.Natural)
    (e' : AlongCoordinateFamily ρ Tc X₀ p I φ m) (he' : e'.Natural) {f₀ : X₀ ⟶ X₀}
    (G : CechPullback f₀ (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K)
      (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover))
    (g : ∀ (n : ℕ) (s : Fin (n + 1) → F.cover.ι),
      (structureSections X₀).obj (op (inter
        (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K).U
          (G.chart ∘ s))) ⟶
      (structureSections X₀).obj (op (inter
        (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover).U s)))
    (hg : ∀ (n : ℕ) (s : Fin (n + 1) → F.cover.ι),
      G.cochain.f n ≫ cechπ
          (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover).U
          (structureSections X₀) n s =
        cechπ (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K).U
          (structureSections X₀) n (G.chart ∘ s) ≫ g n s)
    (L : ((coefficientFunctor ρ Tc).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (structureCech X₀ (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover)) ⟶
      ((coefficientFunctor ρ Tc).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (structureCech X₀ (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover)))
    (ℓ : ∀ (n : ℕ) (s : Fin (n + 1) → F.cover.ι),
      (coefficientFunctor ρ Tc).obj ((structureSections X₀).obj (op (inter
        (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover).U s))) ⟶
      (coefficientFunctor ρ Tc).obj ((structureSections X₀).obj (op (inter
        (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover).U s))))
    (hL : ∀ (n : ℕ) (s : Fin (n + 1) → F.cover.ι),
      L.f n ≫ (coefficientFunctor ρ Tc).map (cechπ
          (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover).U
          (structureSections X₀) n s) =
        (coefficientFunctor ρ Tc).map (cechπ
          (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover).U
          (structureSections X₀) n s) ≫ ℓ n s)
    (f : derivationCech p I K ⟶ morphismCech (p := p) (q := p) m I F)
    (H : ∀ (n : ℕ) (s : Fin (n + 1) → F.cover.ι) (z : (derivationCech p I K).X n),
      ((coefficientFunctor ρ Tc).map ((structureSections X₀).map
          (eqToIso (preimage_inter_opens_fst φ F s).symm).op.hom)).hom
        ((e' (inter F.opens s) (inter_opens_le_preimage F s)
          (isAffineOpen_preimage_inter_fst φ hAffine F s)).hom.hom
          ((cechπ F.opens (derivationsAlongPresheaf (p := p) (q := p) m I) n s).hom
            ((f.f n).hom z))) =
      (ℓ n s).hom (((coefficientFunctor ρ Tc).map (g n s)).hom
        (((coefficientFunctor ρ Tc).map ((structureSections X₀).map
            (eqToIso (preimage_inter φ K.U (G.chart ∘ s)).symm).op.hom)).hom
          ((e (inter K.U (G.chart ∘ s))
            (isAffineOpen_preimage_inter φ hAffine K (G.chart ∘ s))).hom.hom
            ((cechπ K.U (derivationPresheaf p I) n (G.chart ∘ s)).hom z))))) :
    f ≫ (morphismCechIso ρ Tc X₀ p I φ hAffine m F e' he').hom =
      (derivationCechIso ρ Tc X₀ p I φ hAffine K e he).hom ≫
        (((coefficientFunctor ρ Tc).mapHomologicalComplex (ComplexShape.up ℕ)).map
          G.cochain ≫ L) := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  refine map_cechπ_ext (coefficientFunctor ρ Tc)
    (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover).U
    (structureSections X₀) _ _ fun s => ?_
  have h1 := morphismCechIso_hom_f_comp ρ Tc X₀ p I φ hAffine m F e' he' n s
  have h2 := derivationCechIso_hom_f_comp ρ Tc X₀ p I φ hAffine K e he n (G.chart ∘ s)
  have h3 : (((coefficientFunctor ρ Tc).mapHomologicalComplex (ComplexShape.up ℕ)).map
        G.cochain).f n ≫ L.f n ≫ (coefficientFunctor ρ Tc).map (cechπ
          (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover).U
          (structureSections X₀) n s) =
      (coefficientFunctor ρ Tc).map (cechπ
          (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K).U
          (structureSections X₀) n (G.chart ∘ s)) ≫ (coefficientFunctor ρ Tc).map (g n s) ≫
        ℓ n s := by
    have hg' := congrArg (fun t => (coefficientFunctor ρ Tc).map t ≫ ℓ n s) (hg n s)
    simp only [Functor.map_comp, Category.assoc] at hg'
    exact ((((coefficientFunctor ρ Tc).mapHomologicalComplex (ComplexShape.up ℕ)).map
      G.cochain).f n ≫= hL n s).trans hg'
  have h4 : (derivationCechIso ρ Tc X₀ p I φ hAffine K e he).hom.f n ≫
        (coefficientFunctor ρ Tc).map (cechπ
          (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K).U
          (structureSections X₀) n (G.chart ∘ s)) ≫ (coefficientFunctor ρ Tc).map (g n s) ≫
          ℓ n s =
      (cechπ K.U (derivationPresheaf p I) n (G.chart ∘ s) ≫
        (e (inter K.U (G.chart ∘ s)) (isAffineOpen_preimage_inter φ hAffine K (G.chart ∘ s))).hom ≫
        (coefficientFunctor ρ Tc).map ((structureSections X₀).map
          (eqToIso (preimage_inter φ K.U (G.chart ∘ s)).symm).op.hom)) ≫
        (coefficientFunctor ρ Tc).map (g n s) ≫ ℓ n s :=
    (Category.assoc _ _ _).symm.trans (h2 =≫ ((coefficientFunctor ρ Tc).map (g n s) ≫ ℓ n s))
  have h5 := ((derivationCechIso ρ Tc X₀ p I φ hAffine K e he).hom.f n ≫= h3).trans h4
  simp only [HomologicalComplex.comp_f, Category.assoc]
  refine ((f.f n ≫= h1).trans ?_).trans h5.symm
  refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  exact H n s z

private theorem equivFinsuppOfBasisRight_map {k A A' T : Type*} [CommSemiring k]
    [AddCommMonoid A] [Module k A] [AddCommMonoid A'] [Module k A'] [AddCommMonoid T]
    [Module k T] {κ : Type*} [DecidableEq κ] (b : Module.Basis κ k T) (f : A →ₗ[k] A')
    (x : A ⊗[k] T) (j : κ) :
    TensorProduct.equivFinsuppOfBasisRight b (TensorProduct.map f LinearMap.id x) j =
      f (TensorProduct.equivFinsuppOfBasisRight b x j) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  | tmul a v =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, map_smul]
  | add x x' hx hx' => simp only [map_add, Finsupp.coe_add, Pi.add_apply, hx, hx']

/-- Sections of the coefficient presheaf are detected on a cover. -/
private theorem coefficient_ext {k S : Type u} [Field k] [CommRing S] (ρ : S →+* k)
    (Tc : ModuleCat.{u} k) (X₀ : Over (Spec (CommRingCat.of k))) {W : X₀.left.Opens}
    {J : Type u} (V : J → X₀.left.Opens) (hV : ∀ i, V i ≤ W)
    (hcover : ∀ x ∈ W, ∃ i, x ∈ V i)
    (y y' : (coefficientFunctor ρ Tc).obj ((structureSections X₀).obj (op W)))
    (h : ∀ i, ((coefficientFunctor ρ Tc).map ((structureSections X₀).map
        (homOfLE (hV i)).op)).hom y =
      ((coefficientFunctor ρ Tc).map ((structureSections X₀).map (homOfLE (hV i)).op)).hom y') :
    y = y' := by
  classical
  letI := sectionAlg X₀.hom W
  let b := Module.Free.chooseBasis k Tc
  have hzero (i : J) : ((coefficientFunctor ρ Tc).map ((structureSections X₀).map
      (homOfLE (hV i)).op)).hom (y - y') = 0 := by
    rw [map_sub, h i, sub_self]
  have hcoord : TensorProduct.equivFinsuppOfBasisRight (M := Γ(X₀.left, W)) b (y - y') = 0 := by
    ext j
    refine X₀.left.sheaf.eq_of_locally_eq' V W (fun i => homOfLE (hV i))
      (by
        intro x hx
        exact TopologicalSpace.Opens.mem_iSup.2 (hcover x hx)) _ _ fun i => ?_
    letI := sectionAlg X₀.hom (V i)
    have h1 := equivFinsuppOfBasisRight_map b
      ((structureSections X₀).map (homOfLE (hV i)).op).hom (y - y') j
    have h2 : TensorProduct.map ((structureSections X₀).map (homOfLE (hV i)).op).hom
        LinearMap.id (y - y') = 0 := hzero i
    rw [h2, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
    calc _ = ((structureSections X₀).map (homOfLE (hV i)).op).hom
          (TensorProduct.equivFinsuppOfBasisRight b (y - y') j) := rfl
      _ = 0 := h1.symm
      _ = _ := by rw [Finsupp.coe_zero, Pi.zero_apply, map_zero]; rfl
  rw [← sub_eq_zero]
  exact (TensorProduct.equivFinsuppOfBasisRight b).map_eq_zero_iff.1 hcoord

private theorem exists_affinePair_mem {X₀ X : Scheme.{u}} (φ : X₀ ⟶ X) {m : X ⟶ X}
    {W : X.Opens × X.Opens} (hW : W.1 ≤ m ⁻¹ᵁ W.2) {x : X₀} (hx : x ∈ φ ⁻¹ᵁ W.1) :
    ∃ P : AffinePair m W, x ∈ φ ⁻¹ᵁ P.source := by
  have hy : φ.base x ∈ W.1 := hx
  have hmy : m.base (φ.base x) ∈ W.2 := hW hy
  obtain ⟨_, ⟨V, hV, rfl⟩, hmyV, hVW : V ≤ W.2⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hmy W.2.isOpen
  have hyU : φ.base x ∈ W.1 ⊓ m ⁻¹ᵁ V := TopologicalSpace.Opens.mem_inf.2 ⟨hy, hmyV⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU', hUW : U ≤ W.1 ⊓ m ⁻¹ᵁ V⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hyU (W.1 ⊓ m ⁻¹ᵁ V).isOpen
  exact ⟨⟨U, V, hUW.trans inf_le_left, hVW, hU, hV, hUW.trans inf_le_right⟩, hyU'⟩

private theorem coefficient_restrict_comp {k S : Type u} [Field k] [CommRing S] (ρ : S →+* k)
    (Tc : ModuleCat.{u} k) (X₀ : Over (Spec (CommRingCat.of k)))
    {U₁ U₂ U₃ : X₀.left.Opensᵒᵖ} (a : U₁ ⟶ U₂) (b : U₂ ⟶ U₃) (c : U₁ ⟶ U₃)
    (y : (coefficientFunctor ρ Tc).obj ((structureSections X₀).obj U₁)) :
    ((coefficientFunctor ρ Tc).map ((structureSections X₀).map b)).hom
        (((coefficientFunctor ρ Tc).map ((structureSections X₀).map a)).hom y) =
      ((coefficientFunctor ρ Tc).map ((structureSections X₀).map c)).hom y := by
  rw [map_eq_of_preorder (structureSections X₀) c (a ≫ b), Functor.map_comp, Functor.map_comp]
  rfl

private theorem coefficient_map_apply_eq {k S : Type u} [Field k] [CommRing S] (ρ : S →+* k)
    (Tc : ModuleCat.{u} k) {A B C D B' : ModuleCat.{u} k} (a : A ⟶ B) (b : B ⟶ C)
    (c : C ⟶ D) (a' : A ⟶ B') (b' : B' ⟶ D) (h : a ≫ b ≫ c = a' ≫ b')
    (y : (coefficientFunctor ρ Tc).obj A) :
    ((coefficientFunctor ρ Tc).map c).hom (((coefficientFunctor ρ Tc).map b).hom
        (((coefficientFunctor ρ Tc).map a).hom y)) =
      ((coefficientFunctor ρ Tc).map b').hom (((coefficientFunctor ρ Tc).map a').hom y) := by
  have h' := congrArg (fun t => ((coefficientFunctor ρ Tc).map t).hom y) h
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h'
  exact h'

private theorem coordinates_equiv_map {k B I : Type u} [Field k] [CommRing B] [Algebra k B]
    [AddCommGroup I] [Module k I] {ε : B →ₐ[k] k}
    (coordinates : AugmentationDerivationCoordinates (I := I) ε)
    {A A' : Type u} [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A'] (f : A →ₐ[k] A')
    (y : A ⊗[k] coordinates.coefficients) (x : B) :
    coordinates.equiv A' (TensorProduct.map f.toLinearMap LinearMap.id y) x =
      TensorProduct.map f.toLinearMap LinearMap.id (coordinates.equiv A y x) := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero, Derivation.zero_apply]
  | tmul a v =>
    simp only [TensorProduct.map_tmul, coordinates.equiv_tmul, LinearMap.id_apply,
      AlgHom.toLinearMap_apply]
  | add y y' hy hy' => simp only [map_add, Derivation.add_apply, hy, hy']

/-- The coefficient map of `τ` commutes with the coefficient maps of restrictions. -/
private theorem coefficientMap_restrict {k S : Type u} [Field k] [CommRing S] (ρ : S →+* k)
    {Tc : ModuleCat.{u} k} (τ : Tc ⟶ Tc) {A B : ModuleCat.{u} k} (f : A ⟶ B)
    (y : (coefficientFunctor ρ Tc).obj A) :
    ((coefficientFunctor ρ Tc).map f).hom
        (((Functor.whiskerRight ((MonoidalCategory.tensoringRight (ModuleCat.{u} k)).map τ)
          (ModuleCat.restrictScalars ρ)).app A).hom y) =
      ((Functor.whiskerRight ((MonoidalCategory.tensoringRight (ModuleCat.{u} k)).map τ)
          (ModuleCat.restrictScalars ρ)).app B).hom (((coefficientFunctor ρ Tc).map f).hom y) :=
  congrArg (fun t => t.hom y) ((Functor.whiskerRight
    ((MonoidalCategory.tensoringRight (ModuleCat.{u} k)).map τ)
      (ModuleCat.restrictScalars ρ)).naturality f).symm

/-- The coefficient map of `N • 𝟙` on a complex is `N • 𝟙`: whiskering by `N • 𝟙` multiplies
`A ⊗[k] T` by `N`. With `N = 2` this is the link between the generator faces at `m₀ = dbl`,
`τ = 2 • 𝟙` and the doubling faces.
Source: G34 v1.5 §6, l.364–371 (thm:transfer and its proof: the deformation step behind it,
SM.b; anchor checked against source). -/
theorem coefficientMap_nsmul_eq {k S : Type u} [Field k] [CommRing S] (ρ : S →+* k)
    (Tc : ModuleCat.{u} k) (N : ℕ)
    (K : HomologicalComplex (ModuleCat.{u} k) (ComplexShape.up ℕ)) :
    (NatTrans.mapHomologicalComplex
      (Functor.whiskerRight ((MonoidalCategory.tensoringRight (ModuleCat.{u} k)).map (N • 𝟙 Tc))
        (ModuleCat.restrictScalars ρ)) (ComplexShape.up ℕ)).app K =
      N • 𝟙 (((coefficientFunctor ρ Tc).mapHomologicalComplex (ComplexShape.up ℕ)).obj K) := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  have h : (ModuleCat.restrictScalars ρ).map ((MonoidalCategory.tensorLeft (K.X n)).map (N • 𝟙 Tc)) =
      N • 𝟙 ((ModuleCat.restrictScalars ρ).obj ((MonoidalCategory.tensorLeft (K.X n)).obj Tc)) := by
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_nsmul, CategoryTheory.Functor.map_id]
  rw [HomologicalComplex.nsmul_f_apply, HomologicalComplex.id_f]
  exact h

/-- On one affine pair, the source face carries the chart coordinate of the
descended derivation to its image under the coefficient map of `τ`. -/
private theorem source_pair_coordinates
    {k S : Type u} [Field k] [CommRing S] [Algebra k S]
    (ρ : S →ₐ[k] k) (I : Ideal S) (hI : I * RingHom.ker ρ.toRingHom = ⊥)
    (X₀ : CommGrp (Over (Spec (CommRingCat.of k)))) {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of S)) (φ : X₀.X.left ⟶ X)
    (hφ : IsPullback φ X₀.X.hom p (σ[(ρ : S →+* k)]))
    (m : X ⟶ X) (hm : m ≫ p = p) (m₀ : X₀.X ⟶ X₀.X) (hm₀ : m₀.left ≫ φ = φ ≫ m)
    (hAffine : ∀ U : X.Opens, IsAffineOpen U → IsAffineOpen (φ ⁻¹ᵁ U))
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
      DerivationCoordinateFamily (ρ : S →+* k) coordinates.coefficients X₀.X p I φ)
    (he : IsDerivationTensorCoordinates ρ I X₀ p φ hU ε hunit coordinates e)
    (e' : letI := sectionAlg X₀.X.hom U
      AlongCoordinateFamily (ρ : S →+* k) coordinates.coefficients X₀.X p I φ m)
    (he' : IsAlongTensorCoordinates ρ I X₀ p φ m m₀ hU ε hunit coordinates e')
    (τ : letI := sectionAlg X₀.X.hom U
      coordinates.coefficients ⟶ coordinates.coefficients)
    (hτ : IsCoefficientDifferential X₀ m₀ hU ε hunit coordinates τ)
    {W' : X.Opens × X.Opens} (hW' : W'.1 ≤ m ⁻¹ᵁ W'.2) (hW'₀ : IsAffineOpen (φ ⁻¹ᵁ W'.1))
    {W : X.Opens} (hW₀ : IsAffineOpen (φ ⁻¹ᵁ W)) (P : AffinePair m W') (hVW : P.source ≤ W)
    (D' : derivationsAlongOn (p := p) (q := p) m I W') (D : derivationsOn p I W)
    (hD : letI := sectionAlg p P.source
      letI := sectionAlg p P.target
      ∀ a, (D'.val P).val a =
        D.val ⟨P.source, hVW, P.affine_source⟩ (pullSections m hm P.le_preimage a))
    {Z₁ Z₂ Z₃ : X₀.X.left.Opens} (a₁ : op (φ ⁻¹ᵁ W'.1) ⟶ op Z₁)
    (b₁ : op Z₁ ⟶ op (φ ⁻¹ᵁ P.source)) (a₂ : op (φ ⁻¹ᵁ W) ⟶ op Z₂) (b₂ : op Z₂ ⟶ op Z₃)
    (c₂ : op Z₃ ⟶ op (φ ⁻¹ᵁ P.source)) :
    letI := sectionAlg X₀.X.hom U
    letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ P.source)
    coordinates.equiv Γ(X₀.X.left, φ ⁻¹ᵁ P.source)
        (((coefficientFunctor (ρ : S →+* k) coordinates.coefficients).map
          ((structureSections X₀.X).map b₁)).hom
          (((coefficientFunctor (ρ : S →+* k) coordinates.coefficients).map
            ((structureSections X₀.X).map a₁)).hom ((e' W' hW' hW'₀).hom.hom D'))) =
      coordinates.equiv Γ(X₀.X.left, φ ⁻¹ᵁ P.source)
        (((coefficientFunctor (ρ : S →+* k) coordinates.coefficients).map
          ((structureSections X₀.X).map c₂)).hom
          (((Functor.whiskerRight ((MonoidalCategory.tensoringRight (ModuleCat.{u} k)).map τ)
            (ModuleCat.restrictScalars (ρ : S →+* k))).app ((structureSections X₀.X).obj (op Z₃))).hom
            (((coefficientFunctor (ρ : S →+* k) coordinates.coefficients).map
              ((structureSections X₀.X).map b₂)).hom
              (((coefficientFunctor (ρ : S →+* k) coordinates.coefficients).map
                ((structureSections X₀.X).map a₂)).hom ((e W hW₀).hom.hom D))))) := by
  letI := sectionAlg X₀.X.hom U
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ P.source)
  rw [coefficient_restrict_comp _ _ _ a₁ b₁ (homOfLE (φ.preimage_mono P.le_source)).op,
    coefficientMap_restrict, coefficient_restrict_comp _ _ _ b₂ c₂ (b₂ ≫ c₂),
    coefficient_restrict_comp _ _ _ a₂ (b₂ ≫ c₂) (homOfLE (φ.preimage_mono hVW)).op]
  have hAs : IsAffineOpen (φ ⁻¹ᵁ P.source) := hAffine _ P.affine_source
  have hAt : IsAffineOpen (φ ⁻¹ᵁ P.target) := hAffine _ P.affine_target
  have h₀ : φ ⁻¹ᵁ P.source ≤ m₀.left ⁻¹ᵁ (φ ⁻¹ᵁ P.target) := by
    rw [← Scheme.Hom.comp_preimage, hm₀, Scheme.Hom.comp_preimage]
    exact φ.preimage_mono P.le_preimage
  obtain ⟨c, hc, hdesc⟩ :=
    AbelianDeformClosedFibreProofs.exists_closedFibre_derivations_on_sections m
      m₀.left φ φ hm m₀.w hm₀ P.affine_source P.affine_target
      P.le_preimage h₀ ρ I hI hφ hφ
  obtain ⟨e₀, he₀⟩ := hdesc (D'.val P)
  obtain ⟨cV, hcV, hdescV⟩ :=
    AbelianDeformClosedFibreProofs.exists_closedFibre_derivation_on_sections p X₀.X.hom φ
      P.affine_source ρ I hI hφ
  obtain ⟨d₀, hd₀⟩ := hdescV (D.val ⟨P.source, hVW, P.affine_source⟩)
  letI := sectionAlg p P.source
  letI := sectionAlg p P.target
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ P.target)
  letI : Algebra Γ(X₀.X.left, φ ⁻¹ᵁ P.target) Γ(X₀.X.left, φ ⁻¹ᵁ P.source) :=
    (pullSections m₀.left m₀.w h₀).toRingHom.toAlgebra
  letI : IsScalarTower k Γ(X₀.X.left, φ ⁻¹ᵁ P.target) Γ(X₀.X.left, φ ⁻¹ᵁ P.source) :=
    IsScalarTower.of_algHom (pullSections m₀.left m₀.w h₀)
  have hderiv : ∀ x, d₀ (pullSections m₀.left m₀.w h₀ x) = e₀ x :=
    AbelianDeformClosedFibreProofs.closedFibre_source_precomp m m₀.left φ φ hm
      m₀.w hm₀ P.affine_target P.le_preimage h₀ ρ I hφ
      (D.val ⟨P.source, hVW, P.affine_source⟩) (D'.val P) d₀ e₀ cV c
      (fun a i => by rw [hcV, hc]) hD hd₀ he₀
  have hv := he.chart W hW₀ P.source hVW P.affine_source hAs cV.toAddMonoidHom hcV D d₀ hd₀
  refine (he'.chart W' hW' hW'₀ P hAt h₀ c.toAddMonoidHom hc D' e₀ he₀).trans ?_
  exact hτ.chart (AbelianDeformAffineCoordinatesProofs.affineOpenOver X₀.X hAs)
    (AbelianDeformAffineCoordinatesProofs.affineOpenOver X₀.X hAt) d₀ e₀
    (AbelianDeformAffineCoordinatesProofs.affineOpenOver_comp m₀ hAs hAt h₀) hderiv _ hv

/-- On one affine pair, the target face carries the chart coordinate of the
descended derivation to its pullback by `m₀`. -/
private theorem target_pair_coordinates
    {k S : Type u} [Field k] [CommRing S] [Algebra k S]
    (ρ : S →ₐ[k] k) (I : Ideal S) (hI : I * RingHom.ker ρ.toRingHom = ⊥)
    (X₀ : CommGrp (Over (Spec (CommRingCat.of k)))) {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of S)) (φ : X₀.X.left ⟶ X)
    (hφ : IsPullback φ X₀.X.hom p (σ[(ρ : S →+* k)]))
    (m : X ⟶ X) (hm : m ≫ p = p) (m₀ : X₀.X ⟶ X₀.X) (hm₀ : m₀.left ≫ φ = φ ≫ m)
    (hAffine : ∀ U : X.Opens, IsAffineOpen U → IsAffineOpen (φ ⁻¹ᵁ U))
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
      DerivationCoordinateFamily (ρ : S →+* k) coordinates.coefficients X₀.X p I φ)
    (he : IsDerivationTensorCoordinates ρ I X₀ p φ hU ε hunit coordinates e)
    (e' : letI := sectionAlg X₀.X.hom U
      AlongCoordinateFamily (ρ : S →+* k) coordinates.coefficients X₀.X p I φ m)
    (he' : IsAlongTensorCoordinates ρ I X₀ p φ m m₀ hU ε hunit coordinates e')
    {W' : X.Opens × X.Opens} (hW' : W'.1 ≤ m ⁻¹ᵁ W'.2) (hW'₀ : IsAffineOpen (φ ⁻¹ᵁ W'.1))
    {W : X.Opens} (hW₀ : IsAffineOpen (φ ⁻¹ᵁ W)) (P : AffinePair m W') (hVW : P.target ≤ W)
    (h₀ : φ ⁻¹ᵁ P.source ≤ m₀.left ⁻¹ᵁ (φ ⁻¹ᵁ P.target))
    (D' : derivationsAlongOn (p := p) (q := p) m I W') (D : derivationsOn p I W)
    (hD : letI := sectionAlg p P.source
      letI := sectionAlg p P.target
      ∀ a, (D'.val P).val a = TensorProduct.map (pullSections m hm P.le_preimage).toLinearMap
        LinearMap.id (D.val ⟨P.target, hVW, P.affine_target⟩ a))
    {Z₁ Z₂ Z₃ : X₀.X.left.Opens} (a₁ : op (φ ⁻¹ᵁ W'.1) ⟶ op Z₁)
    (b₁ : op Z₁ ⟶ op (φ ⁻¹ᵁ P.source)) (a₂ : op (φ ⁻¹ᵁ W) ⟶ op Z₂)
    (g : (structureSections X₀.X).obj (op Z₂) ⟶ (structureSections X₀.X).obj (op Z₃))
    (c₂ : op Z₃ ⟶ op (φ ⁻¹ᵁ P.source))
    (hcomp : letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ P.source)
      letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ P.target)
      (structureSections X₀.X).map a₂ ≫ g ≫ (structureSections X₀.X).map c₂ =
        (structureSections X₀.X).map (homOfLE (φ.preimage_mono hVW)).op ≫
          ModuleCat.ofHom (pullSections m₀.left m₀.w h₀).toLinearMap) :
    letI := sectionAlg X₀.X.hom U
    letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ P.source)
    coordinates.equiv Γ(X₀.X.left, φ ⁻¹ᵁ P.source)
        (((coefficientFunctor (ρ : S →+* k) coordinates.coefficients).map
          ((structureSections X₀.X).map b₁)).hom
          (((coefficientFunctor (ρ : S →+* k) coordinates.coefficients).map
            ((structureSections X₀.X).map a₁)).hom ((e' W' hW' hW'₀).hom.hom D'))) =
      coordinates.equiv Γ(X₀.X.left, φ ⁻¹ᵁ P.source)
        (((coefficientFunctor (ρ : S →+* k) coordinates.coefficients).map
          ((structureSections X₀.X).map c₂)).hom
          (((coefficientFunctor (ρ : S →+* k) coordinates.coefficients).map g).hom
            (((coefficientFunctor (ρ : S →+* k) coordinates.coefficients).map
              ((structureSections X₀.X).map a₂)).hom ((e W hW₀).hom.hom D)))) := by
  letI := sectionAlg X₀.X.hom U
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ P.source)
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ P.target)
  rw [coefficient_restrict_comp _ _ _ a₁ b₁ (homOfLE (φ.preimage_mono P.le_source)).op,
    coefficient_map_apply_eq _ _ _ _ _ _ _ hcomp]
  have hAt : IsAffineOpen (φ ⁻¹ᵁ P.target) := hAffine _ P.affine_target
  obtain ⟨c, hc, hdesc⟩ :=
    AbelianDeformClosedFibreProofs.exists_closedFibre_derivations_on_sections m
      m₀.left φ φ hm m₀.w hm₀ P.affine_source P.affine_target
      P.le_preimage h₀ ρ I hI hφ hφ
  obtain ⟨e₀, he₀⟩ := hdesc (D'.val P)
  obtain ⟨cT, hcT, hdescT⟩ :=
    AbelianDeformClosedFibreProofs.exists_closedFibre_derivation_on_sections p X₀.X.hom φ
      P.affine_target ρ I hI hφ
  obtain ⟨d₀, hd₀⟩ := hdescT (D.val ⟨P.target, hVW, P.affine_target⟩)
  letI := sectionAlg p P.source
  letI := sectionAlg p P.target
  letI : Algebra Γ(X₀.X.left, φ ⁻¹ᵁ P.target) Γ(X₀.X.left, φ ⁻¹ᵁ P.source) :=
    (pullSections m₀.left m₀.w h₀).toRingHom.toAlgebra
  letI : IsScalarTower k Γ(X₀.X.left, φ ⁻¹ᵁ P.target) Γ(X₀.X.left, φ ⁻¹ᵁ P.source) :=
    IsScalarTower.of_algHom (pullSections m₀.left m₀.w h₀)
  have hpost : ∀ a, e₀ a = TensorProduct.map
      (pullSections m₀.left m₀.w h₀).toLinearMap LinearMap.id (d₀ a) :=
    AbelianDeformClosedFibreProofs.closedFibre_target_postcomp m m₀.left φ φ hm
      m₀.w hm₀ P.affine_target P.le_preimage h₀ ρ I hφ
      (D.val ⟨P.target, hVW, P.affine_target⟩) (D'.val P) d₀ e₀ cT c hcT hc hD hd₀ he₀
  have hy := he.chart W hW₀ P.target hVW P.affine_target hAt cT.toAddMonoidHom hcT D d₀ hd₀
  refine (he'.chart W' hW' hW'₀ P hAt h₀ c.toAddMonoidHom hc D' e₀ he₀).trans ?_
  refine DFunLike.ext _ _ fun x => ?_
  refine Eq.trans ?_ (coordinates_equiv_map coordinates
    (pullSections m₀.left m₀.w h₀) _ x).symm
  refine Eq.trans ?_ (congrArg (TensorProduct.map
    (pullSections m₀.left m₀.w h₀).toLinearMap LinearMap.id)
    (congrArg (fun D => D x) hy)).symm
  exact (AbelianDeformAffineCoordinatesProofs.translatedAffineChartCoordinates_natural X₀
    (AbelianDeformAffineCoordinatesProofs.affineOpenOver X₀.X hU) ε (hunit _) (hunit _)
    (AbelianDeformAffineCoordinatesProofs.affineOpenOver X₀.X hAt) d₀ e₀
    (pullSections m₀.left m₀.w h₀)
    (TensorProduct.map (pullSections m₀.left m₀.w h₀).toLinearMap
      LinearMap.id)
    (AbelianDeformAffineCoordinatesProofs.tensorMap_smul_base _) (fun _ => rfl)
    (fun x => (hpost x).symm) x).symm

private theorem preimage_source_le_inter {X₀ X : Scheme.{u}} (φ : X₀ ⟶ X)
    (hAffine : ∀ U : X.Opens, IsAffineOpen U → IsAffineOpen (φ ⁻¹ᵁ U)) {m : X ⟶ X}
    {K : X.OrderedAffineCover} (F : MorphismCover m K K) {n : ℕ}
    (s : Fin (n + 1) → F.cover.ι) (P : AffinePair m (inter F.opens s)) :
    φ ⁻¹ᵁ P.source ≤
      inter (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover).U s :=
  (φ.preimage_mono P.le_source).trans (preimage_inter_opens_fst φ F s).le

private theorem preimage_inter_covered {X₀ X : Scheme.{u}} (φ : X₀ ⟶ X)
    (hAffine : ∀ U : X.Opens, IsAffineOpen U → IsAffineOpen (φ ⁻¹ᵁ U)) {m : X ⟶ X}
    {K : X.OrderedAffineCover} (F : MorphismCover m K K) {n : ℕ}
    (s : Fin (n + 1) → F.cover.ι) :
    ∀ x ∈ inter (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover).U s,
      ∃ P : AffinePair m (inter F.opens s), x ∈ φ ⁻¹ᵁ P.source := by
  intro x hx
  refine exists_affinePair_mem φ (inter_opens_le_preimage F s) ?_
  rw [preimage_inter_opens_fst]
  exact hx

/-- The component values of a cochain of compatible derivations agree on equal tuples. -/
private theorem cech_component_congr {S : Type u} [CommRing S] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of S)) (I : Type u) [AddCommGroup I] [Module S I]
    {K : X.OrderedAffineCover} {n : ℕ} (z : (derivationCech p I K).X n)
    (t t' : Fin (n + 1) → K.ι) (htt : t = t') (V : X.Opens) (h : V ≤ inter K.U t)
    (h' : V ≤ inter K.U t') (hV : IsAffineOpen V) :
    ((cechπ K.U (derivationPresheaf p I) n t).hom z).val ⟨V, h, hV⟩ =
      ((cechπ K.U (derivationPresheaf p I) n t').hom z).val ⟨V, h', hV⟩ := by
  subst htt
  rfl

/-- The source face for a closed-fibre endomorphism `m₀` with a coefficient form `τ` of its
differential: the source comparison map is refinement followed by the coefficient map of `τ`.
Source: G34 v1.5 §6, l.364–371 (thm:transfer and its proof: the deformation step behind it,
SM.b; anchor checked against source); SGA 3 (Demazure–Grothendieck, 1970 edition), Exp. II,
4.11 (invariant differentials, citation not checked against the text). -/
theorem closedFibreCech_source_face
    {k S : Type u} [Field k] [CommRing S] [Algebra k S]
    (ρ : S →ₐ[k] k) (I : Ideal S) (hI : I * RingHom.ker ρ.toRingHom = ⊥)
    (X₀ : CommGrp (Over (Spec (CommRingCat.of k)))) {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of S)) (φ : X₀.X.left ⟶ X)
    (hφ : IsPullback φ X₀.X.hom p (σ[(ρ : S →+* k)]))
    [X₀.X.left.IsSeparated] (m : X ⟶ X) (hm : m ≫ p = p)
    (m₀ : X₀.X ⟶ X₀.X) (hm₀ : m₀.left ≫ φ = φ ≫ m)
    {K : X.OrderedAffineCover} (F : MorphismCover m K K)
    (hAffine : ∀ U : X.Opens, IsAffineOpen U → IsAffineOpen (φ ⁻¹ᵁ U))
    (T : ComparisonMaps (p := p) (q := p) m hm I F)
    (refinement : CechPullback (𝟙 X₀.X)
      (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K)
      (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover))
    (hrefinement : refinement.chart = F.source.index)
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
      DerivationCoordinateFamily (ρ : S →+* k) coordinates.coefficients X₀.X p I φ)
    (he : IsDerivationTensorCoordinates ρ I X₀ p φ hU ε hunit coordinates e)
    (e' : letI := sectionAlg X₀.X.hom U
      AlongCoordinateFamily (ρ : S →+* k) coordinates.coefficients X₀.X p I φ m)
    (he' : IsAlongTensorCoordinates ρ I X₀ p φ m m₀ hU ε hunit coordinates e')
    (τ : letI := sectionAlg X₀.X.hom U
      coordinates.coefficients ⟶ coordinates.coefficients)
    (hτ : IsCoefficientDifferential X₀ m₀ hU ε hunit coordinates τ) :
    letI := sectionAlg X₀.X.hom U
    T.source ≫ (morphismCechIso (ρ : S →+* k) coordinates.coefficients X₀.X p I φ hAffine m F e'
        he'.natural).hom =
      (derivationCechIso (ρ : S →+* k) coordinates.coefficients X₀.X p I φ hAffine K e
        he.natural).hom ≫
        (((coefficientFunctor (ρ : S →+* k) coordinates.coefficients).mapHomologicalComplex
          (ComplexShape.up ℕ)).map refinement.cochain ≫
          (NatTrans.mapHomologicalComplex
            (Functor.whiskerRight ((MonoidalCategory.tensoringRight (ModuleCat.{u} k)).map τ)
              (ModuleCat.restrictScalars (ρ : S →+* k))) (ComplexShape.up ℕ)).app
            (structureCech X₀.X
              (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover))) := by
  letI := sectionAlg X₀.X.hom U
  have hle : ∀ (n : ℕ) (s : Fin (n + 1) → F.cover.ι),
      inter (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover).U s ≤
        inter (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K).U
          (refinement.chart ∘ s) :=
    fun n s => refinement.tupleMapsTo n s
  refine faces_of_components (ρ : S →+* k) coordinates.coefficients X₀.X p I φ hAffine m F e
    he.natural e' he'.natural refinement
    (fun n s => (structureSections X₀.X).map (homOfLE (hle n s)).op) (fun n s => ?_)
    ((NatTrans.mapHomologicalComplex
      (Functor.whiskerRight ((MonoidalCategory.tensoringRight (ModuleCat.{u} k)).map τ)
        (ModuleCat.restrictScalars (ρ : S →+* k))) (ComplexShape.up ℕ)).app
      (structureCech X₀.X
        (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover)))
    (fun n s => (Functor.whiskerRight ((MonoidalCategory.tensoringRight (ModuleCat.{u} k)).map τ)
      (ModuleCat.restrictScalars (ρ : S →+* k))).app ((structureSections X₀.X).obj (op (inter
        (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover).U s))))
    (fun n s => ((Functor.whiskerRight ((MonoidalCategory.tensoringRight (ModuleCat.{u} k)).map τ)
      (ModuleCat.restrictScalars (ρ : S →+* k))).naturality _).symm) T.source
    (fun n s z => ?_)
  · refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
    exact (refinement.component_apply n s z).trans (DFunLike.congr_fun
      (AbelianDeformClosedFibreProofs.pullSections_identity X₀.X.hom (hle n s)
        (refinement.tupleMapsTo n s)) _)
  have hmapz : (cechπ F.cover.U (derivationPresheaf p I) n s).hom
      ((Refinement.mapCochains p I F.source n).hom z) =
      ((derivationPresheaf p I).map (F.source.tupleRestriction s).op).hom
        ((cechπ K.U (derivationPresheaf p I) n (F.source.index ∘ s)).hom z) :=
    congrArg (fun t => t.hom z) (Stacks.CategoryTheory.CechComplex.lift_comp_π F.cover.U
      (derivationPresheaf p I) (fun s => cechπ K.U (derivationPresheaf p I) n (F.source.index ∘ s) ≫
        (derivationPresheaf p I).map (F.source.tupleRestriction s).op) s)
  refine coefficient_ext (ρ : S →+* k) coordinates.coefficients X₀.X
    (fun P : AffinePair m (inter F.opens s) => φ ⁻¹ᵁ P.source)
    (fun P => preimage_source_le_inter φ hAffine F s P) (preimage_inter_covered φ hAffine F s)
    _ _ fun P => ?_
  have hVW : P.source ≤ inter K.U (refinement.chart ∘ s) := by
    rw [hrefinement]
    exact (P.le_source.trans (F.refinedTupleLE s)).trans (leOfHom (F.source.tupleRestriction s))
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ P.source)
  letI := sectionAlg p P.source
  letI := sectionAlg p P.target
  have hD : ∀ a, (((cechπ F.opens (derivationsAlongPresheaf (p := p) (q := p) m I) n s).hom
      ((T.source.f n).hom z)).val P).val a =
      ((cechπ K.U (derivationPresheaf p I) n (refinement.chart ∘ s)).hom z).val
        ⟨P.source, hVW, P.affine_source⟩ (pullSections m hm P.le_preimage a) := by
    intro a
    refine (T.source_apply n s P z a).trans ?_
    rw [hmapz]
    exact DFunLike.congr_fun (cech_component_congr p I z (F.source.index ∘ s)
      (refinement.chart ∘ s) (congrArg (· ∘ s) hrefinement.symm) P.source
      ((P.le_source.trans (F.refinedTupleLE s)).trans (leOfHom (F.source.tupleRestriction s))) hVW
      P.affine_source) _
  apply (coordinates.equiv Γ(X₀.X.left, φ ⁻¹ᵁ P.source)).injective
  exact source_pair_coordinates ρ I hI X₀ p φ hφ m hm m₀ hm₀ hAffine hU ε hunit coordinates e he
    e' he' τ hτ (inter_opens_le_preimage F s) (isAffineOpen_preimage_inter_fst φ hAffine F s)
    (isAffineOpen_preimage_inter φ hAffine K (refinement.chart ∘ s)) P hVW _ _ hD _ _ _ _ _

/-- The target face for a closed-fibre endomorphism `m₀`: the target comparison map is
pullback by `m₀`.
Source: G34 v1.5 §6, l.364–371 (thm:transfer and its proof: the deformation step behind it,
SM.b; anchor checked against source); SGA 3 (Demazure–Grothendieck, 1970 edition), Exp. II,
4.11 (invariant differentials, citation not checked against the text). -/
theorem closedFibreCech_target_face
    {k S : Type u} [Field k] [CommRing S] [Algebra k S]
    (ρ : S →ₐ[k] k) (I : Ideal S) (hI : I * RingHom.ker ρ.toRingHom = ⊥)
    (X₀ : CommGrp (Over (Spec (CommRingCat.of k)))) {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of S)) (φ : X₀.X.left ⟶ X)
    (hφ : IsPullback φ X₀.X.hom p (σ[(ρ : S →+* k)]))
    [X₀.X.left.IsSeparated] (m : X ⟶ X) (hm : m ≫ p = p)
    (m₀ : X₀.X ⟶ X₀.X) (hm₀ : m₀.left ≫ φ = φ ≫ m)
    {K : X.OrderedAffineCover} (F : MorphismCover m K K)
    (hAffine : ∀ U : X.Opens, IsAffineOpen U → IsAffineOpen (φ ⁻¹ᵁ U))
    (T : ComparisonMaps (p := p) (q := p) m hm I F)
    (generator : CechPullback m₀
      (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K)
      (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover))
    (hgenerator : generator.chart = F.target)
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
      DerivationCoordinateFamily (ρ : S →+* k) coordinates.coefficients X₀.X p I φ)
    (he : IsDerivationTensorCoordinates ρ I X₀ p φ hU ε hunit coordinates e)
    (e' : letI := sectionAlg X₀.X.hom U
      AlongCoordinateFamily (ρ : S →+* k) coordinates.coefficients X₀.X p I φ m)
    (he' : IsAlongTensorCoordinates ρ I X₀ p φ m m₀ hU ε hunit coordinates e') :
    letI := sectionAlg X₀.X.hom U
    T.target ≫ (morphismCechIso (ρ : S →+* k) coordinates.coefficients X₀.X p I φ hAffine m F e'
        he'.natural).hom =
      (derivationCechIso (ρ : S →+* k) coordinates.coefficients X₀.X p I φ hAffine K e
        he.natural).hom ≫
        ((coefficientFunctor (ρ : S →+* k) coordinates.coefficients).mapHomologicalComplex
          (ComplexShape.up ℕ)).map generator.cochain := by
  letI := sectionAlg X₀.X.hom U
  let g : ∀ (n : ℕ) (s : Fin (n + 1) → F.cover.ι),
      (structureSections X₀.X).obj (op (inter
        (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K).U
          (generator.chart ∘ s))) ⟶
      (structureSections X₀.X).obj (op (inter
        (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover).U s)) :=
    fun n s =>
      letI := sectionAlg X₀.X.hom (inter
        (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K).U
          (generator.chart ∘ s))
      letI := sectionAlg X₀.X.hom (inter
        (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover).U s)
      ModuleCat.ofHom
        (pullSections m₀.left m₀.w (generator.tupleMapsTo n s)).toLinearMap
  rw [← Category.comp_id (((coefficientFunctor (ρ : S →+* k) coordinates.coefficients).mapHomologicalComplex
    (ComplexShape.up ℕ)).map generator.cochain)]
  refine faces_of_components (ρ : S →+* k) coordinates.coefficients X₀.X p I φ hAffine m F e
    he.natural e' he'.natural generator g
    (fun n s => ModuleCat.hom_ext (LinearMap.ext fun z => generator.component_apply n s z)) (𝟙 _)
    (fun n s => 𝟙 _) (fun n s => by rw [HomologicalComplex.id_f, Category.id_comp, Category.comp_id])
    T.target (fun n s z => ?_)
  refine coefficient_ext (ρ : S →+* k) coordinates.coefficients X₀.X
    (fun P : AffinePair m (inter F.opens s) => φ ⁻¹ᵁ P.source)
    (fun P => preimage_source_le_inter φ hAffine F s P) (preimage_inter_covered φ hAffine F s)
    _ _ fun P => ?_
  have hVW : P.target ≤ inter K.U (generator.chart ∘ s) := by
    rw [hgenerator]
    exact P.le_target.trans (F.targetTupleLE s)
  have h₀ : φ ⁻¹ᵁ P.source ≤ m₀.left ⁻¹ᵁ (φ ⁻¹ᵁ P.target) := by
    rw [← Scheme.Hom.comp_preimage, hm₀, Scheme.Hom.comp_preimage]
    exact φ.preimage_mono P.le_preimage
  have hKle : inter (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K).U
      (generator.chart ∘ s) ≤ φ ⁻¹ᵁ inter K.U (generator.chart ∘ s) :=
    (preimage_inter φ K.U (generator.chart ∘ s)).ge
  have key : X₀.X.left.presheaf.map (homOfLE hKle).op ≫
      m₀.left.appLE _ _ (generator.tupleMapsTo n s) ≫
      X₀.X.left.presheaf.map (homOfLE (preimage_source_le_inter φ hAffine F s P)).op =
      X₀.X.left.presheaf.map (homOfLE (φ.preimage_mono hVW)).op ≫
        m₀.left.appLE (φ ⁻¹ᵁ P.target) (φ ⁻¹ᵁ P.source) h₀ := by
    rw [Scheme.Hom.map_appLE_assoc, Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ P.source)
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ P.target)
  letI := sectionAlg p P.source
  letI := sectionAlg p P.target
  have hcomp : (structureSections X₀.X).map
        (eqToIso (preimage_inter φ K.U (generator.chart ∘ s)).symm).op.hom ≫ g n s ≫
        (structureSections X₀.X).map (homOfLE (preimage_source_le_inter φ hAffine F s P)).op =
      (structureSections X₀.X).map (homOfLE (φ.preimage_mono hVW)).op ≫
        ModuleCat.ofHom (pullSections m₀.left m₀.w h₀).toLinearMap :=
    ModuleCat.hom_ext (LinearMap.ext fun a => congrArg (fun t => t.hom a) key)
  have hD : ∀ a, (((cechπ F.opens (derivationsAlongPresheaf (p := p) (q := p) m I) n s).hom
      ((T.target.f n).hom z)).val P).val a =
      TensorProduct.map (pullSections m hm P.le_preimage).toLinearMap LinearMap.id
        (((cechπ K.U (derivationPresheaf p I) n (generator.chart ∘ s)).hom z).val
          ⟨P.target, hVW, P.affine_target⟩ a) := by
    intro a
    refine (T.target_apply n s P z a).trans ?_
    rw [cech_component_congr p I z (F.target ∘ s) (generator.chart ∘ s)
      (congrArg (· ∘ s) hgenerator.symm) P.target (P.le_target.trans (F.targetTupleLE s)) hVW
      P.affine_target]
  apply (coordinates.equiv Γ(X₀.X.left, φ ⁻¹ᵁ P.source)).injective
  exact target_pair_coordinates ρ I hI X₀ p φ hφ m hm m₀ hm₀ hAffine hU ε hunit coordinates e he
    e' he' (inter_opens_le_preimage F s) (isAffineOpen_preimage_inter_fst φ hAffine F s)
    (isAffineOpen_preimage_inter φ hAffine K (generator.chart ∘ s)) P hVW h₀ _ _ hD _ _ _ (g n s) _
    hcomp

end DoublingFaces


theorem closedFibreCech_doubling_faces_aux
    {k S : Type u} [Field k] [CommRing S] [Algebra k S]
    (ρ : S →ₐ[k] k) (I : Ideal S) (hI : I * RingHom.ker ρ.toRingHom = ⊥)
    (X₀ : CommGrp (Over (Spec (CommRingCat.of k)))) {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of S)) (φ : X₀.X.left ⟶ X)
    (hφ : IsPullback φ X₀.X.hom p (σ[(ρ : S →+* k)]))
    [X₀.X.left.IsSeparated] (m : X ⟶ X) (hm : m ≫ p = p)
    (hdouble : (dbl[X₀.X]).left ≫ φ = φ ≫ m)
    {K : X.OrderedAffineCover} (F : MorphismCover m K K)
    (hAffine : ∀ U : X.Opens, IsAffineOpen U → IsAffineOpen (φ ⁻¹ᵁ U))
    (T : ComparisonMaps (p := p) (q := p) m hm I F)
    (refinement : CechPullback (𝟙 X₀.X)
      (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K)
      (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover))
    (doubling : CechPullback (dbl[X₀.X])
      (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K)
      (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover))
    (hrefinement : refinement.chart = F.source.index) (hdoubling : doubling.chart = F.target)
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
      DerivationCoordinateFamily (ρ : S →+* k) coordinates.coefficients X₀.X p I φ)
    (he : IsDerivationTensorCoordinates ρ I X₀ p φ hU ε hunit coordinates e)
    (e' : letI := sectionAlg X₀.X.hom U
      AlongCoordinateFamily (ρ : S →+* k) coordinates.coefficients X₀.X p I φ m)
    (he' : IsAlongTensorCoordinates ρ I X₀ p φ m (dbl[X₀.X]) hU ε hunit coordinates e') :
    letI := sectionAlg X₀.X.hom U
    let E := (coefficientFunctor (ρ : S →+* k) coordinates.coefficients).mapHomologicalComplex
      (ComplexShape.up ℕ)
    let eC := derivationCechIso (ρ : S →+* k) coordinates.coefficients X₀.X p I φ hAffine K e
      he.natural
    let eD := morphismCechIso (ρ : S →+* k) coordinates.coefficients X₀.X p I φ hAffine m F e'
      he'.natural
    T.source ≫ eD.hom = eC.hom ≫ ((2 : ℕ) • E.map refinement.cochain) ∧
      T.target ≫ eD.hom = eC.hom ≫ E.map doubling.cochain := by
  intro E eC eD
  letI := sectionAlg X₀.X.hom U
  have hτ : AbelianDeformGeneratorFacesSteps.IsCoefficientDifferential X₀ (dbl[X₀.X]) hU ε hunit
      coordinates
      ((2 : ℕ) • 𝟙 coordinates.coefficients) := by
    refine ⟨?_⟩
    intro C E' _ _ _ _ _ _ src tgt v w hcharts hderiv t ht
    rw [AbelianDeformAffineCoordinatesProofs.translatedAffineChartCoordinates_doubling X₀
      (AbelianDeformAffineCoordinatesProofs.affineOpenOver X₀.X hU) ε (hunit C) src tgt
      (IsScalarTower.toAlgHom k E' C) hcharts v w (fun _ => rfl) hderiv, ← ht, ← map_add]
    congr 1
    rw [two_nsmul, ModuleCat.hom_add, ModuleCat.hom_id, LinearMap.lTensor_add,
      LinearMap.lTensor_id, LinearMap.add_apply, LinearMap.id_apply]
  have hsource := closedFibreCech_source_face ρ I hI X₀ p φ hφ m hm (dbl[X₀.X]) hdouble F hAffine T
    refinement hrefinement hU ε hunit coordinates e he e' he' ((2 : ℕ) • 𝟙 coordinates.coefficients)
    hτ
  rw [coefficientMap_nsmul_eq, Preadditive.comp_nsmul, Category.comp_id] at hsource
  exact ⟨hsource, closedFibreCech_target_face ρ I hI X₀ p φ hφ m hm (dbl[X₀.X]) hdouble F hAffine
    T doubling hdoubling hU ε hunit coordinates e he e' he'⟩

#print axioms exists_closedFibre_derivationsOn_tensorCoordinates_aux
#print axioms exists_closedFibre_derivationsAlongOn_tensorCoordinates_aux
#print axioms closedFibreCech_doubling_faces_aux
#print axioms coefficientMap_nsmul_eq
#print axioms closedFibreCech_source_face
#print axioms closedFibreCech_target_face

end HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformTangentCoordinates
