module

public import HodgeLean.Foundations.Library.Families.AbelianDeformTangentCoordinatesGlue
import all HodgeLean.Foundations.Library.Families.AbelianDeformTensorGluing
import all HodgeLean.Foundations.Library.Families.AbelianDeformTangentCoordinatesGlue

/-! # Gluing translated tensor coordinates of derivations along an endomorphism

On an affine pair of opens, a closed-fibre derivation along the reduced
endomorphism lifts through the coefficient identification on the source, and
translated chart coordinates on the target chart identify such derivations with
tensors on the source. These local identifications are compatible with
restriction of pairs, so over a paired open whose source has affine closed-fibre
preimage they glue to an identification of compatible derivations along the
endomorphism with tensored sections on the source.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformTangentCoordinatesAlongGlue

open AbelianDeformGluing AbelianDeformMorphism AbelianDeformCohomology
open AbelianDeformTangentCoordinates AbelianDeformTensorGluing AbelianDeformTangentCoordinatesGlue

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom
local notation "sectionRes" => Scheme.TwoAffineOpenCover.restrictAlgHom

section Chart

open AbelianDeformAffineCoordinatesProofs (translatedAffineChartCoordinates
  translatedAffineChartCoordinates_bijective translatedAffineChartCoordinates_natural
  translatedAffineChartCoordinates_restrict translatedAffineChartCoordinates_add affineOpenOver
  affineOver affineOverMap commGroupOfPoints tensorMap_smul_base)

variable {k S : Type u} [Field k] [CommRing S] [Algebra k S] (I : Ideal S)
variable (X₀ : CommGrp (Over (Spec (CommRingCat.of k)))) {U : X₀.X.left.Opens}
variable (hU : IsAffineOpen U) (ε : letI := sectionAlg X₀.X.hom U; Γ(X₀.X.left, U) →ₐ[k] k)
variable (hunit : letI := sectionAlg X₀.X.hom U
  ∀ (A : Type u) [CommRing A] [Algebra k A],
    letI := commGroupOfPoints (affineOver k A) X₀
    affineOverMap ((Algebra.ofId k A).comp ε) ≫ affineOpenOver X₀.X hU = 1)
variable (coordinates : letI := sectionAlg X₀.X.hom U
  AugmentationDerivationCoordinates (I := I) ε)

/-- The derivation on an affine chart, with values in a coefficient algebra over it,
whose translated chart coordinates are the given tensor. -/
private noncomputable def chartDerivation {A C : Type u} [CommRing A] [CommRing C] [Algebra k A]
    [Algebra k C] [Algebra C A] [IsScalarTower k C A] (src : affineOver k C ⟶ X₀.X)
    [IsOpenImmersion src.left]
    (y : letI := sectionAlg X₀.X.hom U; A ⊗[k] coordinates.coefficients) :
    Derivation k C (A ⊗[k] I) :=
  letI := sectionAlg X₀.X.hom U
  Function.surjInv (translatedAffineChartCoordinates_bijective (M := A ⊗[k] I) X₀
    (affineOpenOver X₀.X hU) ε (hunit A) src).2 (coordinates.equiv A y)

private theorem translate_chartDerivation {A C : Type u} [CommRing A] [CommRing C] [Algebra k A]
    [Algebra k C] [Algebra C A] [IsScalarTower k C A] (src : affineOver k C ⟶ X₀.X)
    [IsOpenImmersion src.left]
    (y : letI := sectionAlg X₀.X.hom U; A ⊗[k] coordinates.coefficients) :
    letI := sectionAlg X₀.X.hom U
    translatedAffineChartCoordinates X₀ (affineOpenOver X₀.X hU) ε (hunit A) src
        (chartDerivation I X₀ hU ε hunit coordinates src y) =
      coordinates.equiv A y :=
  letI := sectionAlg X₀.X.hom U
  Function.surjInv_eq _ _

/-- A derivation with the given translated coordinates is the chart derivation. -/
private theorem chartDerivation_eq {A C : Type u} [CommRing A] [CommRing C] [Algebra k A]
    [Algebra k C] [Algebra C A] [IsScalarTower k C A] (src : affineOver k C ⟶ X₀.X)
    [IsOpenImmersion src.left]
    (y : letI := sectionAlg X₀.X.hom U; A ⊗[k] coordinates.coefficients)
    (d : Derivation k C (A ⊗[k] I))
    (hd : letI := sectionAlg X₀.X.hom U
      ∀ x, translatedAffineChartCoordinates X₀ (affineOpenOver X₀.X hU) ε (hunit A) src d x =
        coordinates.equiv A y x) :
    chartDerivation I X₀ hU ε hunit coordinates src y = d := by
  letI := sectionAlg X₀.X.hom U
  apply (translatedAffineChartCoordinates_bijective (M := A ⊗[k] I) X₀
    (affineOpenOver X₀.X hU) ε (hunit A) src).1
  rw [translate_chartDerivation]
  letI : Module Γ(X₀.X.left, U) (A ⊗[k] I) :=
    Module.compHom _ ((Algebra.ofId k A).comp ε).toRingHom
  exact Derivation.ext fun x => (hd x).symm

private theorem chartDerivation_injective {A C : Type u} [CommRing A] [CommRing C] [Algebra k A]
    [Algebra k C] [Algebra C A] [IsScalarTower k C A] (src : affineOver k C ⟶ X₀.X)
    [IsOpenImmersion src.left] :
    Function.Injective (chartDerivation I X₀ hU ε hunit coordinates (A := A) src) := by
  letI := sectionAlg X₀.X.hom U
  intro y y' h
  apply (coordinates.equiv A).injective
  rw [← translate_chartDerivation I X₀ hU ε hunit coordinates src y,
    ← translate_chartDerivation I X₀ hU ε hunit coordinates src y', h]

private theorem chartDerivation_add {A C : Type u} [CommRing A] [CommRing C] [Algebra k A]
    [Algebra k C] [Algebra C A] [IsScalarTower k C A] (src : affineOver k C ⟶ X₀.X)
    [IsOpenImmersion src.left]
    (y y' : letI := sectionAlg X₀.X.hom U; A ⊗[k] coordinates.coefficients) :
    letI := sectionAlg X₀.X.hom U
    chartDerivation I X₀ hU ε hunit coordinates src (y + y') =
      chartDerivation I X₀ hU ε hunit coordinates src y +
        chartDerivation I X₀ hU ε hunit coordinates src y' := by
  letI := sectionAlg X₀.X.hom U
  refine chartDerivation_eq I X₀ hU ε hunit coordinates src _ _ fun x => ?_
  rw [translatedAffineChartCoordinates_add, translate_chartDerivation,
    translate_chartDerivation, map_add]
  rfl

private theorem chartDerivation_smul {A C : Type u} [CommRing A] [CommRing C] [Algebra k A]
    [Algebra k C] [Algebra C A] [IsScalarTower k C A] (src : affineOver k C ⟶ X₀.X)
    [IsOpenImmersion src.left] (r : k)
    (y : letI := sectionAlg X₀.X.hom U; A ⊗[k] coordinates.coefficients) :
    letI := sectionAlg X₀.X.hom U
    chartDerivation I X₀ hU ε hunit coordinates src (r • y) =
      r • chartDerivation I X₀ hU ε hunit coordinates src y := by
  letI := sectionAlg X₀.X.hom U
  refine chartDerivation_eq I X₀ hU ε hunit coordinates src _ _ fun x => ?_
  rw [translated_smul I X₀ hU ε hunit, translate_chartDerivation, coordinates_smul]

/-- Chart derivations are compatible with compatible maps of coefficient algebras and charts. -/
private theorem chartDerivation_restrict {A A' C E : Type u} [CommRing A] [CommRing A'] [CommRing C]
    [CommRing E] [Algebra k A] [Algebra k A'] [Algebra k C] [Algebra k E] [Algebra C A]
    [Algebra E A'] [IsScalarTower k C A] [IsScalarTower k E A']
    (tgt : affineOver k C ⟶ X₀.X) [IsOpenImmersion tgt.left]
    (src : affineOver k E ⟶ X₀.X) [IsOpenImmersion src.left]
    (f : A →ₐ[k] A') (g : C →ₐ[k] E) (hcharts : src = affineOverMap g ≫ tgt)
    (hbase : ∀ x, f (algebraMap C A x) = algebraMap E A' (g x))
    (y : letI := sectionAlg X₀.X.hom U; A ⊗[k] coordinates.coefficients) (a : C) :
    letI := sectionAlg X₀.X.hom U
    TensorProduct.map f.toLinearMap (LinearMap.id : I →ₗ[k] I)
        (chartDerivation I X₀ hU ε hunit coordinates tgt y a) =
      chartDerivation I X₀ hU ε hunit coordinates src
        (TensorProduct.map f.toLinearMap LinearMap.id y) (g a) := by
  letI := sectionAlg X₀.X.hom U
  let g' := (IsScalarTower.toAlgHom k E A').comp g
  letI : Algebra C A' := g'.toRingHom.toAlgebra
  letI : IsScalarTower k C A' := IsScalarTower.of_algHom g'
  letI : Algebra C E := g.toRingHom.toAlgebra
  letI : IsScalarTower k C E := IsScalarTower.of_algHom g
  letI : IsScalarTower C E A' := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower C E (A' ⊗[k] I) := IsScalarTower.to₁₂₄ C E A' (A' ⊗[k] I)
  let l := TensorProduct.map f.toLinearMap (LinearMap.id : I →ₗ[k] I)
  let d := chartDerivation I X₀ hU ε hunit coordinates tgt y
  let d' := chartDerivation I X₀ hU ε hunit coordinates src
    (TensorProduct.map f.toLinearMap LinearMap.id y)
  have hfbase (x : C) : f (algebraMap C A x) = algebraMap C A' x := hbase x
  let e₁ : Derivation k C (A' ⊗[k] I) :=
    Derivation.mk' (l.comp d.toLinearMap) fun a b => by
      change l (d (a * b)) = a • l (d b) + b • l (d a)
      rw [Derivation.leibniz, map_add, ← algebraMap_smul A a (d b), ← algebraMap_smul A b (d a),
        tensorMap_smul_base f, tensorMap_smul_base f, hfbase, hfbase]
      exact congrArg₂ (· + ·) (algebraMap_smul A' a _) (algebraMap_smul A' b _)
  let e₂ : Derivation k C (A' ⊗[k] I) := d'.compAlgebraMap (A := C)
  have h₁ (x : Γ(X₀.X.left, U)) :
      translatedAffineChartCoordinates X₀ (affineOpenOver X₀.X hU) ε (hunit A') tgt e₁ x =
      l (translatedAffineChartCoordinates X₀ (affineOpenOver X₀.X hU) ε (hunit A) tgt d x) :=
    (translatedAffineChartCoordinates_natural (A := A) (A' := A') X₀ (affineOpenOver X₀.X hU) ε
      (hunit _) (hunit _) tgt d e₁ f l (tensorMap_smul_base f) hfbase (fun _ => rfl) x).symm
  have hid (z : A' ⊗[k] I) :
      TensorProduct.map (AlgHom.id k A').toLinearMap (LinearMap.id : I →ₗ[k] I) z = z := by
    rw [AlgHom.toLinearMap_id, TensorProduct.map_id, LinearMap.id_apply]
  have h₂ (x : Γ(X₀.X.left, U)) :
      translatedAffineChartCoordinates X₀ (affineOpenOver X₀.X hU) ε (hunit A') tgt e₂ x =
      translatedAffineChartCoordinates X₀ (affineOpenOver X₀.X hU) ε (hunit A') src d' x := by
    rw [← hid (translatedAffineChartCoordinates X₀ _ ε _ tgt e₂ x)]
    exact translatedAffineChartCoordinates_restrict (A := A') (A' := A') X₀
      (affineOpenOver X₀.X hU) ε (hunit _) (hunit _) tgt src e₂ d' (AlgHom.id k _) g hcharts
      (fun _ => rfl) (fun z => hid _) x
  have hcoord (x : Γ(X₀.X.left, U)) :
      l (translatedAffineChartCoordinates X₀ (affineOpenOver X₀.X hU) ε (hunit A) tgt d x) =
      translatedAffineChartCoordinates X₀ (affineOpenOver X₀.X hU) ε (hunit A') src d' x := by
    rw [translate_chartDerivation, translate_chartDerivation]
    exact coordinates_map I X₀ ε coordinates f y x
  have he : e₁ = e₂ := by
    apply (translatedAffineChartCoordinates_bijective (A := A') (C := C) (M := A' ⊗[k] I) X₀
      (affineOpenOver X₀.X hU) ε (hunit _) tgt).1
    letI : Module Γ(X₀.X.left, U) (A' ⊗[k] I) :=
      Module.compHom _ ((Algebra.ofId k A').comp ε).toRingHom
    exact Derivation.ext fun x => by rw [h₁, h₂, hcoord]
  exact congrArg (fun e => e a) he

end Chart

section Lift

variable {k S : Type u} [Field k] [CommRing S] [Algebra k S]
variable (ρ : S →ₐ[k] k) (I : Ideal S) (hI : I * RingHom.ker ρ.toRingHom = ⊥)
variable (X₀ : CommGrp (Over (Spec (CommRingCat.of k)))) {X : Scheme.{u}}
variable (p : X ⟶ Spec (CommRingCat.of S)) (φ : X₀.X.left ⟶ X)
variable (hφ : IsPullback φ X₀.X.hom p (σ[(ρ : S →+* k)]))
variable (m : X ⟶ X) (m₀ : X₀.X ⟶ X₀.X) (hm₀ : m₀.left ≫ φ = φ ≫ m)

include hm₀ in
/-- The closed-fibre preimage of a pair over the endomorphism lies over the reduced endomorphism. -/
private theorem preimage_le_preimage {Ws Wt : X.Opens} (h : Ws ≤ m ⁻¹ᵁ Wt) :
    φ ⁻¹ᵁ Ws ≤ m₀.left ⁻¹ᵁ (φ ⁻¹ᵁ Wt) := by
  rw [← Scheme.Hom.comp_preimage, hm₀, Scheme.Hom.comp_preimage]
  exact φ.preimage_mono h

/-- Pulling closed-fibre sections back along the reduced endomorphism commutes with restriction. -/
private theorem pullSections_restrict {Vs Vs' Vt Vt' : X₀.X.left.Opens} (hs : Vs' ≤ Vs)
    (ht : Vt' ≤ Vt)
    (h₀ : Vs ≤ m₀.left ⁻¹ᵁ Vt) (h₀' : Vs' ≤ m₀.left ⁻¹ᵁ Vt') (x : Γ(X₀.X.left, Vt)) :
    sectionRes X₀.X.hom hs (pullSections m₀.left m₀.w h₀ x) =
      pullSections m₀.left m₀.w h₀' (sectionRes X₀.X.hom ht x) :=
  congrArg (fun f => f.hom x) (AbelianDeformClosedFibreProofs.appLE_restrict m₀.left hs ht h₀ h₀')

/-- Lift a closed-fibre derivation along the reduced endomorphism on an affine pair
through the coefficient identification on the source. -/
private noncomputable def liftAlong {Ws Wt : X.Opens} (hWs : IsAffineOpen Ws) (h : Ws ≤ m ⁻¹ᵁ Wt)
    (h₀ : φ ⁻¹ᵁ Ws ≤ m₀.left ⁻¹ᵁ (φ ⁻¹ᵁ Wt))
    (d : letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ Ws)
      letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ Wt)
      letI : Algebra Γ(X₀.X.left, φ ⁻¹ᵁ Wt) Γ(X₀.X.left, φ ⁻¹ᵁ Ws) :=
        (pullSections m₀.left m₀.w h₀).toRingHom.toAlgebra
      letI : IsScalarTower k Γ(X₀.X.left, φ ⁻¹ᵁ Wt) Γ(X₀.X.left, φ ⁻¹ᵁ Ws) :=
        IsScalarTower.of_algHom (pullSections m₀.left m₀.w h₀)
      Derivation k Γ(X₀.X.left, φ ⁻¹ᵁ Wt) (Γ(X₀.X.left, φ ⁻¹ᵁ Ws) ⊗[k] I)) :
    derivationsAlongAt (p := p) (q := p) m I h := by
  letI := sectionAlg p Ws
  letI := sectionAlg p Wt
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ Ws)
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ Wt)
  letI : Algebra Γ(X₀.X.left, φ ⁻¹ᵁ Wt) Γ(X₀.X.left, φ ⁻¹ᵁ Ws) :=
    (pullSections m₀.left m₀.w h₀).toRingHom.toAlgebra
  letI : IsScalarTower k Γ(X₀.X.left, φ ⁻¹ᵁ Wt) Γ(X₀.X.left, φ ⁻¹ᵁ Ws) :=
    IsScalarTower.of_algHom (pullSections m₀.left m₀.w h₀)
  let c := fibreCoefficient ρ I X₀.X.hom p φ hI hφ hWs
  have hc := fibreCoefficient_tmul ρ I X₀.X.hom p φ hI hφ hWs
  have hcomm (a : Γ(X, Wt)) : (φ.appLE Ws (φ ⁻¹ᵁ Ws) le_rfl).hom ((m.appLE Wt Ws h).hom a) =
      pullSections m₀.left m₀.w h₀ ((φ.appLE Wt (φ ⁻¹ᵁ Wt) le_rfl).hom a) := by
    have happ : m.appLE Wt Ws h ≫ φ.appLE Ws (φ ⁻¹ᵁ Ws) le_rfl =
        φ.appLE Wt (φ ⁻¹ᵁ Wt) le_rfl ≫ m₀.left.appLE (φ ⁻¹ᵁ Wt) (φ ⁻¹ᵁ Ws) h₀ := by
      rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
      have appEq (g g' : X₀.X.left ⟶ X) (hg : g = g')
          (e : φ ⁻¹ᵁ Ws ≤ g ⁻¹ᵁ Wt) (e' : φ ⁻¹ᵁ Ws ≤ g' ⁻¹ᵁ Wt) :
          g.appLE Wt (φ ⁻¹ᵁ Ws) e = g'.appLE Wt (φ ⁻¹ᵁ Ws) e' := by
        subst g'
        rfl
      exact appEq _ _ hm₀.symm _ _
    exact congrArg (fun f => f.hom a) happ
  refine ⟨
    { toFun := fun a => c.symm (d ((φ.appLE Wt (φ ⁻¹ᵁ Wt) le_rfl).hom a))
      map_add' := fun a b => by rw [map_add, map_add, map_add]
      map_smul' := fun s a => ?_ }, ?_⟩
  · apply c.injective
    rw [RingHom.id_apply, AddEquiv.apply_symm_apply,
      coefficient_base_smul ρ I X₀.X.hom p φ hI c hc, AddEquiv.apply_symm_apply,
      Algebra.smul_def, map_mul, appLE_algebraMap ρ X₀.X.hom p φ hφ, ← Algebra.smul_def,
      Derivation.map_smul]
  · intro a b
    change c.symm (d ((φ.appLE Wt (φ ⁻¹ᵁ Wt) le_rfl).hom (a * b))) =
      (m.appLE Wt Ws h).hom a • c.symm (d ((φ.appLE Wt (φ ⁻¹ᵁ Wt) le_rfl).hom b)) +
        (m.appLE Wt Ws h).hom b • c.symm (d ((φ.appLE Wt (φ ⁻¹ᵁ Wt) le_rfl).hom a))
    apply c.injective
    rw [map_add, coefficient_smul I X₀.X.hom p φ c hc, coefficient_smul I X₀.X.hom p φ c hc,
      AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, map_mul,
      Derivation.leibniz, hcomm, hcomm]
    exact congrArg₂ (· + ·) (algebraMap_smul Γ(X₀.X.left, φ ⁻¹ᵁ Ws) _ _).symm
      (algebraMap_smul Γ(X₀.X.left, φ ⁻¹ᵁ Ws) _ _).symm

private theorem liftAlong_apply {Ws Wt : X.Opens} (hWs : IsAffineOpen Ws) (h : Ws ≤ m ⁻¹ᵁ Wt)
    (h₀ : φ ⁻¹ᵁ Ws ≤ m₀.left ⁻¹ᵁ (φ ⁻¹ᵁ Wt))
    (d : letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ Ws)
      letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ Wt)
      letI : Algebra Γ(X₀.X.left, φ ⁻¹ᵁ Wt) Γ(X₀.X.left, φ ⁻¹ᵁ Ws) :=
        (pullSections m₀.left m₀.w h₀).toRingHom.toAlgebra
      letI : IsScalarTower k Γ(X₀.X.left, φ ⁻¹ᵁ Wt) Γ(X₀.X.left, φ ⁻¹ᵁ Ws) :=
        IsScalarTower.of_algHom (pullSections m₀.left m₀.w h₀)
      Derivation k Γ(X₀.X.left, φ ⁻¹ᵁ Wt) (Γ(X₀.X.left, φ ⁻¹ᵁ Ws) ⊗[k] I))
    (a : Γ(X, Wt)) :
    fibreCoefficient ρ I X₀.X.hom p φ hI hφ hWs
        ((liftAlong ρ I hI X₀ p φ hφ m m₀ hm₀ hWs h h₀ d).val a) =
      d ((φ.appLE Wt (φ ⁻¹ᵁ Wt) le_rfl).hom a) :=
  AddEquiv.apply_symm_apply _ _

/-- A lifted derivation along the endomorphism is the derivation it descends from. -/
private theorem liftAlong_eq {Ws Wt : X.Opens} (hWs : IsAffineOpen Ws) (h : Ws ≤ m ⁻¹ᵁ Wt)
    (h₀ : φ ⁻¹ᵁ Ws ≤ m₀.left ⁻¹ᵁ (φ ⁻¹ᵁ Wt))
    (D : derivationsAlongAt (p := p) (q := p) m I h)
    (d : letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ Ws)
      letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ Wt)
      letI : Algebra Γ(X₀.X.left, φ ⁻¹ᵁ Wt) Γ(X₀.X.left, φ ⁻¹ᵁ Ws) :=
        (pullSections m₀.left m₀.w h₀).toRingHom.toAlgebra
      letI : IsScalarTower k Γ(X₀.X.left, φ ⁻¹ᵁ Wt) Γ(X₀.X.left, φ ⁻¹ᵁ Ws) :=
        IsScalarTower.of_algHom (pullSections m₀.left m₀.w h₀)
      Derivation k Γ(X₀.X.left, φ ⁻¹ᵁ Wt) (Γ(X₀.X.left, φ ⁻¹ᵁ Ws) ⊗[k] I))
    (hd : ∀ a, d ((φ.appLE Wt (φ ⁻¹ᵁ Wt) le_rfl).hom a) =
      fibreCoefficient ρ I X₀.X.hom p φ hI hφ hWs (D.val a)) :
    liftAlong ρ I hI X₀ p φ hφ m m₀ hm₀ hWs h h₀ d = D := by
  letI := sectionAlg p Ws
  letI := sectionAlg p Wt
  refine Subtype.ext (LinearMap.ext fun a => ?_)
  apply (fibreCoefficient ρ I X₀.X.hom p φ hI hφ hWs).injective
  rw [liftAlong_apply, hd]

private theorem liftAlong_add {Ws Wt : X.Opens} (hWs : IsAffineOpen Ws) (h : Ws ≤ m ⁻¹ᵁ Wt)
    (h₀ : φ ⁻¹ᵁ Ws ≤ m₀.left ⁻¹ᵁ (φ ⁻¹ᵁ Wt))
    (d d' : letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ Ws)
      letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ Wt)
      letI : Algebra Γ(X₀.X.left, φ ⁻¹ᵁ Wt) Γ(X₀.X.left, φ ⁻¹ᵁ Ws) :=
        (pullSections m₀.left m₀.w h₀).toRingHom.toAlgebra
      letI : IsScalarTower k Γ(X₀.X.left, φ ⁻¹ᵁ Wt) Γ(X₀.X.left, φ ⁻¹ᵁ Ws) :=
        IsScalarTower.of_algHom (pullSections m₀.left m₀.w h₀)
      Derivation k Γ(X₀.X.left, φ ⁻¹ᵁ Wt) (Γ(X₀.X.left, φ ⁻¹ᵁ Ws) ⊗[k] I)) :
    liftAlong ρ I hI X₀ p φ hφ m m₀ hm₀ hWs h h₀ (d + d') =
      liftAlong ρ I hI X₀ p φ hφ m m₀ hm₀ hWs h h₀ d +
        liftAlong ρ I hI X₀ p φ hφ m m₀ hm₀ hWs h h₀ d' := by
  letI := sectionAlg p Ws
  letI := sectionAlg p Wt
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ Ws)
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ Wt)
  letI : Algebra Γ(X₀.X.left, φ ⁻¹ᵁ Wt) Γ(X₀.X.left, φ ⁻¹ᵁ Ws) :=
    (pullSections m₀.left m₀.w h₀).toRingHom.toAlgebra
  letI : IsScalarTower k Γ(X₀.X.left, φ ⁻¹ᵁ Wt) Γ(X₀.X.left, φ ⁻¹ᵁ Ws) :=
    IsScalarTower.of_algHom (pullSections m₀.left m₀.w h₀)
  refine liftAlong_eq ρ I hI X₀ p φ hφ m m₀ hm₀ hWs h h₀ _ _ fun a => ?_
  rw [Derivation.add_apply, Submodule.coe_add, LinearMap.add_apply, map_add, liftAlong_apply,
    liftAlong_apply]

private theorem liftAlong_smul {Ws Wt : X.Opens} (hWs : IsAffineOpen Ws) (h : Ws ≤ m ⁻¹ᵁ Wt)
    (h₀ : φ ⁻¹ᵁ Ws ≤ m₀.left ⁻¹ᵁ (φ ⁻¹ᵁ Wt)) (s : S)
    (d : letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ Ws)
      letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ Wt)
      letI : Algebra Γ(X₀.X.left, φ ⁻¹ᵁ Wt) Γ(X₀.X.left, φ ⁻¹ᵁ Ws) :=
        (pullSections m₀.left m₀.w h₀).toRingHom.toAlgebra
      letI : IsScalarTower k Γ(X₀.X.left, φ ⁻¹ᵁ Wt) Γ(X₀.X.left, φ ⁻¹ᵁ Ws) :=
        IsScalarTower.of_algHom (pullSections m₀.left m₀.w h₀)
      Derivation k Γ(X₀.X.left, φ ⁻¹ᵁ Wt) (Γ(X₀.X.left, φ ⁻¹ᵁ Ws) ⊗[k] I)) :
    liftAlong ρ I hI X₀ p φ hφ m m₀ hm₀ hWs h h₀ (ρ s • d) =
      s • liftAlong ρ I hI X₀ p φ hφ m m₀ hm₀ hWs h h₀ d := by
  letI := sectionAlg p Ws
  letI := sectionAlg p Wt
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ Ws)
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ Wt)
  letI : Algebra Γ(X₀.X.left, φ ⁻¹ᵁ Wt) Γ(X₀.X.left, φ ⁻¹ᵁ Ws) :=
    (pullSections m₀.left m₀.w h₀).toRingHom.toAlgebra
  letI : IsScalarTower k Γ(X₀.X.left, φ ⁻¹ᵁ Wt) Γ(X₀.X.left, φ ⁻¹ᵁ Ws) :=
    IsScalarTower.of_algHom (pullSections m₀.left m₀.w h₀)
  refine liftAlong_eq ρ I hI X₀ p φ hφ m m₀ hm₀ hWs h h₀ _ _ fun a => ?_
  rw [Derivation.smul_apply, Submodule.coe_smul, LinearMap.smul_apply,
    coefficient_base_smul ρ I X₀.X.hom p φ hI _ (fibreCoefficient_tmul ρ I X₀.X.hom p φ hI hφ hWs),
    liftAlong_apply]

private theorem liftAlong_injective {Ws Wt : X.Opens} (hWs : IsAffineOpen Ws)
    (hWt : IsAffineOpen Wt)
    (h : Ws ≤ m ⁻¹ᵁ Wt) (h₀ : φ ⁻¹ᵁ Ws ≤ m₀.left ⁻¹ᵁ (φ ⁻¹ᵁ Wt))
    {d d' : letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ Ws)
      letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ Wt)
      letI : Algebra Γ(X₀.X.left, φ ⁻¹ᵁ Wt) Γ(X₀.X.left, φ ⁻¹ᵁ Ws) :=
        (pullSections m₀.left m₀.w h₀).toRingHom.toAlgebra
      letI : IsScalarTower k Γ(X₀.X.left, φ ⁻¹ᵁ Wt) Γ(X₀.X.left, φ ⁻¹ᵁ Ws) :=
        IsScalarTower.of_algHom (pullSections m₀.left m₀.w h₀)
      Derivation k Γ(X₀.X.left, φ ⁻¹ᵁ Wt) (Γ(X₀.X.left, φ ⁻¹ᵁ Ws) ⊗[k] I)}
    (hd : liftAlong ρ I hI X₀ p φ hφ m m₀ hm₀ hWs h h₀ d =
      liftAlong ρ I hI X₀ p φ hφ m m₀ hm₀ hWs h h₀ d') : d = d' := by
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ Ws)
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ Wt)
  letI : Algebra Γ(X₀.X.left, φ ⁻¹ᵁ Wt) Γ(X₀.X.left, φ ⁻¹ᵁ Ws) :=
    (pullSections m₀.left m₀.w h₀).toRingHom.toAlgebra
  letI : IsScalarTower k Γ(X₀.X.left, φ ⁻¹ᵁ Wt) Γ(X₀.X.left, φ ⁻¹ᵁ Ws) :=
    IsScalarTower.of_algHom (pullSections m₀.left m₀.w h₀)
  refine descent_unique ρ X₀.X.hom p φ hφ hWt d d' fun a => ?_
  rw [← liftAlong_apply ρ I hI X₀ p φ hφ m m₀ hm₀ hWs h h₀ d a,
    ← liftAlong_apply ρ I hI X₀ p φ hφ m m₀ hm₀ hWs h h₀ d' a, hd]

/-- Every point of the closed-fibre preimage of a source open over a target open lies
over an affine pair inside them.
Source: Mathlib v4.36.0, `AlgebraicGeometry.Scheme.isBasis_affineOpens`. -/
private theorem exists_pair_nbhd {Ss St : X.Opens} (hS : Ss ≤ m ⁻¹ᵁ St) {x : X₀.X.left}
    (hx : x ∈ φ ⁻¹ᵁ Ss) :
    ∃ Vs Vt : X.Opens, Vs ≤ Ss ∧ Vt ≤ St ∧ IsAffineOpen Vs ∧ IsAffineOpen Vt ∧
      Vs ≤ m ⁻¹ᵁ Vt ∧ x ∈ φ ⁻¹ᵁ Vs := by
  have hxs : φ x ∈ Ss := hx
  have hxt : m (φ x) ∈ St := hS hxs
  obtain ⟨_, ⟨Vt, hVt, rfl⟩, hxVt, hVtS : Vt ≤ St⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxt St.2
  have hxst : φ x ∈ Ss ⊓ m ⁻¹ᵁ Vt := ⟨hxs, hxVt⟩
  obtain ⟨_, ⟨Vs, hVs, rfl⟩, hxVs, hVsS : Vs ≤ Ss ⊓ m ⁻¹ᵁ Vt⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxst (Ss ⊓ m ⁻¹ᵁ Vt).2
  exact ⟨Vs, Vt, hVsS.trans inf_le_left, hVtS, hVs, hVt, hVsS.trans inf_le_right, hxVs⟩

end Lift

section DerivationsAlong

open AbelianDeformAffineCoordinatesProofs (translatedAffineChartCoordinates
  translatedAffineChartCoordinates_restrict affineOpenOver affineOpenOver_restrict affineOver
  affineOverMap commGroupOfPoints)

variable {k S : Type u} [Field k] [CommRing S] [Algebra k S]
variable (ρ : S →ₐ[k] k) (I : Ideal S) (hI : I * RingHom.ker ρ.toRingHom = ⊥)
variable (X₀ : CommGrp (Over (Spec (CommRingCat.of k)))) {X : Scheme.{u}}
variable (p : X ⟶ Spec (CommRingCat.of S)) (φ : X₀.X.left ⟶ X)
variable (hφ : IsPullback φ X₀.X.hom p (σ[(ρ : S →+* k)]))
variable (m : X ⟶ X) (hm : m ≫ p = p) (m₀ : X₀.X ⟶ X₀.X) (hm₀ : m₀.left ≫ φ = φ ≫ m)
variable {U : X₀.X.left.Opens}
variable (hU : IsAffineOpen U) (ε : letI := sectionAlg X₀.X.hom U; Γ(X₀.X.left, U) →ₐ[k] k)
variable (hunit : letI := sectionAlg X₀.X.hom U
  ∀ (A : Type u) [CommRing A] [Algebra k A],
    letI := commGroupOfPoints (affineOver k A) X₀
    affineOverMap ((Algebra.ofId k A).comp ε) ≫ affineOpenOver X₀.X hU = 1)
variable (coordinates : letI := sectionAlg X₀.X.hom U
  AugmentationDerivationCoordinates (I := I) ε)

/-- The derivation along the endomorphism on an affine pair whose descent has the given
translated tensor coordinates on the target chart. -/
private noncomputable def tensorAlongAt {Ws Wt : X.Opens} (hWs : IsAffineOpen Ws)
    (hWt : IsAffineOpen Wt)
    (h : Ws ≤ m ⁻¹ᵁ Wt)
    (y : letI := sectionAlg X₀.X.hom U; letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ Ws)
      Γ(X₀.X.left, φ ⁻¹ᵁ Ws) ⊗[k] coordinates.coefficients) :
    derivationsAlongAt (p := p) (q := p) m I h :=
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ Ws)
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ Wt)
  letI : Algebra Γ(X₀.X.left, φ ⁻¹ᵁ Wt) Γ(X₀.X.left, φ ⁻¹ᵁ Ws) :=
    (pullSections m₀.left m₀.w (preimage_le_preimage X₀ φ m m₀ hm₀ h)).toRingHom.toAlgebra
  letI : IsScalarTower k Γ(X₀.X.left, φ ⁻¹ᵁ Wt) Γ(X₀.X.left, φ ⁻¹ᵁ Ws) :=
    IsScalarTower.of_algHom (pullSections m₀.left m₀.w (preimage_le_preimage X₀ φ m m₀ hm₀ h))
  liftAlong ρ I hI X₀ p φ hφ m m₀ hm₀ hWs h (preimage_le_preimage X₀ φ m m₀ hm₀ h)
    (chartDerivation I X₀ hU ε hunit coordinates
      (affineOpenOver X₀.X (isAffineOpen_preimage ρ X₀.X.hom p φ hφ hWt)) y)

private theorem tensorAlongAt_restrict {Ws Wt Ws' Wt' : X.Opens} (hWs : IsAffineOpen Ws)
    (hWt : IsAffineOpen Wt) (h : Ws ≤ m ⁻¹ᵁ Wt) (hWs' : IsAffineOpen Ws')
    (hWt' : IsAffineOpen Wt') (h' : Ws' ≤ m ⁻¹ᵁ Wt') (s : Ws' ≤ Ws) (t : Wt' ≤ Wt)
    (y : letI := sectionAlg X₀.X.hom U; letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ Ws)
      Γ(X₀.X.left, φ ⁻¹ᵁ Ws) ⊗[k] coordinates.coefficients) (x : Γ(X, Wt)) :
    letI := sectionAlg X₀.X.hom U
    restrictIdealCoefficient p I s
        ((tensorAlongAt ρ I hI X₀ p φ hφ m m₀ hm₀ hU ε hunit coordinates hWs hWt h y).val x) =
      (tensorAlongAt ρ I hI X₀ p φ hφ m m₀ hm₀ hU ε hunit coordinates hWs' hWt' h'
        (restrictIdealCoefficient X₀.X.hom coordinates.coefficients (φ.preimage_mono s) y)).val
          (sectionRes p t x) := by
  letI := sectionAlg X₀.X.hom U
  letI := sectionAlg p Ws
  letI := sectionAlg p Ws'
  letI := sectionAlg p Wt
  letI := sectionAlg p Wt'
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ Ws)
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ Ws')
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ Wt)
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ Wt')
  have h₀ := preimage_le_preimage X₀ φ m m₀ hm₀ h
  have h₀' := preimage_le_preimage X₀ φ m m₀ hm₀ h'
  letI : Algebra Γ(X₀.X.left, φ ⁻¹ᵁ Wt) Γ(X₀.X.left, φ ⁻¹ᵁ Ws) :=
    (pullSections m₀.left m₀.w h₀).toRingHom.toAlgebra
  letI : IsScalarTower k Γ(X₀.X.left, φ ⁻¹ᵁ Wt) Γ(X₀.X.left, φ ⁻¹ᵁ Ws) :=
    IsScalarTower.of_algHom (pullSections m₀.left m₀.w h₀)
  letI : Algebra Γ(X₀.X.left, φ ⁻¹ᵁ Wt') Γ(X₀.X.left, φ ⁻¹ᵁ Ws') :=
    (pullSections m₀.left m₀.w h₀').toRingHom.toAlgebra
  letI : IsScalarTower k Γ(X₀.X.left, φ ⁻¹ᵁ Wt') Γ(X₀.X.left, φ ⁻¹ᵁ Ws') :=
    IsScalarTower.of_algHom (pullSections m₀.left m₀.w h₀')
  apply (fibreCoefficient ρ I X₀.X.hom p φ hI hφ hWs').injective
  rw [coefficient_restrict I X₀.X.hom p φ s _ (fibreCoefficient_tmul ρ I X₀.X.hom p φ hI hφ hWs) _
    (fibreCoefficient_tmul ρ I X₀.X.hom p φ hI hφ hWs')]
  unfold tensorAlongAt
  rw [liftAlong_apply, liftAlong_apply]
  have hres := chartDerivation_restrict I X₀ hU ε hunit coordinates
    (affineOpenOver X₀.X (isAffineOpen_preimage ρ X₀.X.hom p φ hφ hWt))
    (affineOpenOver X₀.X (isAffineOpen_preimage ρ X₀.X.hom p φ hφ hWt'))
    (sectionRes X₀.X.hom (φ.preimage_mono s)) (sectionRes X₀.X.hom (φ.preimage_mono t))
    (affineOpenOver_restrict X₀.X _ _ (φ.preimage_mono t))
    (pullSections_restrict X₀ m₀ (φ.preimage_mono s) (φ.preimage_mono t) h₀ h₀') y
    ((φ.appLE Wt (φ ⁻¹ᵁ Wt) le_rfl).hom x)
  refine hres.trans (congrArg _ ?_)
  exact congrArg (fun f => f.hom x)
    (AbelianDeformClosedFibreProofs.appLE_restrict φ (φ.preimage_mono t) t le_rfl le_rfl)

/-- Compatible derivations along the endomorphism on a paired open with given translated
tensor coordinates. -/
private noncomputable def tensorDerivationsAlongOn (W : X.Opens × X.Opens)
    (t : letI := sectionAlg X₀.X.hom U; letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ W.1)
      Γ(X₀.X.left, φ ⁻¹ᵁ W.1) ⊗[k] coordinates.coefficients) :
    derivationsAlongOn (p := p) (q := p) m I W :=
  letI := sectionAlg X₀.X.hom U
  ⟨fun P => tensorAlongAt ρ I hI X₀ p φ hφ m m₀ hm₀ hU ε hunit coordinates P.affine_source
      P.affine_target P.le_preimage
      (restrictIdealCoefficient X₀.X.hom coordinates.coefficients
          (φ.preimage_mono P.le_source) t), by
    intro P Q s t' a
    have h := tensorAlongAt_restrict ρ I hI X₀ p φ hφ m m₀ hm₀ hU ε hunit coordinates
      Q.affine_source Q.affine_target Q.le_preimage P.affine_source P.affine_target P.le_preimage
      s t' (restrictIdealCoefficient X₀.X.hom coordinates.coefficients
          (φ.preimage_mono Q.le_source) t) a
    rw [restrictIdealCoefficient_comp] at h
    exact h⟩

/-- The tensor coordinates of compatible derivations along the endomorphism, as a linear
map over the base. -/
private noncomputable def tensorDerivationsAlongOnLinear (W : X.Opens × X.Opens) :
    letI := sectionAlg X₀.X.hom U
    letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ W.1)
    letI : Module S (Γ(X₀.X.left, φ ⁻¹ᵁ W.1) ⊗[k] coordinates.coefficients) :=
      Module.compHom _ (ρ : S →+* k)
    (Γ(X₀.X.left, φ ⁻¹ᵁ W.1) ⊗[k] coordinates.coefficients) →ₗ[S]
      derivationsAlongOn (p := p) (q := p) m I W := by
  letI := sectionAlg X₀.X.hom U
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ W.1)
  letI : Module S (Γ(X₀.X.left, φ ⁻¹ᵁ W.1) ⊗[k] coordinates.coefficients) :=
    Module.compHom _ (ρ : S →+* k)
  refine
    { toFun := tensorDerivationsAlongOn ρ I hI X₀ p φ hφ m m₀ hm₀ hU ε hunit coordinates W
      map_add' := fun t t' => Subtype.ext (funext fun P => ?_)
      map_smul' := fun s t => Subtype.ext (funext fun P => ?_) }
  · letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ P.source)
    change tensorAlongAt ρ I hI X₀ p φ hφ m m₀ hm₀ hU ε hunit coordinates P.affine_source
        P.affine_target P.le_preimage
        (restrictIdealCoefficient X₀.X.hom coordinates.coefficients
            (φ.preimage_mono P.le_source) (t + t')) =
      tensorAlongAt ρ I hI X₀ p φ hφ m m₀ hm₀ hU ε hunit coordinates P.affine_source
          P.affine_target P.le_preimage
          (restrictIdealCoefficient X₀.X.hom coordinates.coefficients
              (φ.preimage_mono P.le_source) t) +
        tensorAlongAt ρ I hI X₀ p φ hφ m m₀ hm₀ hU ε hunit coordinates P.affine_source
          P.affine_target P.le_preimage
          (restrictIdealCoefficient X₀.X.hom coordinates.coefficients
              (φ.preimage_mono P.le_source) t')
    rw [map_add]
    unfold tensorAlongAt
    rw [chartDerivation_add, liftAlong_add]
  · letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ P.source)
    change tensorAlongAt ρ I hI X₀ p φ hφ m m₀ hm₀ hU ε hunit coordinates P.affine_source
        P.affine_target P.le_preimage
        (restrictIdealCoefficient X₀.X.hom coordinates.coefficients
            (φ.preimage_mono P.le_source) (ρ s • t)) =
      s • tensorAlongAt ρ I hI X₀ p φ hφ m m₀ hm₀ hU ε hunit coordinates P.affine_source
          P.affine_target P.le_preimage
          (restrictIdealCoefficient X₀.X.hom coordinates.coefficients
              (φ.preimage_mono P.le_source) t)
    rw [map_smul]
    unfold tensorAlongAt
    rw [chartDerivation_smul, liftAlong_smul]

private theorem tensorDerivationsAlongOn_injective (W : X.Opens × X.Opens) (hW : W.1 ≤ m ⁻¹ᵁ W.2) :
    Function.Injective
      (tensorDerivationsAlongOn ρ I hI X₀ p φ hφ m m₀ hm₀ hU ε hunit coordinates W) := by
  letI := sectionAlg X₀.X.hom U
  intro t t' h
  refine tensor_eq_of_locally_eq X₀.X.hom coordinates.coefficients
    (fun P : AffinePair m W => φ ⁻¹ᵁ P.source)
    (fun P => φ.preimage_mono P.le_source) (fun x hx => ?_) t t' fun P => ?_
  · obtain ⟨Vs, Vt, hVs, hVt, hVsa, hVta, hpre, hxV⟩ := exists_pair_nbhd X₀ φ m hW hx
    exact ⟨⟨Vs, Vt, hVs, hVt, hVsa, hVta, hpre⟩, hxV⟩
  · have hP : tensorAlongAt ρ I hI X₀ p φ hφ m m₀ hm₀ hU ε hunit coordinates P.affine_source
        P.affine_target P.le_preimage
        (restrictIdealCoefficient X₀.X.hom coordinates.coefficients
            (φ.preimage_mono P.le_source) t) =
        tensorAlongAt ρ I hI X₀ p φ hφ m m₀ hm₀ hU ε hunit coordinates P.affine_source
        P.affine_target P.le_preimage
        (restrictIdealCoefficient X₀.X.hom coordinates.coefficients
            (φ.preimage_mono P.le_source) t') :=
      congrArg (fun D : derivationsAlongOn (p := p) (q := p) m I W => D.val P) h
    letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ P.source)
    letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ P.target)
    letI : Algebra Γ(X₀.X.left, φ ⁻¹ᵁ P.target) Γ(X₀.X.left, φ ⁻¹ᵁ P.source) :=
      (pullSections m₀.left m₀.w
        (preimage_le_preimage X₀ φ m m₀ hm₀ P.le_preimage)).toRingHom.toAlgebra
    letI : IsScalarTower k Γ(X₀.X.left, φ ⁻¹ᵁ P.target) Γ(X₀.X.left, φ ⁻¹ᵁ P.source) :=
      IsScalarTower.of_algHom
        (pullSections m₀.left m₀.w (preimage_le_preimage X₀ φ m m₀ hm₀ P.le_preimage))
    exact chartDerivation_injective I X₀ hU ε hunit coordinates
      (affineOpenOver X₀.X (isAffineOpen_preimage ρ X₀.X.hom p φ hφ P.affine_target))
      (liftAlong_injective ρ I hI X₀ p φ hφ m m₀ hm₀ P.affine_source P.affine_target
        P.le_preimage _ hP)

include hm in
private theorem tensorDerivationsAlongOn_surjective (W : X.Opens × X.Opens) (hW : W.1 ≤ m ⁻¹ᵁ W.2)
    (hW₀ : IsAffineOpen (φ ⁻¹ᵁ W.1)) :
    Function.Surjective
      (tensorDerivationsAlongOn ρ I hI X₀ p φ hφ m m₀ hm₀ hU ε hunit coordinates W) := by
  letI := sectionAlg X₀.X.hom U
  intro D
  have hdesc (P : AffinePair m W) :
      letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ P.source)
      letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ P.target)
      letI : Algebra Γ(X₀.X.left, φ ⁻¹ᵁ P.target) Γ(X₀.X.left, φ ⁻¹ᵁ P.source) :=
        (pullSections m₀.left m₀.w
          (preimage_le_preimage X₀ φ m m₀ hm₀ P.le_preimage)).toRingHom.toAlgebra
      letI : IsScalarTower k Γ(X₀.X.left, φ ⁻¹ᵁ P.target) Γ(X₀.X.left, φ ⁻¹ᵁ P.source) :=
        IsScalarTower.of_algHom
          (pullSections m₀.left m₀.w (preimage_le_preimage X₀ φ m m₀ hm₀ P.le_preimage))
      ∃ d : Derivation k Γ(X₀.X.left, φ ⁻¹ᵁ P.target)
          (Γ(X₀.X.left, φ ⁻¹ᵁ P.source) ⊗[k] I),
        ∀ a, d ((φ.appLE P.target (φ ⁻¹ᵁ P.target) le_rfl).hom a) =
          fibreCoefficient ρ I X₀.X.hom p φ hI hφ P.affine_source ((D.val P).val a) := by
    letI := sectionAlg p P.source
    letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ P.source)
    letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ P.target)
    obtain ⟨c, hc, hdc⟩ := AbelianDeformClosedFibreProofs.exists_closedFibre_derivations_on_sections
      m m₀.left φ φ hm m₀.w hm₀ P.affine_source P.affine_target P.le_preimage
      (preimage_le_preimage X₀ φ m m₀ hm₀ P.le_preimage) ρ I hI hφ hφ
    obtain ⟨d, hd⟩ := hdc (D.val P)
    exact ⟨d, fun a => (hd a).trans (coefficient_unique I X₀.X.hom p
      (φ.appLE P.source (φ ⁻¹ᵁ P.source) le_rfl)
      (fibreCoefficient ρ I X₀.X.hom p φ hI hφ P.affine_source).toAddMonoidHom c
      (fibreCoefficient_tmul ρ I X₀.X.hom p φ hI hφ P.affine_source) hc _).symm⟩
  choose d hd using hdesc
  have hsurj (P : AffinePair m W) :=
    letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ P.source)
    letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ P.target)
    letI : Algebra Γ(X₀.X.left, φ ⁻¹ᵁ P.target) Γ(X₀.X.left, φ ⁻¹ᵁ P.source) :=
      (pullSections m₀.left m₀.w
        (preimage_le_preimage X₀ φ m m₀ hm₀ P.le_preimage)).toRingHom.toAlgebra
    letI : IsScalarTower k Γ(X₀.X.left, φ ⁻¹ᵁ P.target) Γ(X₀.X.left, φ ⁻¹ᵁ P.source) :=
      IsScalarTower.of_algHom
        (pullSections m₀.left m₀.w (preimage_le_preimage X₀ φ m m₀ hm₀ P.le_preimage))
    (coordinates.equiv Γ(X₀.X.left, φ ⁻¹ᵁ P.source)).surjective
      (translatedAffineChartCoordinates X₀ (affineOpenOver X₀.X hU) ε (hunit _)
        (affineOpenOver X₀.X (isAffineOpen_preimage ρ X₀.X.hom p φ hφ P.affine_target)) (d P))
  choose tP htP using hsurj
  have hcompat (Q P : AffinePair m W) (h : P.source ≤ Q.source ∧ P.target ≤ Q.target) :
      restrictIdealCoefficient X₀.X.hom coordinates.coefficients
          (φ.preimage_mono h.1) (tP Q) = tP P := by
    letI := sectionAlg p P.source
    letI := sectionAlg p Q.source
    letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ P.source)
    letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ Q.source)
    letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ P.target)
    letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ Q.target)
    have hP₀ := preimage_le_preimage X₀ φ m m₀ hm₀ P.le_preimage
    have hQ₀ := preimage_le_preimage X₀ φ m m₀ hm₀ Q.le_preimage
    letI : Algebra Γ(X₀.X.left, φ ⁻¹ᵁ P.target) Γ(X₀.X.left, φ ⁻¹ᵁ P.source) :=
      (pullSections m₀.left m₀.w hP₀).toRingHom.toAlgebra
    letI : IsScalarTower k Γ(X₀.X.left, φ ⁻¹ᵁ P.target) Γ(X₀.X.left, φ ⁻¹ᵁ P.source) :=
      IsScalarTower.of_algHom (pullSections m₀.left m₀.w hP₀)
    letI : Algebra Γ(X₀.X.left, φ ⁻¹ᵁ Q.target) Γ(X₀.X.left, φ ⁻¹ᵁ Q.source) :=
      (pullSections m₀.left m₀.w hQ₀).toRingHom.toAlgebra
    letI : IsScalarTower k Γ(X₀.X.left, φ ⁻¹ᵁ Q.target) Γ(X₀.X.left, φ ⁻¹ᵁ Q.source) :=
      IsScalarTower.of_algHom (pullSections m₀.left m₀.w hQ₀)
    apply (coordinates.equiv Γ(X₀.X.left, φ ⁻¹ᵁ P.source)).injective
    rw [htP P]
    letI : Module Γ(X₀.X.left, U) (Γ(X₀.X.left, φ ⁻¹ᵁ P.source) ⊗[k] I) :=
      Module.compHom _ ((Algebra.ofId k Γ(X₀.X.left, φ ⁻¹ᵁ P.source)).comp ε).toRingHom
    refine Derivation.ext fun x => ?_
    refine (coordinates_map I X₀ ε coordinates (sectionRes X₀.X.hom (φ.preimage_mono h.1)) (tP Q)
      x).symm.trans ?_
    rw [htP Q]
    exact translatedAffineChartCoordinates_restrict (A := Γ(X₀.X.left, φ ⁻¹ᵁ Q.source))
      (A' := Γ(X₀.X.left, φ ⁻¹ᵁ P.source)) (C := Γ(X₀.X.left, φ ⁻¹ᵁ Q.target))
      (E := Γ(X₀.X.left, φ ⁻¹ᵁ P.target)) X₀ (affineOpenOver X₀.X hU) ε (hunit _) (hunit _)
      (affineOpenOver X₀.X (isAffineOpen_preimage ρ X₀.X.hom p φ hφ Q.affine_target))
      (affineOpenOver X₀.X (isAffineOpen_preimage ρ X₀.X.hom p φ hφ P.affine_target)) (d Q) (d P)
      (sectionRes X₀.X.hom (φ.preimage_mono h.1)) (sectionRes X₀.X.hom (φ.preimage_mono h.2))
      (affineOpenOver_restrict X₀.X _ _ (φ.preimage_mono h.2))
      (pullSections_restrict X₀ m₀ (φ.preimage_mono h.1) (φ.preimage_mono h.2) hQ₀ hP₀)
      (AbelianDeformClosedFibreProofs.closedFibre_derivationsAlong_restrict p p X₀.X.hom X₀.X.hom
        φ φ ρ I hφ P Q h.1 h.2 D (d Q) (d P)
        (fibreCoefficient ρ I X₀.X.hom p φ hI hφ Q.affine_source)
        (fibreCoefficient ρ I X₀.X.hom p φ hI hφ P.affine_source)
        (fibreCoefficient_tmul ρ I X₀.X.hom p φ hI hφ Q.affine_source)
        (fibreCoefficient_tmul ρ I X₀.X.hom p φ hI hφ P.affine_source) (hd Q) (hd P)) x
  obtain ⟨t, ht⟩ := exists_tensor_gluing_of_refine X₀.X.hom coordinates.coefficients hW₀.isCompact
    (fun P : AffinePair m W => φ ⁻¹ᵁ P.source)
    (fun P' P => P'.source ≤ P.source ∧ P'.target ≤ P.target)
    (fun h => φ.preimage_mono h.1) (fun P => φ.preimage_mono P.le_source)
    (fun x hx => by
      obtain ⟨Vs, Vt, hVs, hVt, hVsa, hVta, hpre, hxV⟩ := exists_pair_nbhd X₀ φ m hW hx
      exact ⟨⟨Vs, Vt, hVs, hVt, hVsa, hVta, hpre⟩, hxV⟩)
    (fun Pa Pb x hxa hxb => by
      have hS : Pa.source ⊓ Pb.source ≤ m ⁻¹ᵁ (Pa.target ⊓ Pb.target) :=
        fun y hy => ⟨Pa.le_preimage hy.1, Pb.le_preimage hy.2⟩
      obtain ⟨Vs, Vt, hVs, hVt, hVsa, hVta, hpre, hxV⟩ :=
        exists_pair_nbhd X₀ φ m hS (x := x) ⟨hxa, hxb⟩
      exact ⟨⟨Vs, Vt, hVs.trans (inf_le_left.trans Pa.le_source),
        hVt.trans (inf_le_left.trans Pa.le_target), hVsa, hVta, hpre⟩,
        ⟨hVs.trans inf_le_left, hVt.trans inf_le_left⟩,
        ⟨hVs.trans inf_le_right, hVt.trans inf_le_right⟩, hxV⟩)
    tP fun Q P h => hcompat Q P h
  refine ⟨t, Subtype.ext (funext fun P => ?_)⟩
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ P.source)
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ P.target)
  letI : Algebra Γ(X₀.X.left, φ ⁻¹ᵁ P.target) Γ(X₀.X.left, φ ⁻¹ᵁ P.source) :=
    (pullSections m₀.left m₀.w
      (preimage_le_preimage X₀ φ m m₀ hm₀ P.le_preimage)).toRingHom.toAlgebra
  letI : IsScalarTower k Γ(X₀.X.left, φ ⁻¹ᵁ P.target) Γ(X₀.X.left, φ ⁻¹ᵁ P.source) :=
    IsScalarTower.of_algHom
      (pullSections m₀.left m₀.w (preimage_le_preimage X₀ φ m m₀ hm₀ P.le_preimage))
  have hdP : chartDerivation I X₀ hU ε hunit coordinates
      (affineOpenOver X₀.X (isAffineOpen_preimage ρ X₀.X.hom p φ hφ P.affine_target)) (tP P) =
      d P :=
    chartDerivation_eq I X₀ hU ε hunit coordinates _ _ _ fun x => by rw [htP P]
  change tensorAlongAt ρ I hI X₀ p φ hφ m m₀ hm₀ hU ε hunit coordinates P.affine_source
    P.affine_target P.le_preimage
    (restrictIdealCoefficient X₀.X.hom coordinates.coefficients
        (φ.preimage_mono P.le_source) t) = D.val P
  rw [ht P]
  unfold tensorAlongAt
  rw [hdP]
  exact liftAlong_eq ρ I hI X₀ p φ hφ m m₀ hm₀ P.affine_source P.le_preimage _ (D.val P) (d P)
    (hd P)

/-- The translated tensor coordinate family of compatible derivations along the endomorphism.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
private noncomputable def alongTensorFamily :
    letI := sectionAlg X₀.X.hom U
    AlongCoordinateFamily (ρ : S →+* k) coordinates.coefficients X₀.X p I φ m :=
  letI := sectionAlg X₀.X.hom U
  fun W hW hW₀ =>
    letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ W.1)
    letI : Module S (Γ(X₀.X.left, φ ⁻¹ᵁ W.1) ⊗[k] coordinates.coefficients) :=
      Module.compHom _ (ρ : S →+* k)
    (LinearEquiv.ofBijective
      (tensorDerivationsAlongOnLinear ρ I hI X₀ p φ hφ m m₀ hm₀ hU ε hunit coordinates W)
      ⟨tensorDerivationsAlongOn_injective ρ I hI X₀ p φ hφ m m₀ hm₀ hU ε hunit coordinates W hW,
        tensorDerivationsAlongOn_surjective ρ I hI X₀ p φ hφ m hm m₀ hm₀ hU ε hunit coordinates W
          hW hW₀⟩).toModuleIso.symm

private theorem alongTensorFamily_hom_apply (W : X.Opens × X.Opens) (hW : W.1 ≤ m ⁻¹ᵁ W.2)
    (hW₀ : IsAffineOpen (φ ⁻¹ᵁ W.1))
    (t : letI := sectionAlg X₀.X.hom U; letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ W.1)
      Γ(X₀.X.left, φ ⁻¹ᵁ W.1) ⊗[k] coordinates.coefficients) :
    (alongTensorFamily ρ I hI X₀ p φ hφ m hm m₀ hm₀ hU ε hunit coordinates W hW hW₀).hom.hom
      (tensorDerivationsAlongOn ρ I hI X₀ p φ hφ m m₀ hm₀ hU ε hunit coordinates W t) = t := by
  letI := sectionAlg X₀.X.hom U
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ W.1)
  letI : Module S (Γ(X₀.X.left, φ ⁻¹ᵁ W.1) ⊗[k] coordinates.coefficients) :=
    Module.compHom _ (ρ : S →+* k)
  exact (LinearEquiv.ofBijective
    (tensorDerivationsAlongOnLinear ρ I hI X₀ p φ hφ m m₀ hm₀ hU ε hunit coordinates W)
    ⟨tensorDerivationsAlongOn_injective ρ I hI X₀ p φ hφ m m₀ hm₀ hU ε hunit coordinates W hW,
      tensorDerivationsAlongOn_surjective ρ I hI X₀ p φ hφ m hm m₀ hm₀ hU ε hunit coordinates W
        hW hW₀⟩).symm_apply_apply t

private theorem alongTensorFamily_natural :
    (alongTensorFamily ρ I hI X₀ p φ hφ m hm m₀ hm₀ hU ε hunit coordinates).Natural := by
  letI := sectionAlg X₀.X.hom U
  intro W W' hle h h' hW hW'
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro D
  obtain ⟨t, rfl⟩ := tensorDerivationsAlongOn_surjective ρ I hI X₀ p φ hφ m hm m₀ hm₀ hU ε hunit
    coordinates W h hW D
  have hrestrict : restrictDerivationsAlong m I hle
      (tensorDerivationsAlongOn ρ I hI X₀ p φ hφ m m₀ hm₀ hU ε hunit coordinates W t) =
      tensorDerivationsAlongOn ρ I hI X₀ p φ hφ m m₀ hm₀ hU ε hunit coordinates W'
        (restrictIdealCoefficient X₀.X.hom coordinates.coefficients
            (φ.preimage_mono (monotone_fst hle)) t) := by
    refine Subtype.ext (funext fun P => ?_)
    change tensorAlongAt ρ I hI X₀ p φ hφ m m₀ hm₀ hU ε hunit coordinates P.affine_source
        P.affine_target P.le_preimage
        (restrictIdealCoefficient X₀.X.hom coordinates.coefficients
          (φ.preimage_mono (P.le_source.trans hle.1)) t) =
      tensorAlongAt ρ I hI X₀ p φ hφ m m₀ hm₀ hU ε hunit coordinates P.affine_source
        P.affine_target P.le_preimage
        (restrictIdealCoefficient X₀.X.hom coordinates.coefficients (φ.preimage_mono P.le_source)
          (restrictIdealCoefficient X₀.X.hom coordinates.coefficients
              (φ.preimage_mono (monotone_fst hle)) t))
    rw [restrictIdealCoefficient_comp]
  change (alongTensorFamily ρ I hI X₀ p φ hφ m hm m₀ hm₀ hU ε hunit coordinates W' h' hW').hom.hom
      (restrictDerivationsAlong m I hle
        (tensorDerivationsAlongOn ρ I hI X₀ p φ hφ m m₀ hm₀ hU ε hunit coordinates W t)) =
    ((coefficientFunctor (ρ : S →+* k) coordinates.coefficients).map
      ((structureSections X₀.X).map (homOfLE (φ.preimage_mono (monotone_fst hle))).op)).hom
      ((alongTensorFamily ρ I hI X₀ p φ hφ m hm m₀ hm₀ hU ε hunit coordinates W h hW).hom.hom
        (tensorDerivationsAlongOn ρ I hI X₀ p φ hφ m m₀ hm₀ hU ε hunit coordinates W t))
  rw [hrestrict, alongTensorFamily_hom_apply, alongTensorFamily_hom_apply]
  rfl

private theorem alongTensorFamily_chart (W : X.Opens × X.Opens) (hW : W.1 ≤ m ⁻¹ᵁ W.2)
    (hW₀ : IsAffineOpen (φ ⁻¹ᵁ W.1)) (P : AffinePair m W) (ht : IsAffineOpen (φ ⁻¹ᵁ P.target))
    (h₀ : φ ⁻¹ᵁ P.source ≤ m₀.left ⁻¹ᵁ (φ ⁻¹ᵁ P.target)) :
    letI := sectionAlg X₀.X.hom U
    letI := sectionAlg p P.source
    letI := sectionAlg p P.target
    letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ P.source)
    letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ P.target)
    letI : Algebra Γ(X₀.X.left, φ ⁻¹ᵁ P.target) Γ(X₀.X.left, φ ⁻¹ᵁ P.source) :=
      (pullSections m₀.left m₀.w h₀).toRingHom.toAlgebra
    letI : IsScalarTower k Γ(X₀.X.left, φ ⁻¹ᵁ P.target) Γ(X₀.X.left, φ ⁻¹ᵁ P.source) :=
      IsScalarTower.of_algHom (pullSections m₀.left m₀.w h₀)
    ∀ (c : Γ(X, P.source) ⊗[S] I →+ Γ(X₀.X.left, φ ⁻¹ᵁ P.source) ⊗[k] I),
      (∀ a i, c (a ⊗ₜ[S] i) = (φ.appLE P.source (φ ⁻¹ᵁ P.source) le_rfl).hom a ⊗ₜ[k] i) →
      ∀ (D : derivationsAlongOn (p := p) (q := p) m I W)
        (d : Derivation k Γ(X₀.X.left, φ ⁻¹ᵁ P.target) (Γ(X₀.X.left, φ ⁻¹ᵁ P.source) ⊗[k] I)),
        (∀ a, d ((φ.appLE P.target (φ ⁻¹ᵁ P.target) le_rfl).hom a) = c ((D.val P).val a)) →
        coordinates.equiv Γ(X₀.X.left, φ ⁻¹ᵁ P.source)
            (((coefficientFunctor (ρ : S →+* k) coordinates.coefficients).map
              ((structureSections X₀.X).map (homOfLE (φ.preimage_mono P.le_source)).op)).hom
                ((alongTensorFamily ρ I hI X₀ p φ hφ m hm m₀ hm₀ hU ε hunit coordinates W hW
                  hW₀).hom.hom D)) =
          translatedAffineChartCoordinates X₀ (affineOpenOver X₀.X hU) ε
            (hunit Γ(X₀.X.left, φ ⁻¹ᵁ P.source)) (affineOpenOver X₀.X ht) d := by
  letI := sectionAlg X₀.X.hom U
  letI := sectionAlg p P.source
  letI := sectionAlg p P.target
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ P.source)
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ P.target)
  letI : Algebra Γ(X₀.X.left, φ ⁻¹ᵁ P.target) Γ(X₀.X.left, φ ⁻¹ᵁ P.source) :=
    (pullSections m₀.left m₀.w h₀).toRingHom.toAlgebra
  letI : IsScalarTower k Γ(X₀.X.left, φ ⁻¹ᵁ P.target) Γ(X₀.X.left, φ ⁻¹ᵁ P.source) :=
    IsScalarTower.of_algHom (pullSections m₀.left m₀.w h₀)
  intro c hc D d hd
  obtain ⟨t, rfl⟩ := tensorDerivationsAlongOn_surjective ρ I hI X₀ p φ hφ m hm m₀ hm₀ hU ε hunit
    coordinates W hW hW₀ D
  rw [alongTensorFamily_hom_apply]
  have hdP : d = chartDerivation I X₀ hU ε hunit coordinates (affineOpenOver X₀.X ht)
      (restrictIdealCoefficient X₀.X.hom coordinates.coefficients
          (φ.preimage_mono P.le_source) t) := by
    apply descent_unique ρ X₀.X.hom p φ hφ P.affine_target
    intro a
    rw [hd a, coefficient_unique I X₀.X.hom p (φ.appLE P.source (φ ⁻¹ᵁ P.source) le_rfl) c
      (fibreCoefficient ρ I X₀.X.hom p φ hI hφ P.affine_source) hc
      (fibreCoefficient_tmul ρ I X₀.X.hom p φ hI hφ P.affine_source)]
    exact liftAlong_apply ρ I hI X₀ p φ hφ m m₀ hm₀ P.affine_source P.le_preimage h₀
      (chartDerivation I X₀ hU ε hunit coordinates (affineOpenOver X₀.X ht)
        (restrictIdealCoefficient X₀.X.hom coordinates.coefficients
            (φ.preimage_mono P.le_source) t)) a
  rw [hdP, translate_chartDerivation]
  rfl

end DerivationsAlong

#print axioms chartDerivation_restrict
#print axioms liftAlong
#print axioms alongTensorFamily
#print axioms alongTensorFamily_natural
#print axioms alongTensorFamily_chart

end HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformTangentCoordinatesAlongGlue
