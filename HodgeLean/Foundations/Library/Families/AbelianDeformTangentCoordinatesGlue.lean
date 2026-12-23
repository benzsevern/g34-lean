module

public import HodgeLean.Foundations.Library.Families.AbelianDeformTangentCoordinatesDefs
public import HodgeLean.Foundations.Library.Families.AbelianDeformTensorGluing
import all HodgeLean.Foundations.Library.Families.AbelianDeformTensorGluing

/-! # Gluing translated tensor coordinates over affine opens

On one affine open, a closed-fibre derivation lifts through the coefficient
identification, and translated chart coordinates identify closed-fibre
derivations with tensors. These local identifications are compatible with
restriction, so over an open with affine closed-fibre preimage they glue to an
identification of compatible derivations with tensored sections.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformTangentCoordinatesGlue

open AbelianDeformGluing AbelianDeformMorphism AbelianDeformCohomology
open AbelianDeformTangentCoordinates AbelianDeformTensorGluing

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom
local notation "sectionRes" => Scheme.TwoAffineOpenCover.restrictAlgHom

section Fibre

variable {k S : Type u} [Field k] [CommRing S] [Algebra k S]
variable (ρ : S →ₐ[k] k) (I : Ideal S)
variable {Y X : Scheme.{u}} (c₀ : Y ⟶ Spec (CommRingCat.of k))
variable (p : X ⟶ Spec (CommRingCat.of S)) (φ : Y ⟶ X)

/-- Closed-fibre preimages of affine opens are affine. -/
private theorem isAffineOpen_preimage (hφ : IsPullback φ c₀ p (σ[(ρ : S →+* k)])) {V : X.Opens}
    (hV : IsAffineOpen V) : IsAffineOpen (φ ⁻¹ᵁ V) := by
  letI : Algebra S k := ρ.toRingHom.toAlgebra
  exact (AbelianDeformClosedFibreProofs.pullback_affine_sections_equiv p c₀ φ hφ V hV).1

/-- Pulling sections back to the closed fibre sends base scalars through the residue map. -/
private theorem appLE_algebraMap (hφ : IsPullback φ c₀ p (σ[(ρ : S →+* k)])) (V : X.Opens) (s : S) :
    letI := sectionAlg p V
    letI := sectionAlg c₀ (φ ⁻¹ᵁ V)
    (φ.appLE V (φ ⁻¹ᵁ V) le_rfl).hom (algebraMap S Γ(X, V) s) =
      algebraMap k Γ(Y, φ ⁻¹ᵁ V) (ρ s) := by
  letI := sectionAlg p V
  letI := sectionAlg c₀ (φ ⁻¹ᵁ V)
  have htop : (σ[(ρ : S →+* k)]).appTop ≫ c₀.appLE ⊤ (φ ⁻¹ᵁ V) le_top =
      (φ ≫ p).appLE ⊤ (φ ⁻¹ᵁ V) le_top := by
    change (σ[(ρ : S →+* k)]).appTop ≫ (c₀.appTop ≫ Y.presheaf.map (homOfLE le_top).op) =
      (φ ≫ p).appTop ≫ Y.presheaf.map (homOfLE le_top).op
    rw [← Category.assoc, ← Scheme.Hom.comp_appTop, ← hφ.w]
  have happ : p.appLE ⊤ V le_top ≫ φ.appLE V (φ ⁻¹ᵁ V) le_rfl =
      (φ ≫ p).appLE ⊤ (φ ⁻¹ᵁ V) le_top :=
    Scheme.Hom.appLE_comp_appLE φ p ⊤ V (φ ⁻¹ᵁ V) le_top le_rfl
  have hscalar : CommRingCat.ofHom (ρ : S →+* k) ≫
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ c₀.appLE ⊤ (φ ⁻¹ᵁ V) le_top) =
      ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ p.appLE ⊤ V le_top) ≫
        φ.appLE V (φ ⁻¹ᵁ V) le_rfl := by
    rw [Scheme.ΓSpecIso_inv_naturality_assoc, Category.assoc, htop, happ]
  exact (congrArg (fun f => f.hom s) hscalar).symm

-- choice-def: characterised by `fibreCoefficient_tmul` and `fibreCoefficient_descends` below.
/-- The coefficient identification on an affine open, normalized on elementary tensors. -/
private noncomputable def fibreCoefficient (hI : I * RingHom.ker ρ.toRingHom = ⊥)
    (hφ : IsPullback φ c₀ p (σ[(ρ : S →+* k)])) {V : X.Opens} (hV : IsAffineOpen V) :
    letI := sectionAlg p V
    letI := sectionAlg c₀ (φ ⁻¹ᵁ V)
    (Γ(X, V) ⊗[S] I) ≃+ (Γ(Y, φ ⁻¹ᵁ V) ⊗[k] I) :=
  Classical.choose
    (AbelianDeformClosedFibreProofs.exists_closedFibre_derivation_on_sections p c₀ φ hV ρ I hI hφ)

private theorem fibreCoefficient_tmul (hI : I * RingHom.ker ρ.toRingHom = ⊥)
    (hφ : IsPullback φ c₀ p (σ[(ρ : S →+* k)])) {V : X.Opens} (hV : IsAffineOpen V) :
    letI := sectionAlg p V
    letI := sectionAlg c₀ (φ ⁻¹ᵁ V)
    ∀ a i, fibreCoefficient ρ I c₀ p φ hI hφ hV (a ⊗ₜ[S] i) =
      (φ.appLE V (φ ⁻¹ᵁ V) le_rfl).hom a ⊗ₜ[k] i :=
  (Classical.choose_spec
    (AbelianDeformClosedFibreProofs.exists_closedFibre_derivation_on_sections p c₀ φ hV ρ I hI
      hφ)).1

/-- Every derivation on an affine open descends through the coefficient identification. -/
private theorem fibreCoefficient_descends (hI : I * RingHom.ker ρ.toRingHom = ⊥)
    (hφ : IsPullback φ c₀ p (σ[(ρ : S →+* k)])) {V : X.Opens} (hV : IsAffineOpen V) :
    letI := sectionAlg p V
    letI := sectionAlg c₀ (φ ⁻¹ᵁ V)
    ∀ D : derivationsAt p I V,
      ∃ d : Derivation k Γ(Y, φ ⁻¹ᵁ V) (Γ(Y, φ ⁻¹ᵁ V) ⊗[k] I),
        ∀ a, d ((φ.appLE V (φ ⁻¹ᵁ V) le_rfl).hom a) = fibreCoefficient ρ I c₀ p φ hI hφ hV (D a) :=
  (Classical.choose_spec
    (AbelianDeformClosedFibreProofs.exists_closedFibre_derivation_on_sections p c₀ φ hV ρ I hI
      hφ)).2

/-- An additive map normalized on elementary tensors is determined by that normalization.
Source: Mathlib v4.36.0, `TensorProduct.induction_on`. -/
private theorem coefficient_unique {V : X.Opens} {V₀ : Y.Opens} (f : Γ(X, V) ⟶ Γ(Y, V₀))
    (c : letI := sectionAlg p V; letI := sectionAlg c₀ V₀
      Γ(X, V) ⊗[S] I →+ Γ(Y, V₀) ⊗[k] I)
    (c' : letI := sectionAlg p V; letI := sectionAlg c₀ V₀
      Γ(X, V) ⊗[S] I ≃+ Γ(Y, V₀) ⊗[k] I)
    (hc : letI := sectionAlg p V; letI := sectionAlg c₀ V₀
      ∀ a i, c (a ⊗ₜ[S] i) = f.hom a ⊗ₜ[k] i)
    (hc' : letI := sectionAlg p V; letI := sectionAlg c₀ V₀
      ∀ a i, c' (a ⊗ₜ[S] i) = f.hom a ⊗ₜ[k] i)
    (y : letI := sectionAlg p V; Γ(X, V) ⊗[S] I) : c y = c' y := by
  letI := sectionAlg p V
  letI := sectionAlg c₀ V₀
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a i => rw [hc, hc']

/-- The ideal is a module over the residue field: base scalars act through it. -/
private theorem ideal_smul_residue (hI : I * RingHom.ker ρ.toRingHom = ⊥) (s : S) (i : I) :
    s • i = ρ s • i := by
  apply Subtype.ext
  have hker : s - algebraMap k S (ρ s) ∈ RingHom.ker ρ.toRingHom := by
    rw [RingHom.mem_ker, map_sub]
    change ρ s - ρ (algebraMap k S (ρ s)) = 0
    rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  have hzero : (i : S) * (s - algebraMap k S (ρ s)) = 0 := by
    have hmem := Ideal.mul_mem_mul i.2 hker
    rw [hI] at hmem
    exact (Submodule.mem_bot S).1 hmem
  change s * (i : S) = ρ s • (i : S)
  rw [Algebra.smul_def, mul_comm s, mul_comm (algebraMap k S (ρ s))]
  exact sub_eq_zero.1 (by rw [← mul_sub]; exact hzero)

/-- The coefficient identification intertwines the actions of sections.
Source: Mathlib v4.36.0, `TensorProduct.induction_on`. -/
private theorem coefficient_smul {V : X.Opens}
    (c : letI := sectionAlg p V; letI := sectionAlg c₀ (φ ⁻¹ᵁ V)
      Γ(X, V) ⊗[S] I ≃+ Γ(Y, φ ⁻¹ᵁ V) ⊗[k] I)
    (hc : letI := sectionAlg p V; letI := sectionAlg c₀ (φ ⁻¹ᵁ V)
      ∀ a i, c (a ⊗ₜ[S] i) = (φ.appLE V (φ ⁻¹ᵁ V) le_rfl).hom a ⊗ₜ[k] i)
    (a : Γ(X, V)) (y : letI := sectionAlg p V; Γ(X, V) ⊗[S] I) :
    letI := sectionAlg p V
    letI := sectionAlg c₀ (φ ⁻¹ᵁ V)
    c (a • y) = (φ.appLE V (φ ⁻¹ᵁ V) le_rfl).hom a • c y := by
  letI := sectionAlg p V
  letI := sectionAlg c₀ (φ ⁻¹ᵁ V)
  induction y using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | tmul b i =>
    rw [TensorProduct.smul_tmul', hc, hc, TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
      map_mul]

/-- The coefficient identification sends base scalars through the residue map. -/
private theorem coefficient_base_smul (hI : I * RingHom.ker ρ.toRingHom = ⊥) {V : X.Opens}
    (c : letI := sectionAlg p V; letI := sectionAlg c₀ (φ ⁻¹ᵁ V)
      Γ(X, V) ⊗[S] I ≃+ Γ(Y, φ ⁻¹ᵁ V) ⊗[k] I)
    (hc : letI := sectionAlg p V; letI := sectionAlg c₀ (φ ⁻¹ᵁ V)
      ∀ a i, c (a ⊗ₜ[S] i) = (φ.appLE V (φ ⁻¹ᵁ V) le_rfl).hom a ⊗ₜ[k] i)
    (s : S) (y : letI := sectionAlg p V; Γ(X, V) ⊗[S] I) :
    letI := sectionAlg p V
    letI := sectionAlg c₀ (φ ⁻¹ᵁ V)
    c (s • y) = ρ s • c y := by
  letI := sectionAlg p V
  letI := sectionAlg c₀ (φ ⁻¹ᵁ V)
  induction y using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | tmul b i =>
    rw [← TensorProduct.tmul_smul, hc, hc, ideal_smul_residue ρ I hI s i, TensorProduct.tmul_smul]

/-- The coefficient identification commutes with restriction to a smaller open. -/
private theorem coefficient_restrict {V V' : X.Opens} (h : V' ≤ V)
    (c : letI := sectionAlg p V; letI := sectionAlg c₀ (φ ⁻¹ᵁ V)
      Γ(X, V) ⊗[S] I ≃+ Γ(Y, φ ⁻¹ᵁ V) ⊗[k] I)
    (hc : letI := sectionAlg p V; letI := sectionAlg c₀ (φ ⁻¹ᵁ V)
      ∀ a i, c (a ⊗ₜ[S] i) = (φ.appLE V (φ ⁻¹ᵁ V) le_rfl).hom a ⊗ₜ[k] i)
    (c' : letI := sectionAlg p V'; letI := sectionAlg c₀ (φ ⁻¹ᵁ V')
      Γ(X, V') ⊗[S] I ≃+ Γ(Y, φ ⁻¹ᵁ V') ⊗[k] I)
    (hc' : letI := sectionAlg p V'; letI := sectionAlg c₀ (φ ⁻¹ᵁ V')
      ∀ a i, c' (a ⊗ₜ[S] i) = (φ.appLE V' (φ ⁻¹ᵁ V') le_rfl).hom a ⊗ₜ[k] i)
    (y : letI := sectionAlg p V; Γ(X, V) ⊗[S] I) :
    c' (restrictIdealCoefficient p I h y) =
      restrictIdealCoefficient c₀ I (φ.preimage_mono h) (c y) := by
  letI := sectionAlg p V
  letI := sectionAlg c₀ (φ ⁻¹ᵁ V)
  letI := sectionAlg p V'
  letI := sectionAlg c₀ (φ ⁻¹ᵁ V')
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul a i =>
    have hnat := congrArg (fun f => f.hom a)
      (AbelianDeformClosedFibreProofs.appLE_restrict φ (φ.preimage_mono h) h le_rfl le_rfl)
    rw [hc]
    change c' (TensorProduct.map (sectionRes p h).toLinearMap LinearMap.id (a ⊗ₜ[S] i)) =
      TensorProduct.map (sectionRes c₀ (φ.preimage_mono h)).toLinearMap LinearMap.id
        ((φ.appLE V (φ ⁻¹ᵁ V) le_rfl).hom a ⊗ₜ[k] i)
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul, hc', AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, LinearMap.id_apply, LinearMap.id_apply]
    exact congrArg (· ⊗ₜ[k] i) hnat.symm

/-- Lift a closed-fibre derivation on an affine open through the coefficient identification. -/
private noncomputable def liftDerivation (hI : I * RingHom.ker ρ.toRingHom = ⊥)
    (hφ : IsPullback φ c₀ p (σ[(ρ : S →+* k)])) {V : X.Opens} (hV : IsAffineOpen V)
    (d : letI := sectionAlg c₀ (φ ⁻¹ᵁ V)
      Derivation k Γ(Y, φ ⁻¹ᵁ V) (Γ(Y, φ ⁻¹ᵁ V) ⊗[k] I)) :
    derivationsAt p I V := by
  letI := sectionAlg p V
  letI := sectionAlg c₀ (φ ⁻¹ᵁ V)
  let c := fibreCoefficient ρ I c₀ p φ hI hφ hV
  have hc := fibreCoefficient_tmul ρ I c₀ p φ hI hφ hV
  refine Derivation.mk'
    { toFun := fun a => c.symm (d ((φ.appLE V (φ ⁻¹ᵁ V) le_rfl).hom a))
      map_add' := fun a b => by rw [map_add, map_add, map_add]
      map_smul' := fun s a => ?_ } fun a b => ?_
  · apply c.injective
    rw [RingHom.id_apply, AddEquiv.apply_symm_apply, coefficient_base_smul ρ I c₀ p φ hI c hc,
      AddEquiv.apply_symm_apply, Algebra.smul_def, map_mul, appLE_algebraMap ρ c₀ p φ hφ,
      ← Algebra.smul_def, Derivation.map_smul]
  · change c.symm (d ((φ.appLE V (φ ⁻¹ᵁ V) le_rfl).hom (a * b))) =
      a • c.symm (d ((φ.appLE V (φ ⁻¹ᵁ V) le_rfl).hom b)) +
        b • c.symm (d ((φ.appLE V (φ ⁻¹ᵁ V) le_rfl).hom a))
    apply c.injective
    rw [map_add, coefficient_smul I c₀ p φ c hc, coefficient_smul I c₀ p φ c hc,
      AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, map_mul,
      Derivation.leibniz]

private theorem liftDerivation_apply (hI : I * RingHom.ker ρ.toRingHom = ⊥)
    (hφ : IsPullback φ c₀ p (σ[(ρ : S →+* k)])) {V : X.Opens} (hV : IsAffineOpen V)
    (d : letI := sectionAlg c₀ (φ ⁻¹ᵁ V)
      Derivation k Γ(Y, φ ⁻¹ᵁ V) (Γ(Y, φ ⁻¹ᵁ V) ⊗[k] I)) (a : Γ(X, V)) :
    fibreCoefficient ρ I c₀ p φ hI hφ hV (liftDerivation ρ I c₀ p φ hI hφ hV d a) =
      d ((φ.appLE V (φ ⁻¹ᵁ V) le_rfl).hom a) :=
  AddEquiv.apply_symm_apply _ _

/-- A closed-fibre derivation on an affine open is determined by its values on pulled-back sections.
-/
private theorem descent_unique (hφ : IsPullback φ c₀ p (σ[(ρ : S →+* k)])) {V : X.Opens}
    (hV : IsAffineOpen V) {M : Type u} [AddCommGroup M] [Module k M]
    [Module Γ(Y, φ ⁻¹ᵁ V) M]
    (d d' : letI := sectionAlg c₀ (φ ⁻¹ᵁ V); Derivation k Γ(Y, φ ⁻¹ᵁ V) M)
    (h : ∀ a, d ((φ.appLE V (φ ⁻¹ᵁ V) le_rfl).hom a) = d' ((φ.appLE V (φ ⁻¹ᵁ V) le_rfl).hom a)) :
    d = d' := by
  letI := sectionAlg c₀ (φ ⁻¹ᵁ V)
  ext x
  obtain ⟨a, rfl⟩ :=
    AbelianDeformClosedFibreProofs.closedFibre_appLE_surjective p c₀ φ ρ hφ V hV x
  exact h a

/-- A lifted derivation is the derivation it descends from. -/
private theorem liftDerivation_eq (hI : I * RingHom.ker ρ.toRingHom = ⊥)
    (hφ : IsPullback φ c₀ p (σ[(ρ : S →+* k)])) {V : X.Opens} (hV : IsAffineOpen V)
    (D : derivationsAt p I V)
    (d : letI := sectionAlg c₀ (φ ⁻¹ᵁ V)
      Derivation k Γ(Y, φ ⁻¹ᵁ V) (Γ(Y, φ ⁻¹ᵁ V) ⊗[k] I))
    (hd : ∀ a, d ((φ.appLE V (φ ⁻¹ᵁ V) le_rfl).hom a) =
      fibreCoefficient ρ I c₀ p φ hI hφ hV (D a)) :
    liftDerivation ρ I c₀ p φ hI hφ hV d = D := by
  letI := sectionAlg p V
  ext a
  apply (fibreCoefficient ρ I c₀ p φ hI hφ hV).injective
  rw [liftDerivation_apply, hd]

private theorem liftDerivation_add (hI : I * RingHom.ker ρ.toRingHom = ⊥)
    (hφ : IsPullback φ c₀ p (σ[(ρ : S →+* k)])) {V : X.Opens} (hV : IsAffineOpen V)
    (d d' : letI := sectionAlg c₀ (φ ⁻¹ᵁ V)
      Derivation k Γ(Y, φ ⁻¹ᵁ V) (Γ(Y, φ ⁻¹ᵁ V) ⊗[k] I)) :
    letI := sectionAlg p V
    letI := sectionAlg c₀ (φ ⁻¹ᵁ V)
    liftDerivation ρ I c₀ p φ hI hφ hV (d + d') =
      liftDerivation ρ I c₀ p φ hI hφ hV d + liftDerivation ρ I c₀ p φ hI hφ hV d' := by
  letI := sectionAlg p V
  letI := sectionAlg c₀ (φ ⁻¹ᵁ V)
  refine liftDerivation_eq ρ I c₀ p φ hI hφ hV _ _ fun a => ?_
  rw [Derivation.add_apply, Derivation.add_apply, map_add, liftDerivation_apply,
    liftDerivation_apply]

private theorem liftDerivation_smul (hI : I * RingHom.ker ρ.toRingHom = ⊥)
    (hφ : IsPullback φ c₀ p (σ[(ρ : S →+* k)])) {V : X.Opens} (hV : IsAffineOpen V) (s : S)
    (d : letI := sectionAlg c₀ (φ ⁻¹ᵁ V)
      Derivation k Γ(Y, φ ⁻¹ᵁ V) (Γ(Y, φ ⁻¹ᵁ V) ⊗[k] I)) :
    letI := sectionAlg p V
    letI := sectionAlg c₀ (φ ⁻¹ᵁ V)
    liftDerivation ρ I c₀ p φ hI hφ hV (ρ s • d) = s • liftDerivation ρ I c₀ p φ hI hφ hV d := by
  letI := sectionAlg p V
  letI := sectionAlg c₀ (φ ⁻¹ᵁ V)
  refine liftDerivation_eq ρ I c₀ p φ hI hφ hV _ _ fun a => ?_
  rw [Derivation.smul_apply, Derivation.smul_apply,
    coefficient_base_smul ρ I c₀ p φ hI _ (fibreCoefficient_tmul ρ I c₀ p φ hI hφ hV),
    liftDerivation_apply]

private theorem liftDerivation_injective (hI : I * RingHom.ker ρ.toRingHom = ⊥)
    (hφ : IsPullback φ c₀ p (σ[(ρ : S →+* k)])) {V : X.Opens} (hV : IsAffineOpen V)
    {d d' : letI := sectionAlg c₀ (φ ⁻¹ᵁ V)
      Derivation k Γ(Y, φ ⁻¹ᵁ V) (Γ(Y, φ ⁻¹ᵁ V) ⊗[k] I)}
    (h : liftDerivation ρ I c₀ p φ hI hφ hV d = liftDerivation ρ I c₀ p φ hI hφ hV d') :
    d = d' := by
  letI := sectionAlg c₀ (φ ⁻¹ᵁ V)
  refine descent_unique ρ c₀ p φ hφ hV d d' fun a => ?_
  rw [← liftDerivation_apply ρ I c₀ p φ hI hφ hV d a,
    ← liftDerivation_apply ρ I c₀ p φ hI hφ hV d' a, h]

/-- Every point of the closed-fibre preimage of an open lies over an affine open inside it.
Source: Mathlib v4.36.0, `AlgebraicGeometry.Scheme.isBasis_affineOpens`. -/
private theorem exists_affine_nbhd {W : X.Opens} {x : Y} (hx : x ∈ φ ⁻¹ᵁ W) :
    ∃ V : X.Opens, V ≤ W ∧ IsAffineOpen V ∧ x ∈ φ ⁻¹ᵁ V := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW : V ≤ W⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (hx : φ x ∈ W) W.2
  exact ⟨V, hVW, hV, hxV⟩

end Fibre

section Chart

open AbelianDeformAffineCoordinatesProofs (translatedAffineChartCoordinates
  translatedAffineChartCoordinates_bijective translatedAffineChartCoordinates_natural
  translatedAffineChartCoordinates_restrict translatedAffineChartCoordinates_add affineOpenOver
  affineOpenOver_restrict affineOver affineOverMap commGroupOfPoints tensorMap_smul_base)

variable {k S : Type u} [Field k] [CommRing S] [Algebra k S] (I : Ideal S)
variable (X₀ : CommGrp (Over (Spec (CommRingCat.of k)))) {U : X₀.X.left.Opens}
variable (hU : IsAffineOpen U) (ε : letI := sectionAlg X₀.X.hom U; Γ(X₀.X.left, U) →ₐ[k] k)
variable (hunit : letI := sectionAlg X₀.X.hom U
  ∀ (A : Type u) [CommRing A] [Algebra k A],
    letI := commGroupOfPoints (affineOver k A) X₀
    affineOverMap ((Algebra.ofId k A).comp ε) ≫ affineOpenOver X₀.X hU = 1)
variable (coordinates : letI := sectionAlg X₀.X.hom U
  AugmentationDerivationCoordinates (I := I) ε)

/-- Tensor coordinates commute with maps of coefficient algebras.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
private theorem coordinates_map {A A' : Type u} [CommRing A] [CommRing A'] [Algebra k A]
    [Algebra k A']
    (f : A →ₐ[k] A') (y : letI := sectionAlg X₀.X.hom U; A ⊗[k] coordinates.coefficients) (x : Γ(X₀.X.left, U)) :
    letI := sectionAlg X₀.X.hom U
    TensorProduct.map f.toLinearMap LinearMap.id (coordinates.equiv A y x) =
      coordinates.equiv A' (TensorProduct.map f.toLinearMap LinearMap.id y) x := by
  letI := sectionAlg X₀.X.hom U
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero, Derivation.zero_apply]
  | add y z hy hz => simp only [map_add, Derivation.add_apply, hy, hz]
  | tmul a v =>
    simp only [coordinates.equiv_tmul, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
      LinearMap.id_apply]

/-- Tensor coordinates are linear over the base field.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
private theorem coordinates_smul {A : Type u} [CommRing A] [Algebra k A] (r : k)
    (y : letI := sectionAlg X₀.X.hom U; A ⊗[k] coordinates.coefficients) (x : Γ(X₀.X.left, U)) :
    letI := sectionAlg X₀.X.hom U
    coordinates.equiv A (r • y) x = r • coordinates.equiv A y x := by
  letI := sectionAlg X₀.X.hom U
  induction y using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero, Derivation.zero_apply]
  | add y z hy hz => simp only [smul_add, map_add, Derivation.add_apply, hy, hz]
  | tmul a v => simp only [TensorProduct.smul_tmul', coordinates.equiv_tmul]

/-- Translated chart coordinates are linear over the base field. -/
private theorem translated_smul {A C : Type u} [CommRing A] [CommRing C] [Algebra k A] [Algebra k C]
    [Algebra C A] [IsScalarTower k C A] (src : affineOver k C ⟶ X₀.X) (r : k)
    (d : Derivation k C (A ⊗[k] I)) (x : Γ(X₀.X.left, U)) :
    letI := sectionAlg X₀.X.hom U
    translatedAffineChartCoordinates X₀ (affineOpenOver X₀.X hU) ε (hunit A) src (r • d) x =
      r • translatedAffineChartCoordinates X₀ (affineOpenOver X₀.X hU) ε (hunit A) src d x := by
  letI := sectionAlg X₀.X.hom U
  exact (translatedAffineChartCoordinates_natural (A := A) (A' := A) X₀ (affineOpenOver X₀.X hU) ε
    (hunit A) (hunit A) src d (r • d) (AlgHom.id k A) (r • LinearMap.id)
    (fun a m => by
      change r • (a • m) = a • (r • m)
      exact smul_comm r a m)
    (fun _ => rfl) (fun _ => rfl) x).symm

/-- The closed-fibre derivation on an affine chart with given translated tensor coordinates. -/
private noncomputable def fibreChartDerivation {V₀ : X₀.X.left.Opens} (hV₀ : IsAffineOpen V₀)
    (y : letI := sectionAlg X₀.X.hom U; letI := sectionAlg X₀.X.hom V₀
      Γ(X₀.X.left, V₀) ⊗[k] coordinates.coefficients) :
    letI := sectionAlg X₀.X.hom V₀
    Derivation k Γ(X₀.X.left, V₀) (Γ(X₀.X.left, V₀) ⊗[k] I) :=
  letI := sectionAlg X₀.X.hom U
  letI := sectionAlg X₀.X.hom V₀
  Function.surjInv (translatedAffineChartCoordinates_bijective (M := Γ(X₀.X.left, V₀) ⊗[k] I) X₀
    (affineOpenOver X₀.X hU) ε (hunit Γ(X₀.X.left, V₀)) (affineOpenOver X₀.X hV₀)).2
    (coordinates.equiv Γ(X₀.X.left, V₀) y)

private theorem translate_fibreChartDerivation {V₀ : X₀.X.left.Opens} (hV₀ : IsAffineOpen V₀)
    (y : letI := sectionAlg X₀.X.hom U; letI := sectionAlg X₀.X.hom V₀
      Γ(X₀.X.left, V₀) ⊗[k] coordinates.coefficients) :
    letI := sectionAlg X₀.X.hom U
    letI := sectionAlg X₀.X.hom V₀
    translatedAffineChartCoordinates X₀ (affineOpenOver X₀.X hU) ε (hunit Γ(X₀.X.left, V₀))
        (affineOpenOver X₀.X hV₀) (fibreChartDerivation I X₀ hU ε hunit coordinates hV₀ y) =
      coordinates.equiv Γ(X₀.X.left, V₀) y :=
  letI := sectionAlg X₀.X.hom U
  letI := sectionAlg X₀.X.hom V₀
  Function.surjInv_eq _ _

/-- A closed-fibre derivation with the given translated coordinates is the chart derivation. -/
private theorem fibreChartDerivation_eq {V₀ : X₀.X.left.Opens} (hV₀ : IsAffineOpen V₀)
    (y : letI := sectionAlg X₀.X.hom U; letI := sectionAlg X₀.X.hom V₀
      Γ(X₀.X.left, V₀) ⊗[k] coordinates.coefficients)
    (d : letI := sectionAlg X₀.X.hom V₀
      Derivation k Γ(X₀.X.left, V₀) (Γ(X₀.X.left, V₀) ⊗[k] I))
    (hd : letI := sectionAlg X₀.X.hom U
      letI := sectionAlg X₀.X.hom V₀
      ∀ x, translatedAffineChartCoordinates X₀ (affineOpenOver X₀.X hU) ε
        (hunit Γ(X₀.X.left, V₀)) (affineOpenOver X₀.X hV₀) d x =
          coordinates.equiv Γ(X₀.X.left, V₀) y x) :
    fibreChartDerivation I X₀ hU ε hunit coordinates hV₀ y = d := by
  letI := sectionAlg X₀.X.hom U
  letI := sectionAlg X₀.X.hom V₀
  apply (translatedAffineChartCoordinates_bijective (M := Γ(X₀.X.left, V₀) ⊗[k] I) X₀
    (affineOpenOver X₀.X hU) ε (hunit Γ(X₀.X.left, V₀)) (affineOpenOver X₀.X hV₀)).1
  rw [translate_fibreChartDerivation]
  letI : Module Γ(X₀.X.left, U) (Γ(X₀.X.left, V₀) ⊗[k] I) :=
    Module.compHom _ ((Algebra.ofId k Γ(X₀.X.left, V₀)).comp ε).toRingHom
  exact Derivation.ext fun x => (hd x).symm

private theorem fibreChartDerivation_injective {V₀ : X₀.X.left.Opens} (hV₀ : IsAffineOpen V₀) :
    Function.Injective (fibreChartDerivation I X₀ hU ε hunit coordinates hV₀) := by
  letI := sectionAlg X₀.X.hom U
  letI := sectionAlg X₀.X.hom V₀
  intro y y' h
  apply (coordinates.equiv Γ(X₀.X.left, V₀)).injective
  rw [← translate_fibreChartDerivation I X₀ hU ε hunit coordinates hV₀ y,
    ← translate_fibreChartDerivation I X₀ hU ε hunit coordinates hV₀ y', h]

private theorem fibreChartDerivation_add {V₀ : X₀.X.left.Opens} (hV₀ : IsAffineOpen V₀)
    (y y' : letI := sectionAlg X₀.X.hom U; letI := sectionAlg X₀.X.hom V₀
      Γ(X₀.X.left, V₀) ⊗[k] coordinates.coefficients) :
    letI := sectionAlg X₀.X.hom U
    letI := sectionAlg X₀.X.hom V₀
    fibreChartDerivation I X₀ hU ε hunit coordinates hV₀ (y + y') =
      fibreChartDerivation I X₀ hU ε hunit coordinates hV₀ y +
        fibreChartDerivation I X₀ hU ε hunit coordinates hV₀ y' := by
  letI := sectionAlg X₀.X.hom U
  letI := sectionAlg X₀.X.hom V₀
  refine fibreChartDerivation_eq I X₀ hU ε hunit coordinates hV₀ _ _ fun x => ?_
  rw [translatedAffineChartCoordinates_add, translate_fibreChartDerivation,
    translate_fibreChartDerivation, map_add]
  rfl

private theorem fibreChartDerivation_smul {V₀ : X₀.X.left.Opens} (hV₀ : IsAffineOpen V₀) (r : k)
    (y : letI := sectionAlg X₀.X.hom U; letI := sectionAlg X₀.X.hom V₀
      Γ(X₀.X.left, V₀) ⊗[k] coordinates.coefficients) :
    letI := sectionAlg X₀.X.hom U
    letI := sectionAlg X₀.X.hom V₀
    fibreChartDerivation I X₀ hU ε hunit coordinates hV₀ (r • y) =
      r • fibreChartDerivation I X₀ hU ε hunit coordinates hV₀ y := by
  letI := sectionAlg X₀.X.hom U
  letI := sectionAlg X₀.X.hom V₀
  refine fibreChartDerivation_eq I X₀ hU ε hunit coordinates hV₀ _ _ fun x => ?_
  rw [translated_smul I X₀ hU ε hunit, translate_fibreChartDerivation, coordinates_smul]

/-- Chart derivations of restricted coordinates are restrictions of chart derivations. -/
private theorem fibreChartDerivation_restrict {V₀ V₀' : X₀.X.left.Opens} (hV₀ : IsAffineOpen V₀)
    (hV₀' : IsAffineOpen V₀') (h : V₀' ≤ V₀)
    (y : letI := sectionAlg X₀.X.hom U; letI := sectionAlg X₀.X.hom V₀
      Γ(X₀.X.left, V₀) ⊗[k] coordinates.coefficients)
    (a : Γ(X₀.X.left, V₀)) :
    letI := sectionAlg X₀.X.hom U
    restrictIdealCoefficient X₀.X.hom I h
        (fibreChartDerivation I X₀ hU ε hunit coordinates hV₀ y a) =
      fibreChartDerivation I X₀ hU ε hunit coordinates hV₀'
        (restrictIdealCoefficient X₀.X.hom coordinates.coefficients h y)
        (sectionRes X₀.X.hom h a) := by
  letI := sectionAlg X₀.X.hom U
  letI := sectionAlg X₀.X.hom V₀
  letI := sectionAlg X₀.X.hom V₀'
  let g := sectionRes X₀.X.hom h
  letI : Algebra Γ(X₀.X.left, V₀) Γ(X₀.X.left, V₀') := g.toRingHom.toAlgebra
  letI : IsScalarTower k Γ(X₀.X.left, V₀) Γ(X₀.X.left, V₀') := IsScalarTower.of_algHom g
  let l := TensorProduct.map g.toLinearMap (LinearMap.id : I →ₗ[k] I)
  let d := fibreChartDerivation I X₀ hU ε hunit coordinates hV₀ y
  let d' := fibreChartDerivation I X₀ hU ε hunit coordinates hV₀'
    (restrictIdealCoefficient X₀.X.hom coordinates.coefficients h y)
  let e₁ : Derivation k Γ(X₀.X.left, V₀) (Γ(X₀.X.left, V₀') ⊗[k] I) :=
    Derivation.mk' (l.comp d.toLinearMap) fun a b => by
      change l (d (a * b)) = a • l (d b) + b • l (d a)
      rw [Derivation.leibniz, map_add, tensorMap_smul_base g, tensorMap_smul_base g]
      exact congrArg₂ (· + ·) (algebraMap_smul Γ(X₀.X.left, V₀') a _)
        (algebraMap_smul Γ(X₀.X.left, V₀') b _)
  let e₂ : Derivation k Γ(X₀.X.left, V₀) (Γ(X₀.X.left, V₀') ⊗[k] I) :=
    d'.compAlgebraMap (A := Γ(X₀.X.left, V₀))
  have h₁ (x : Γ(X₀.X.left, U)) :
      translatedAffineChartCoordinates X₀ (affineOpenOver X₀.X hU) ε (hunit Γ(X₀.X.left, V₀'))
        (affineOpenOver X₀.X hV₀) e₁ x =
      l (translatedAffineChartCoordinates X₀ (affineOpenOver X₀.X hU) ε (hunit Γ(X₀.X.left, V₀))
        (affineOpenOver X₀.X hV₀) d x) :=
    (translatedAffineChartCoordinates_natural (A := Γ(X₀.X.left, V₀))
      (A' := Γ(X₀.X.left, V₀')) X₀ (affineOpenOver X₀.X hU) ε (hunit _) (hunit _)
      (affineOpenOver X₀.X hV₀) d e₁ g l (tensorMap_smul_base g) (fun _ => rfl) (fun _ => rfl)
      x).symm
  have hid (z : Γ(X₀.X.left, V₀') ⊗[k] I) :
      TensorProduct.map (AlgHom.id k Γ(X₀.X.left, V₀')).toLinearMap (LinearMap.id : I →ₗ[k] I) z =
        z := by
    rw [AlgHom.toLinearMap_id, TensorProduct.map_id, LinearMap.id_apply]
  have h₂ (x : Γ(X₀.X.left, U)) :
      translatedAffineChartCoordinates X₀ (affineOpenOver X₀.X hU) ε (hunit Γ(X₀.X.left, V₀'))
        (affineOpenOver X₀.X hV₀) e₂ x =
      translatedAffineChartCoordinates X₀ (affineOpenOver X₀.X hU) ε (hunit Γ(X₀.X.left, V₀'))
        (affineOpenOver X₀.X hV₀') d' x := by
    rw [← hid (translatedAffineChartCoordinates X₀ _ ε _ (affineOpenOver X₀.X hV₀) e₂ x)]
    exact translatedAffineChartCoordinates_restrict (A := Γ(X₀.X.left, V₀'))
      (A' := Γ(X₀.X.left, V₀')) X₀ (affineOpenOver X₀.X hU) ε (hunit _) (hunit _)
      (affineOpenOver X₀.X hV₀) (affineOpenOver X₀.X hV₀') e₂ d' (AlgHom.id k _) g
      (affineOpenOver_restrict X₀.X hV₀ hV₀' h) (fun _ => rfl) (fun z => hid _) x
  have hcoord (x : Γ(X₀.X.left, U)) :
      l (translatedAffineChartCoordinates X₀ (affineOpenOver X₀.X hU) ε (hunit Γ(X₀.X.left, V₀))
        (affineOpenOver X₀.X hV₀) d x) =
      translatedAffineChartCoordinates X₀ (affineOpenOver X₀.X hU) ε (hunit Γ(X₀.X.left, V₀'))
        (affineOpenOver X₀.X hV₀') d' x := by
    rw [translate_fibreChartDerivation, translate_fibreChartDerivation]
    exact coordinates_map I X₀ ε coordinates g y x
  have he : e₁ = e₂ := by
    apply (translatedAffineChartCoordinates_bijective (A := Γ(X₀.X.left, V₀'))
      (C := Γ(X₀.X.left, V₀)) (M := Γ(X₀.X.left, V₀') ⊗[k] I) X₀ (affineOpenOver X₀.X hU) ε
      (hunit _) (affineOpenOver X₀.X hV₀)).1
    letI : Module Γ(X₀.X.left, U) (Γ(X₀.X.left, V₀') ⊗[k] I) :=
      Module.compHom _ ((Algebra.ofId k Γ(X₀.X.left, V₀')).comp ε).toRingHom
    exact Derivation.ext fun x => by rw [h₁, h₂, hcoord]
  exact congrArg (fun e => e a) he

end Chart

section DerivationsOn

open AbelianDeformAffineCoordinatesProofs (translatedAffineChartCoordinates
  translatedAffineChartCoordinates_restrict affineOpenOver affineOpenOver_restrict affineOver
  affineOverMap commGroupOfPoints)

variable {k S : Type u} [Field k] [CommRing S] [Algebra k S]
variable (ρ : S →ₐ[k] k) (I : Ideal S) (hI : I * RingHom.ker ρ.toRingHom = ⊥)
variable (X₀ : CommGrp (Over (Spec (CommRingCat.of k)))) {X : Scheme.{u}}
variable (p : X ⟶ Spec (CommRingCat.of S)) (φ : X₀.X.left ⟶ X)
variable (hφ : IsPullback φ X₀.X.hom p (σ[(ρ : S →+* k)]))
variable {U : X₀.X.left.Opens}
variable (hU : IsAffineOpen U) (ε : letI := sectionAlg X₀.X.hom U; Γ(X₀.X.left, U) →ₐ[k] k)
variable (hunit : letI := sectionAlg X₀.X.hom U
  ∀ (A : Type u) [CommRing A] [Algebra k A],
    letI := commGroupOfPoints (affineOver k A) X₀
    affineOverMap ((Algebra.ofId k A).comp ε) ≫ affineOpenOver X₀.X hU = 1)
variable (coordinates : letI := sectionAlg X₀.X.hom U
  AugmentationDerivationCoordinates (I := I) ε)

/-- The derivation on an affine open whose descent has the given translated tensor coordinates. -/
private noncomputable def tensorDerivationAt {V : X.Opens} (hV : IsAffineOpen V)
    (y : letI := sectionAlg X₀.X.hom U; letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ V)
      Γ(X₀.X.left, φ ⁻¹ᵁ V) ⊗[k] coordinates.coefficients) : derivationsAt p I V :=
  liftDerivation ρ I X₀.X.hom p φ hI hφ hV
    (fibreChartDerivation I X₀ hU ε hunit coordinates
      (isAffineOpen_preimage ρ X₀.X.hom p φ hφ hV) y)

private theorem tensorDerivationAt_restrict {Va Vb : X.Opens} (hVa : IsAffineOpen Va)
    (hVb : IsAffineOpen Vb) (e : Va ≤ Vb)
    (y : letI := sectionAlg X₀.X.hom U; letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ Vb)
      Γ(X₀.X.left, φ ⁻¹ᵁ Vb) ⊗[k] coordinates.coefficients) (x : Γ(X, Vb)) :
    letI := sectionAlg X₀.X.hom U
    restrictIdealCoefficient p I e
        (tensorDerivationAt ρ I hI X₀ p φ hφ hU ε hunit coordinates hVb y x) =
      tensorDerivationAt ρ I hI X₀ p φ hφ hU ε hunit coordinates hVa
        (restrictIdealCoefficient X₀.X.hom coordinates.coefficients
            (φ.preimage_mono e) y) (sectionRes p e x) := by
  letI := sectionAlg X₀.X.hom U
  letI := sectionAlg p Va
  letI := sectionAlg p Vb
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ Va)
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ Vb)
  apply (fibreCoefficient ρ I X₀.X.hom p φ hI hφ hVa).injective
  rw [coefficient_restrict I X₀.X.hom p φ e _ (fibreCoefficient_tmul ρ I X₀.X.hom p φ hI hφ hVb) _
    (fibreCoefficient_tmul ρ I X₀.X.hom p φ hI hφ hVa)]
  unfold tensorDerivationAt
  rw [liftDerivation_apply, liftDerivation_apply,
    fibreChartDerivation_restrict I X₀ hU ε hunit coordinates
      (isAffineOpen_preimage ρ X₀.X.hom p φ hφ hVb) (isAffineOpen_preimage ρ X₀.X.hom p φ hφ hVa)
      (φ.preimage_mono e)]
  exact congrArg _ (congrArg (fun f => f.hom x)
    (AbelianDeformClosedFibreProofs.appLE_restrict φ (φ.preimage_mono e) e le_rfl le_rfl))

/-- Compatible derivations on an open with given translated tensor coordinates. -/
private noncomputable def tensorDerivationsOn (W : X.Opens)
    (t : letI := sectionAlg X₀.X.hom U; letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ W)
      Γ(X₀.X.left, φ ⁻¹ᵁ W) ⊗[k] coordinates.coefficients) : derivationsOn p I W :=
  letI := sectionAlg X₀.X.hom U
  ⟨fun V => tensorDerivationAt ρ I hI X₀ p φ hφ hU ε hunit coordinates V.2.2
      (restrictIdealCoefficient X₀.X.hom coordinates.coefficients (φ.preimage_mono V.2.1) t), by
    intro Va Vb e x
    have h := tensorDerivationAt_restrict ρ I hI X₀ p φ hφ hU ε hunit coordinates Va.2.2 Vb.2.2 e
      (restrictIdealCoefficient X₀.X.hom coordinates.coefficients (φ.preimage_mono Vb.2.1) t) x
    rw [restrictIdealCoefficient_comp] at h
    exact h⟩

/-- The tensor coordinates of compatible derivations, as a linear map over the base. -/
private noncomputable def tensorDerivationsOnLinear (W : X.Opens) :
    letI := sectionAlg X₀.X.hom U
    letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ W)
    letI : Module S (Γ(X₀.X.left, φ ⁻¹ᵁ W) ⊗[k] coordinates.coefficients) :=
      Module.compHom _ (ρ : S →+* k)
    (Γ(X₀.X.left, φ ⁻¹ᵁ W) ⊗[k] coordinates.coefficients) →ₗ[S] derivationsOn p I W := by
  letI := sectionAlg X₀.X.hom U
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ W)
  letI : Module S (Γ(X₀.X.left, φ ⁻¹ᵁ W) ⊗[k] coordinates.coefficients) :=
    Module.compHom _ (ρ : S →+* k)
  refine
    { toFun := tensorDerivationsOn ρ I hI X₀ p φ hφ hU ε hunit coordinates W
      map_add' := fun t t' => Subtype.ext (funext fun V => ?_)
      map_smul' := fun s t => Subtype.ext (funext fun V => ?_) }
  · letI := sectionAlg p V.1
    letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ V.1)
    change tensorDerivationAt ρ I hI X₀ p φ hφ hU ε hunit coordinates V.2.2
        (restrictIdealCoefficient X₀.X.hom coordinates.coefficients
            (φ.preimage_mono V.2.1) (t + t')) =
      tensorDerivationAt ρ I hI X₀ p φ hφ hU ε hunit coordinates V.2.2
          (restrictIdealCoefficient X₀.X.hom coordinates.coefficients (φ.preimage_mono V.2.1) t) +
        tensorDerivationAt ρ I hI X₀ p φ hφ hU ε hunit coordinates V.2.2
          (restrictIdealCoefficient X₀.X.hom coordinates.coefficients (φ.preimage_mono V.2.1) t')
    rw [map_add]
    unfold tensorDerivationAt
    rw [fibreChartDerivation_add, liftDerivation_add]
  · letI := sectionAlg p V.1
    letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ V.1)
    change tensorDerivationAt ρ I hI X₀ p φ hφ hU ε hunit coordinates V.2.2
        (restrictIdealCoefficient X₀.X.hom coordinates.coefficients
            (φ.preimage_mono V.2.1) (ρ s • t)) =
      s • tensorDerivationAt ρ I hI X₀ p φ hφ hU ε hunit coordinates V.2.2
          (restrictIdealCoefficient X₀.X.hom coordinates.coefficients (φ.preimage_mono V.2.1) t)
    rw [map_smul]
    unfold tensorDerivationAt
    rw [fibreChartDerivation_smul, liftDerivation_smul]

private theorem tensorDerivationsOn_injective (W : X.Opens) :
    Function.Injective (tensorDerivationsOn ρ I hI X₀ p φ hφ hU ε hunit coordinates W) := by
  letI := sectionAlg X₀.X.hom U
  intro t t' h
  refine tensor_eq_of_locally_eq X₀.X.hom coordinates.coefficients
    (fun V : {V : X.Opens // V ≤ W ∧ IsAffineOpen V} => φ ⁻¹ᵁ V.1)
    (fun V => φ.preimage_mono V.2.1) (fun x hx => ?_) t t' fun V => ?_
  · obtain ⟨V, hVW, hV, hxV⟩ := exists_affine_nbhd φ hx
    exact ⟨⟨V, hVW, hV⟩, hxV⟩
  · have hV : tensorDerivationAt ρ I hI X₀ p φ hφ hU ε hunit coordinates V.2.2
        (restrictIdealCoefficient X₀.X.hom coordinates.coefficients (φ.preimage_mono V.2.1) t) =
        tensorDerivationAt ρ I hI X₀ p φ hφ hU ε hunit coordinates V.2.2
        (restrictIdealCoefficient X₀.X.hom coordinates.coefficients (φ.preimage_mono V.2.1) t') :=
      congrArg (fun D : derivationsOn p I W => D.val V) h
    exact fibreChartDerivation_injective I X₀ hU ε hunit coordinates _
      (liftDerivation_injective ρ I X₀.X.hom p φ hI hφ V.2.2 hV)

private theorem tensorDerivationsOn_surjective (W : X.Opens) (hW : IsAffineOpen (φ ⁻¹ᵁ W)) :
    Function.Surjective (tensorDerivationsOn ρ I hI X₀ p φ hφ hU ε hunit coordinates W) := by
  letI := sectionAlg X₀.X.hom U
  intro D
  choose d hd using fun V : {V : X.Opens // V ≤ W ∧ IsAffineOpen V} =>
    fibreCoefficient_descends ρ I X₀.X.hom p φ hI hφ V.2.2 (D.val V)
  have hsurj (V : {V : X.Opens // V ≤ W ∧ IsAffineOpen V}) :=
    letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ V.1)
    (coordinates.equiv Γ(X₀.X.left, φ ⁻¹ᵁ V.1)).surjective
      (translatedAffineChartCoordinates X₀ (affineOpenOver X₀.X hU) ε (hunit _)
        (affineOpenOver X₀.X (isAffineOpen_preimage ρ X₀.X.hom p φ hφ V.2.2)) (d V))
  choose tV htV using hsurj
  have hdV (V : {V : X.Opens // V ≤ W ∧ IsAffineOpen V}) :
      fibreChartDerivation I X₀ hU ε hunit coordinates
        (isAffineOpen_preimage ρ X₀.X.hom p φ hφ V.2.2) (tV V) = d V :=
    fibreChartDerivation_eq I X₀ hU ε hunit coordinates _ _ _ fun x => by rw [htV V]
  have hcompat (Vb Va : {V : X.Opens // V ≤ W ∧ IsAffineOpen V}) (h : Va.1 ≤ Vb.1) :
      restrictIdealCoefficient X₀.X.hom coordinates.coefficients
          (φ.preimage_mono h) (tV Vb) = tV Va := by
    letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ Va.1)
    letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ Vb.1)
    letI := sectionAlg p Va.1
    letI := sectionAlg p Vb.1
    apply (coordinates.equiv Γ(X₀.X.left, φ ⁻¹ᵁ Va.1)).injective
    rw [htV Va]
    letI : Module Γ(X₀.X.left, U) (Γ(X₀.X.left, φ ⁻¹ᵁ Va.1) ⊗[k] I) :=
      Module.compHom _ ((Algebra.ofId k Γ(X₀.X.left, φ ⁻¹ᵁ Va.1)).comp ε).toRingHom
    refine Derivation.ext fun x => ?_
    refine (coordinates_map I X₀ ε coordinates (sectionRes X₀.X.hom (φ.preimage_mono h)) (tV Vb)
      x).symm.trans ?_
    rw [htV Vb]
    exact translatedAffineChartCoordinates_restrict (A := Γ(X₀.X.left, φ ⁻¹ᵁ Vb.1))
      (A' := Γ(X₀.X.left, φ ⁻¹ᵁ Va.1)) X₀ (affineOpenOver X₀.X hU) ε (hunit _) (hunit _)
      (affineOpenOver X₀.X (isAffineOpen_preimage ρ X₀.X.hom p φ hφ Vb.2.2))
      (affineOpenOver X₀.X (isAffineOpen_preimage ρ X₀.X.hom p φ hφ Va.2.2)) (d Vb) (d Va)
      (sectionRes X₀.X.hom (φ.preimage_mono h)) (sectionRes X₀.X.hom (φ.preimage_mono h))
      (affineOpenOver_restrict X₀.X _ _ (φ.preimage_mono h)) (fun _ => rfl)
      (AbelianDeformClosedFibreProofs.closedFibre_derivation_restrict p X₀.X.hom φ ρ I hφ Vb.2.2 h
        (D.val Vb) (D.val Va) (d Vb) (d Va) (fibreCoefficient ρ I X₀.X.hom p φ hI hφ Vb.2.2)
        (fibreCoefficient ρ I X₀.X.hom p φ hI hφ Va.2.2)
        (fibreCoefficient_tmul ρ I X₀.X.hom p φ hI hφ Vb.2.2)
        (fibreCoefficient_tmul ρ I X₀.X.hom p φ hI hφ Va.2.2) (hd Vb) (hd Va)
        (fun a => D.2 Va Vb h a)) x
  obtain ⟨t, ht⟩ := exists_tensor_gluing_of_refine X₀.X.hom coordinates.coefficients hW.isCompact
    (fun V : {V : X.Opens // V ≤ W ∧ IsAffineOpen V} => φ ⁻¹ᵁ V.1) (fun Va Vb => Va.1 ≤ Vb.1)
    (fun h => φ.preimage_mono h) (fun V => φ.preimage_mono V.2.1)
    (fun x hx => by
      obtain ⟨V, hVW, hV, hxV⟩ := exists_affine_nbhd φ hx
      exact ⟨⟨V, hVW, hV⟩, hxV⟩)
    (fun Va Vb x hxa hxb => by
      obtain ⟨V, hV, hVaff, hxV⟩ := exists_affine_nbhd φ (W := Va.1 ⊓ Vb.1) ⟨hxa, hxb⟩
      exact ⟨⟨V, hV.trans (inf_le_left.trans Va.2.1), hVaff⟩, hV.trans inf_le_left,
        hV.trans inf_le_right, hxV⟩)
    tV fun Vb Va h => hcompat Vb Va h
  refine ⟨t, Subtype.ext (funext fun V => ?_)⟩
  change tensorDerivationAt ρ I hI X₀ p φ hφ hU ε hunit coordinates V.2.2
    (restrictIdealCoefficient X₀.X.hom coordinates.coefficients (φ.preimage_mono V.2.1) t) = D.val V
  rw [ht V]
  unfold tensorDerivationAt
  rw [hdV V]
  exact liftDerivation_eq ρ I X₀.X.hom p φ hI hφ V.2.2 (D.val V) (d V) (hd V)

/-- The translated tensor coordinate family of compatible derivations.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
private noncomputable def derivationTensorFamily :
    letI := sectionAlg X₀.X.hom U
    DerivationCoordinateFamily (ρ : S →+* k) coordinates.coefficients X₀.X p I φ :=
  letI := sectionAlg X₀.X.hom U
  fun W hW =>
    letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ W)
    letI : Module S (Γ(X₀.X.left, φ ⁻¹ᵁ W) ⊗[k] coordinates.coefficients) :=
      Module.compHom _ (ρ : S →+* k)
    (LinearEquiv.ofBijective (tensorDerivationsOnLinear ρ I hI X₀ p φ hφ hU ε hunit coordinates W)
      ⟨tensorDerivationsOn_injective ρ I hI X₀ p φ hφ hU ε hunit coordinates W,
        tensorDerivationsOn_surjective ρ I hI X₀ p φ hφ hU ε hunit coordinates W hW⟩).toModuleIso.symm

private theorem derivationTensorFamily_hom_apply (W : X.Opens) (hW : IsAffineOpen (φ ⁻¹ᵁ W))
    (t : letI := sectionAlg X₀.X.hom U; letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ W)
      Γ(X₀.X.left, φ ⁻¹ᵁ W) ⊗[k] coordinates.coefficients) :
    (derivationTensorFamily ρ I hI X₀ p φ hφ hU ε hunit coordinates W hW).hom.hom
      (tensorDerivationsOn ρ I hI X₀ p φ hφ hU ε hunit coordinates W t) = t := by
  letI := sectionAlg X₀.X.hom U
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ W)
  letI : Module S (Γ(X₀.X.left, φ ⁻¹ᵁ W) ⊗[k] coordinates.coefficients) :=
    Module.compHom _ (ρ : S →+* k)
  exact (LinearEquiv.ofBijective (tensorDerivationsOnLinear ρ I hI X₀ p φ hφ hU ε hunit coordinates W)
    ⟨tensorDerivationsOn_injective ρ I hI X₀ p φ hφ hU ε hunit coordinates W,
      tensorDerivationsOn_surjective ρ I hI X₀ p φ hφ hU ε hunit coordinates W hW⟩).symm_apply_apply t

private theorem derivationTensorFamily_natural :
    (derivationTensorFamily ρ I hI X₀ p φ hφ hU ε hunit coordinates).Natural := by
  letI := sectionAlg X₀.X.hom U
  intro W W' f hW hW'
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro D
  obtain ⟨t, rfl⟩ := tensorDerivationsOn_surjective ρ I hI X₀ p φ hφ hU ε hunit coordinates W hW D
  have hrestrict : restrictDerivations p I (leOfHom f)
      (tensorDerivationsOn ρ I hI X₀ p φ hφ hU ε hunit coordinates W t) =
      tensorDerivationsOn ρ I hI X₀ p φ hφ hU ε hunit coordinates W'
        (restrictIdealCoefficient X₀.X.hom coordinates.coefficients
            (φ.preimage_mono (leOfHom f)) t) := by
    refine Subtype.ext (funext fun V => ?_)
    change tensorDerivationAt ρ I hI X₀ p φ hφ hU ε hunit coordinates V.2.2
        (restrictIdealCoefficient X₀.X.hom coordinates.coefficients
            (φ.preimage_mono (V.2.1.trans (leOfHom f))) t) =
      tensorDerivationAt ρ I hI X₀ p φ hφ hU ε hunit coordinates V.2.2
        (restrictIdealCoefficient X₀.X.hom coordinates.coefficients (φ.preimage_mono V.2.1)
          (restrictIdealCoefficient X₀.X.hom coordinates.coefficients
              (φ.preimage_mono (leOfHom f)) t))
    rw [restrictIdealCoefficient_comp]
  change (derivationTensorFamily ρ I hI X₀ p φ hφ hU ε hunit coordinates W' hW').hom.hom
      (restrictDerivations p I (leOfHom f)
        (tensorDerivationsOn ρ I hI X₀ p φ hφ hU ε hunit coordinates W t)) =
    ((coefficientFunctor (ρ : S →+* k) coordinates.coefficients).map
      ((structureSections X₀.X).map (homOfLE (φ.preimage_mono (leOfHom f))).op)).hom
      ((derivationTensorFamily ρ I hI X₀ p φ hφ hU ε hunit coordinates W hW).hom.hom
        (tensorDerivationsOn ρ I hI X₀ p φ hφ hU ε hunit coordinates W t))
  rw [hrestrict, derivationTensorFamily_hom_apply, derivationTensorFamily_hom_apply]
  rfl

private theorem derivationTensorFamily_chart (W : X.Opens) (hW : IsAffineOpen (φ ⁻¹ᵁ W))
    (V : X.Opens) (hVW : V ≤ W) (hV : IsAffineOpen V) (hV₀ : IsAffineOpen (φ ⁻¹ᵁ V)) :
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
                ((derivationTensorFamily ρ I hI X₀ p φ hφ hU ε hunit coordinates W hW).hom.hom D)) =
          translatedAffineChartCoordinates X₀ (affineOpenOver X₀.X hU) ε
            (hunit Γ(X₀.X.left, φ ⁻¹ᵁ V)) (affineOpenOver X₀.X hV₀) d := by
  letI := sectionAlg X₀.X.hom U
  letI := sectionAlg p V
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ V)
  intro c hc D d hd
  obtain ⟨t, rfl⟩ := tensorDerivationsOn_surjective ρ I hI X₀ p φ hφ hU ε hunit coordinates W hW D
  rw [derivationTensorFamily_hom_apply]
  have hdV : d = fibreChartDerivation I X₀ hU ε hunit coordinates
      (isAffineOpen_preimage ρ X₀.X.hom p φ hφ hV)
      (restrictIdealCoefficient X₀.X.hom coordinates.coefficients (φ.preimage_mono hVW) t) := by
    apply descent_unique ρ X₀.X.hom p φ hφ hV
    intro a
    rw [hd a, coefficient_unique I X₀.X.hom p (φ.appLE V (φ ⁻¹ᵁ V) le_rfl) c
      (fibreCoefficient ρ I X₀.X.hom p φ hI hφ hV) hc
      (fibreCoefficient_tmul ρ I X₀.X.hom p φ hI hφ hV)]
    exact liftDerivation_apply ρ I X₀.X.hom p φ hI hφ hV
      (fibreChartDerivation I X₀ hU ε hunit coordinates
        (isAffineOpen_preimage ρ X₀.X.hom p φ hφ hV)
        (restrictIdealCoefficient X₀.X.hom coordinates.coefficients (φ.preimage_mono hVW) t)) a
  rw [hdV, translate_fibreChartDerivation]
  rfl

end DerivationsOn


#print axioms derivationTensorFamily
#print axioms derivationTensorFamily_natural
#print axioms derivationTensorFamily_chart

end HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformTangentCoordinatesGlue
