module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Families.ComplexLatticeRepresentationDefs
public import HodgeLean.Foundations.Library.Families.FLTComplexAdapters
public import HodgeLean.Foundations.Library.Families.FLTAbelianSchemeAdapter
public import HodgeLean.Adapters.GagaWiring
public import HodgeLean.Foundations.Program.TorusAlgebraizationB52Hermitian
public import Mathlib.Analysis.Complex.Cardinality

public section

/-! # Group endomorphisms in the exponential marking: general steps

General steps for `FLTMarkedRep`:

* group endomorphisms (`ComplexLatticeRepresentation.IsGroupEnd`) of a complex FLT polarised abelian
  scheme `Y` are exactly the endomorphisms over `Spec ℂ` whose `Over.homMk` is a morphism of monoid
  objects for the Yoneda group object `Y.L.grpObjOverMk` (`isMonHom_homMk`,
  `isGroupEnd_of_isMonHom`), and they are closed under identity, composition and the pointwise
  group-law sum;
* for any marked uniformization `u` of a complex abelian variety: the marked lattice map is
  injective and spans the cover over `ℂ`; a complex-linear lift of a self-map of the complex points
  through `u.cover` is unique (a complex-linear map with values in the countable lattice is zero),
  and it carries the lattice to itself through a unique integral map
  (`existsUnique_latticeMap_of_cover_lift`);
* for main's exponential marking, the cover is a group homomorphism and every analytic
  representation yields a lift (`analyticLift_cover`).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian CerednikDrinfeld.QM
open TopologicalSpace
open CategoryTheory.CartesianMonoidalCategory
open HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open HodgeLean.Foundations.Library.Families.ComplexLatticeRepresentation
open scoped CategoryTheory.MonObj MonoidalCategory TensorProduct

namespace HodgeLean.Foundations.Library.Families.FLTMarkedRepProofs

/-! ## Group endomorphisms and monoid-object morphisms -/

/-- The `Over` morphism of an identity endomorphism is the identity.
Source: Mathlib `CategoryTheory.Over.OverMorphism.ext`. -/
theorem homMk_id {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ) (h : 𝟙 Y.A ≫ Y.f = Y.f) :
    (Over.homMk (U := Over.mk Y.f) (V := Over.mk Y.f) (𝟙 Y.A) h : Over.mk Y.f ⟶ Over.mk Y.f) =
      𝟙 (Over.mk Y.f) :=
  Over.OverMorphism.ext rfl

/-- The `Over` morphism of a composite is the composite of the `Over` morphisms.
Source: Mathlib `CategoryTheory.Over.OverMorphism.ext`. -/
theorem homMk_comp {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ) {e e' : Y.A ⟶ Y.A}
    (h : e ≫ Y.f = Y.f) (h' : e' ≫ Y.f = Y.f) (h'' : (e ≫ e') ≫ Y.f = Y.f) :
    (Over.homMk (U := Over.mk Y.f) (V := Over.mk Y.f) (e ≫ e') h'' : Over.mk Y.f ⟶ Over.mk Y.f) =
      Over.homMk (U := Over.mk Y.f) (V := Over.mk Y.f) e h ≫
        Over.homMk (U := Over.mk Y.f) (V := Over.mk Y.f) e' h' :=
  Over.OverMorphism.ext rfl

/-- A group endomorphism respects the Yoneda group law on `T`-points for every `T` over `Spec ℂ`.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75,
`RelativeGroupLaw.overHomEquivSchemeHomOver_mul` (checked against source). -/
theorem homMk_comp_mul {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ) (e : Y.A ⟶ Y.A)
    (he : IsGroupEnd Y e) (T : Over (Spec (CommRingCat.of ℂ))) :
    letI := Y.L.grpObjOverMk
    ∀ a b : T ⟶ Over.mk Y.f, (a * b) ≫ Over.homMk (U := Over.mk Y.f) (V := Over.mk Y.f) e he.1 =
      (a ≫ Over.homMk (U := Over.mk Y.f) (V := Over.mk Y.f) e he.1) *
        (b ≫ Over.homMk (U := Over.mk Y.f) (V := Over.mk Y.f) e he.1) := by
  letI := Y.L.grpObjOverMk
  intro a b
  apply (overHomEquivSchemeHomOver T Y.f).injective
  have hpush : ∀ c : T ⟶ Over.mk Y.f,
      overHomEquivSchemeHomOver T Y.f
          (c ≫ Over.homMk (U := Over.mk Y.f) (V := Over.mk Y.f) e he.1) =
        pushPt e he.1 (overHomEquivSchemeHomOver T Y.f c) := fun _ ↦ rfl
  rw [hpush, Y.L.overHomEquivSchemeHomOver_mul, Y.L.overHomEquivSchemeHomOver_mul, hpush, hpush]
  exact he.2 T.hom _ _

/-- B4a's step: a group endomorphism is a morphism of monoid objects for `Y.L.grpObjOverMk`.
Source: Mathlib `IsMonHom`, `MonObj.mul_eq_mul`, `MonObj.one_eq_one`; FLT port at 6e837e75,
`relativeGroupLawOfGrpObj` and `RelativeGroupLaw.grpObjOverMk` (checked against source). -/
theorem isMonHom_homMk {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ) (e : Y.A ⟶ Y.A)
    (he : IsGroupEnd Y e) :
    letI := Y.L.grpObjOverMk
    IsMonHom (Over.homMk (U := Over.mk Y.f) (V := Over.mk Y.f) e he.1 :
      Over.mk Y.f ⟶ Over.mk Y.f) := by
  letI := Y.L.grpObjOverMk
  have key := homMk_comp_mul Y e he
  refine ⟨?_, ?_⟩
  · rw [MonObj.one_eq_one]
    have h := key _ (1 : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ Over.mk Y.f) 1
    rw [one_mul] at h
    exact mul_eq_left.mp h.symm
  · rw [MonObj.mul_eq_mul, key, MonObj.comp_mul, tensorHom_fst, tensorHom_snd]

/-- Converse of `isMonHom_homMk`: a morphism of monoid objects over `Spec ℂ` is a group
endomorphism.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75,
`RelativeGroupLaw.overHomEquivSchemeHomOver_mul` (checked against source); Mathlib `MonObj.mul_comp`. -/
theorem isGroupEnd_of_isMonHom {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ) (e : Y.A ⟶ Y.A)
    (h : e ≫ Y.f = Y.f)
    (hm : letI := Y.L.grpObjOverMk
      IsMonHom (Over.homMk (U := Over.mk Y.f) (V := Over.mk Y.f) e h : Over.mk Y.f ⟶ Over.mk Y.f)) :
    IsGroupEnd Y e := by
  letI := Y.L.grpObjOverMk
  refine ⟨h, fun {T} t P Q ↦ ?_⟩
  obtain ⟨a, rfl⟩ := (overHomEquivSchemeHomOver (Over.mk t) Y.f).surjective P
  obtain ⟨b, rfl⟩ := (overHomEquivSchemeHomOver (Over.mk t) Y.f).surjective Q
  have hmul := Y.L.overHomEquivSchemeHomOver_mul (Over.mk t)
  have h1 : Y.L.mul t (overHomEquivSchemeHomOver (Over.mk t) Y.f a)
      (overHomEquivSchemeHomOver (Over.mk t) Y.f b) =
        overHomEquivSchemeHomOver (Over.mk t) Y.f (a * b) := (hmul a b).symm
  have h2 : overHomEquivSchemeHomOver (Over.mk t) Y.f
      ((a * b) ≫ Over.homMk (U := Over.mk Y.f) (V := Over.mk Y.f) e h) =
        overHomEquivSchemeHomOver (Over.mk t) Y.f
          ((a ≫ Over.homMk (U := Over.mk Y.f) (V := Over.mk Y.f) e h) *
            (b ≫ Over.homMk (U := Over.mk Y.f) (V := Over.mk Y.f) e h)) := by
    rw [MonObj.mul_comp]
  rw [h1]
  exact h2.trans (hmul _ _)

/-- The identity is a group endomorphism.
Source: Mathlib `IsMonHom` instance for `𝟙`; `isGroupEnd_of_isMonHom`. -/
theorem isGroupEnd_id {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ) : IsGroupEnd Y (𝟙 Y.A) := by
  letI := Y.L.grpObjOverMk
  refine isGroupEnd_of_isMonHom Y (𝟙 Y.A) (Category.id_comp _) ?_
  rw [homMk_id Y]
  infer_instance

/-- Group endomorphisms are closed under composition.
Source: Mathlib `IsMonHom` instance for composites; `isMonHom_homMk`, `isGroupEnd_of_isMonHom`. -/
theorem isGroupEnd_comp {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ) (e e' : Y.A ⟶ Y.A)
    (he : IsGroupEnd Y e) (he' : IsGroupEnd Y e') : IsGroupEnd Y (e ≫ e') := by
  letI := Y.L.grpObjOverMk
  haveI := isMonHom_homMk Y e he
  haveI := isMonHom_homMk Y e' he'
  refine isGroupEnd_of_isMonHom Y (e ≫ e') (by rw [Category.assoc, he'.1, he.1]) ?_
  rw [homMk_comp Y he.1 he'.1]
  infer_instance

/-- The pointwise group-law sum of three endomorphisms, as in `LatticeRepresentation.rep_add`, is
the sum in the group of morphisms into the Yoneda group object, after any `x : T ⟶ Over.mk Y.f`.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75,
`RelativeGroupLaw.overHomEquivSchemeHomOver_mul` (checked against source). -/
theorem comp_homMk_eq_mul_of_pointwise {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ)
    (e₁ e₂ e₃ : Y.A ⟶ Y.A) (h₁ : e₁ ≫ Y.f = Y.f) (h₂ : e₂ ≫ Y.f = Y.f) (h₃ : e₃ ≫ Y.f = Y.f)
    (hsum : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of ℂ)) (P : SchemeHomOver t Y.f),
      pushPt e₃ h₃ P = Y.L.mul t (pushPt e₁ h₁ P) (pushPt e₂ h₂ P))
    (T : Over (Spec (CommRingCat.of ℂ))) :
    letI := Y.L.grpObjOverMk
    ∀ x : T ⟶ Over.mk Y.f, x ≫ Over.homMk (U := Over.mk Y.f) (V := Over.mk Y.f) e₃ h₃ =
      (x ≫ Over.homMk (U := Over.mk Y.f) (V := Over.mk Y.f) e₁ h₁) *
        (x ≫ Over.homMk (U := Over.mk Y.f) (V := Over.mk Y.f) e₂ h₂) := by
  letI := Y.L.grpObjOverMk
  intro x
  apply (overHomEquivSchemeHomOver T Y.f).injective
  rw [Y.L.overHomEquivSchemeHomOver_mul]
  exact hsum T.hom (overHomEquivSchemeHomOver T Y.f x)

/-- The pointwise group-law sum of two group endomorphisms is a group endomorphism.
Source: `AbelianEnd.isMonHom_mul` (Mathlib `Hom.commGroup`); `comp_homMk_eq_mul_of_pointwise`. -/
theorem isGroupEnd_of_pointwise_mul {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ)
    (e₁ e₂ e₃ : Y.A ⟶ Y.A) (h₁ : e₁ ≫ Y.f = Y.f) (h₂ : e₂ ≫ Y.f = Y.f) (h₃ : e₃ ≫ Y.f = Y.f)
    (he₁ : IsGroupEnd Y e₁) (he₂ : IsGroupEnd Y e₂)
    (hsum : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of ℂ)) (P : SchemeHomOver t Y.f),
      pushPt e₃ h₃ P = Y.L.mul t (pushPt e₁ h₁ P) (pushPt e₂ h₂ P)) :
    IsGroupEnd Y e₃ := by
  letI := Y.L.grpObjOverMk
  haveI := Y.L.isCommMonObj_grpObjOverMk Y.comm
  haveI := isMonHom_homMk Y e₁ he₁
  haveI := isMonHom_homMk Y e₂ he₂
  refine isGroupEnd_of_isMonHom Y e₃ h₃ ?_
  have h := comp_homMk_eq_mul_of_pointwise Y e₁ e₂ e₃ h₁ h₂ h₃ hsum (Over.mk Y.f) (𝟙 _)
  simp only [Category.id_comp] at h
  rw [h]
  exact AbelianEnd.isMonHom_mul _ _

/-! ## Marked uniformizations -/

section Marked

variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- The marked lattice map of a marked uniformization is injective.
Source: `b52_lattice_injective` (weight one); Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed.
(2004), §1.1 (citation not checked against the text). -/
theorem lattice_injective (u : MarkedUniformization X) :
    Function.Injective (b5_lattice (Fin u.rank → ℤ) u.filtration) :=
  b52_lattice_injective (Fin u.rank → ℤ) u.filtration u.weightOne

/-- The marked lattice spans the cover over `ℂ`.
Source: Mathlib `TensorProduct.induction_on`, `Submodule.mkQ_surjective`; Birkenhake–Lange,
*Complex Abelian Varieties*, 2nd ed. (2004), §1.1 (citation not checked against the text). -/
theorem lattice_span (u : MarkedUniformization X) :
    Submodule.span ℂ (Set.range (b5_lattice (Fin u.rank → ℤ) u.filtration)) = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  obtain ⟨q, rfl⟩ := (b2_coord ((ℂ ⊗[ℤ] (Fin u.rank → ℤ)) ⧸ u.filtration)).surjective z
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective u.filtration q
  induction x using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, map_zero]
    exact Submodule.zero_mem _
  | tmul a l =>
    have h : a ⊗ₜ[ℤ] l = a • ((1 : ℂ) ⊗ₜ[ℤ] l) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h, map_smul, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  | add x y hx hy =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ hx hy

/-- Two complex-linear self-maps of the cover with the same image in the complex points are equal:
their difference takes values in the countable marked lattice, so it is zero.
Source: `MarkedUniformization.fibres`; Mathlib `not_countable_complex`, `smul_left_injective`. -/
theorem linearMap_eq_of_cover_eq (u : MarkedUniformization X)
    (ρ ρ' : b5_V (Fin u.rank → ℤ) u.filtration →ₗ[ℂ] b5_V (Fin u.rank → ℤ) u.filtration)
    (h : ∀ z, u.cover (ρ z) = u.cover (ρ' z)) : ρ = ρ' := by
  have hrange : ∀ z, (ρ' - ρ) z ∈ Set.range (b5_lattice (Fin u.rank → ℤ) u.filtration) := by
    intro z
    obtain ⟨l, hl⟩ := (u.fibres (ρ z) (ρ' z)).mp (h z)
    exact ⟨l, by rw [LinearMap.sub_apply, hl, add_sub_cancel_left]⟩
  have hzero : ∀ z, (ρ' - ρ) z = 0 := by
    intro z
    by_contra hz
    have hinj : Function.Injective fun t : ℂ ↦ t • (ρ' - ρ) z := smul_left_injective ℂ hz
    have hsub : Set.range (fun t : ℂ ↦ t • (ρ' - ρ) z) ⊆
        Set.range (b5_lattice (Fin u.rank → ℤ) u.filtration) := by
      rintro _ ⟨t, rfl⟩
      show t • (ρ' - ρ) z ∈ _
      have ht : t • (ρ' - ρ) z = (ρ' - ρ) (t • z) := ((ρ' - ρ).map_smul t z).symm
      rw [ht]
      exact hrange (t • z)
    have hc : (Set.univ : Set ℂ).Countable := by
      rw [← Set.preimage_range (fun t : ℂ ↦ t • (ρ' - ρ) z)]
      exact ((Set.countable_range _).mono hsub).preimage hinj
    exact not_countable_complex hc
  exact (sub_eq_zero.mp (LinearMap.ext fun z ↦ (hzero z).trans (LinearMap.zero_apply z).symm)).symm

/-- A self-map of the complex points with a complex-linear lift through the cover carries the marked
lattice to itself through a unique integral map, and the lift with that property is unique.
Source: `MarkedUniformization.fibres`, `lattice_injective`, `linearMap_eq_of_cover_eq`;
Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.2, analytic and rational
representations (citation not checked against the text). -/
theorem existsUnique_latticeMap_of_cover_lift (u : MarkedUniformization X)
    (φ : ComplexPoint X → ComplexPoint X)
    (hρ : ∃ ρ : b5_V (Fin u.rank → ℤ) u.filtration →ₗ[ℂ] b5_V (Fin u.rank → ℤ) u.filtration,
      ∀ z, φ (u.cover z) = u.cover (ρ z)) :
    ∃! T : (Fin u.rank → ℤ) →ₗ[ℤ] (Fin u.rank → ℤ),
      ∃ ρ : b5_V (Fin u.rank → ℤ) u.filtration →ₗ[ℂ] b5_V (Fin u.rank → ℤ) u.filtration,
        (∀ z, φ (u.cover z) = u.cover (ρ z)) ∧
        ∀ l, ρ (b5_lattice _ u.filtration l) = b5_lattice _ u.filtration (T l) := by
  obtain ⟨ρ, hρ⟩ := hρ
  have hex : ∀ l, ∃ l', ρ (b5_lattice _ u.filtration l) = b5_lattice _ u.filtration l' := by
    intro l
    have h0 : u.cover 0 = u.cover (b5_lattice _ u.filtration l) :=
      (u.fibres 0 _).mpr ⟨l, (zero_add _).symm⟩
    have h1 : u.cover (ρ 0) = u.cover (ρ (b5_lattice _ u.filtration l)) := by
      rw [← hρ, ← hρ, h0]
    obtain ⟨l', hl'⟩ := (u.fibres _ _).mp h1
    exact ⟨l', by rw [hl', map_zero, zero_add]⟩
  choose t ht using hex
  have hinj := lattice_injective u
  have hadd : ∀ a b, t (a + b) = t a + t b := fun a b ↦ hinj (by
    rw [map_add, ← ht (a + b), ← ht a, ← ht b, map_add, map_add])
  refine ⟨(AddMonoidHom.mk' t hadd).toIntLinearMap, ⟨ρ, hρ, ht⟩, ?_⟩
  rintro T' ⟨ρ', hρ', hT'⟩
  have hρρ' : ρ' = ρ := linearMap_eq_of_cover_eq u ρ' ρ fun z ↦ by rw [← hρ', ← hρ]
  refine LinearMap.ext fun l ↦ hinj ?_
  have h := hT' l
  rw [hρρ', ht] at h
  exact h.symm

end Marked

/-- The cover of main's exponential marking is a group homomorphism.
Source: `FLTComplexAdapters.markedUniformization_cover` (B4b); `complexExponentialHom` (S12). -/
theorem markedUniformization_cover_add (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (z w : b5_V (Fin (markedUniformization X).rank → ℤ) (markedUniformization X).filtration) :
    (markedUniformization X).cover (z + w) =
      (markedUniformization X).cover z * (markedUniformization X).cover w := by
  obtain ⟨c, hc, -⟩ := FLTComplexAdapters.markedUniformization_cover X
  rw [hc, hc, hc, map_add]
  exact (congrArg Additive.toMul ((complexExponentialHom X (dim X.left)).map_add (c z) (c w))).trans
    (toMul_add _ _)

/-- An endomorphism of the linear coordinates that lifts `φ` through the exponential gives, after
transport by the coordinates `c` of B4b, a lift of `φ` through the cover of the exponential marking.
Source: `FLTComplexAdapters.markedUniformization_cover` (B4b); Birkenhake–Lange, *Complex Abelian
Varieties*, 2nd ed. (2004), §1.2, analytic representation (citation not checked against the text).
-/
theorem analyticLift_cover (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (c : b5_V (Fin (markedUniformization X).rank → ℤ) (markedUniformization X).filtration
        ≃L[ℂ] (Fin (dim X.left) → ℂ))
    (hc : ∀ z, (markedUniformization X).cover z =
      Additive.toMul (complexExponential X (dim X.left) (c z)))
    (A : Module.End ℂ (Fin (dim X.left) → ℂ)) (φ : X ⟶ X)
    (hA : ∀ v, Additive.toMul (complexExponential X (dim X.left) (A v)) =
      Point.map φ (Additive.toMul (complexExponential X (dim X.left) v))) :
    ∀ z, Point.map φ ((markedUniformization X).cover z) = (markedUniformization X).cover
      ((c.symm.toLinearEquiv.toLinearMap ∘ₗ A ∘ₗ c.toLinearEquiv.toLinearMap) z) := by
  intro z
  rw [hc, hc]
  change _ = Additive.toMul (complexExponential X (dim X.left) (c (c.symm (A (c z)))))
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact (hA (c z)).symm

end HodgeLean.Foundations.Library.Families.FLTMarkedRepProofs
