module
-- shake: keep-all

public import HodgeLean.Foundations.Library.BaseChange.AffineSectionBaseChangeProofs

/-! # Flat base change of sections over a quasi-compact quasi-separated open

Scope. For a base change square of schemes along a flat ring map `R → S`
(`H : IsPullback h pS p (Spec.map (algebraMap R S))`), a quasi-coherent module `M` on `X` and a
quasi-compact quasi-separated open `U ⊆ X`, main's canonical comparison
`S ⊗_R M(U) → (h^* M)(h⁻¹ U)` (`AlgebraicGeometry.Scheme.Modules.geometricSectionComparison`) is
bijective (`qcqsSections_flatBaseChange_bijective`, the proof). Over the affine base `Spec R` the
open `U = ⊤` satisfies both topological hypotheses as soon as the structure map is quasi-compact and
quasi-separated (`isCompact_top_of_quasiCompact`, `isQuasiSeparated_top_of_quasiSeparated`), which
is the form the consumer leaf `counit_epi_of_fieldExtension_aux` uses. Over a field extension and an
affine open the dimensions of the two sides agree (`affineSections_fieldExtension_finrank`, a
corollary of main's affine bijectivity).

Main already has the affine case for any ring map
(`affine_geometricSectionComparison_bijective`,
`AffineGeometricSections.lean:21`), its unit formula
(`geometricSectionComparison_tmul`, `GeometricSectionMap.lean:79`) and its
naturality in the open (`geometricSectionComparison_restrict`,
`GeometricNaturality.lean:21`); this module does not restate them.

Not claimed here: higher cohomology, opens that are not quasi-compact or not
quasi-separated, and base change along a ring map that is not flat. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

universe u

namespace HodgeLean.Foundations.Library.BaseChange

/-- Degree-0 flat base change of sections of a quasi-coherent module over a
quasi-compact quasi-separated open: the canonical comparison
`S ⊗_R M(U) → (h^* M)(h⁻¹ U)` is bijective.
Source: Stacks Project, Lemma 30.5.2 (Tag 02KH), degree 0; Hartshorne,
Algebraic Geometry, GTM 52, Springer 1977, Ch. III Prop. 9.3. -/
theorem qcqsSections_flatBaseChange_bijective {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S]
    {X XS : Scheme.{u}} (p : X ⟶ Spec (.of R)) (pS : XS ⟶ Spec (.of S)) (h : XS ⟶ X)
    (H : IsPullback h pS p (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (M : X.Modules) [M.IsQuasicoherent] (U : X.Opens)
    (hU : IsCompact (U : Set X)) (hU' : IsQuasiSeparated (U : Set X)) :
    Function.Bijective (Scheme.Modules.geometricSectionComparison p pS h H.w M U) :=
  qcqsSections_flatBaseChange_bijective_aux p pS h H M U hU hU'

/-- A scheme quasi-compact over `Spec R` has a quasi-compact top open.
Source: Hartshorne, Algebraic Geometry, GTM 52, Springer 1977, Ch. II Ex. 3.2
over the affine (quasi-compact) base `Spec R`; Mathlib's
`QuasiCompact.compactSpace_of_compactSpace`
(`Mathlib/AlgebraicGeometry/Morphisms/QuasiCompact.lean:147`). -/
theorem isCompact_top_of_quasiCompact {R : Type u} [CommRing R] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of R)) [QuasiCompact p] : IsCompact ((⊤ : X.Opens) : Set X) := by
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  rw [TopologicalSpace.Opens.coe_top]
  exact isCompact_univ

/-- A scheme quasi-separated over `Spec R` has a quasi-separated top open.
Source: Stacks Project, Section 26.21 (separation axioms), over the affine,
hence quasi-separated, base `Spec R`; Mathlib's
`quasiSeparatedSpace_of_quasiSeparated`
(`Mathlib/AlgebraicGeometry/Morphisms/QuasiSeparated.lean:152`). -/
theorem isQuasiSeparated_top_of_quasiSeparated {R : Type u} [CommRing R] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of R)) [QuasiSeparated p] : IsQuasiSeparated ((⊤ : X.Opens) : Set X) := by
  haveI : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated p
  rw [TopologicalSpace.Opens.coe_top]
  exact isQuasiSeparated_univ

/-- Over a field extension `K → L`, the sections of the base change over the
inverse image of an affine open have the dimension of the original sections.
Source: Hartshorne, Algebraic Geometry, GTM 52, Springer 1977, Ch. II Prop. 5.2(e)
and Prop. 5.4, with `dim_L (L ⊗_K V) = dim_K V`. -/
theorem affineSections_fieldExtension_finrank {K L : Type u} [Field K] [Field L] [Algebra K L]
    {X XL : Scheme.{u}} (p : X ⟶ Spec (.of K)) (pL : XL ⟶ Spec (.of L)) (h : XL ⟶ X)
    (H : IsPullback h pL p (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    (M : X.Modules) [M.IsQuasicoherent] (U : X.Opens) (hU : IsAffineOpen U) :
    Module.finrank L (sectionModuleOverBase pL ((Scheme.Modules.pullback h).obj M) (h ⁻¹ᵁ U)) =
      Module.finrank K (sectionModuleOverBase p M U) := by
  rw [← (LinearEquiv.ofBijective (Scheme.Modules.geometricSectionComparison p pL h H.w M U)
      (affine_geometricSectionComparison_bijective p pL h H M U hU)).finrank_eq,
    Module.finrank_baseChange]

/-- The wrapper at the top open of a scheme quasi-compact and quasi-separated
over `Spec R`: the comparison on global sections is injective. -/
example {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    {X XS : Scheme.{u}} (p : X ⟶ Spec (.of R)) (pS : XS ⟶ Spec (.of S)) (h : XS ⟶ X)
    (H : IsPullback h pS p (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    [QuasiCompact p] [QuasiSeparated p] (M : X.Modules) [M.IsQuasicoherent] :
    Function.Injective (Scheme.Modules.geometricSectionComparison p pS h H.w M ⊤) :=
  (qcqsSections_flatBaseChange_bijective p pS h H M ⊤ (isCompact_top_of_quasiCompact p)
    (isQuasiSeparated_top_of_quasiSeparated p)).1

/-- info: 'HodgeLean.Foundations.Library.BaseChange.isCompact_top_of_quasiCompact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isCompact_top_of_quasiCompact

/-- info: 'HodgeLean.Foundations.Library.BaseChange.isQuasiSeparated_top_of_quasiSeparated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isQuasiSeparated_top_of_quasiSeparated

/-- info: 'HodgeLean.Foundations.Library.BaseChange.affineSections_fieldExtension_finrank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms affineSections_fieldExtension_finrank

end HodgeLean.Foundations.Library.BaseChange
