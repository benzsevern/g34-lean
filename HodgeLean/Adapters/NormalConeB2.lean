module

public import HodgeLean.Adapters.NormalConeB2Proofs

@[expose] public section

/-! # Geometric deformation to the normal cone: stage A3-B2

Scheme-level statements for the deformation to the normal cone of a scheme `X` over a field `k`
along a quasi-coherent ideal sheaf `I`. A family is a scheme over `X` and the parameter line
with affine charts `Spec Γ(X, U)[t, I(U)/t]` (`A3b2Deformation`); the charts are data.

Claimed: the affine localization identity; existence of a family; the punctured family and the
fibre over one; the zero fibre over each affine open as the spectrum of the normal cone ring with
its normalized quotient; flatness over the line; implication from local Noetherianity of `X` to
finite type over `X`; density of the punctured family; the closed family of a closed subscheme;
implication from Noetherianity of `X` to finiteness of the irreducible components, and from local
Noetherianity of `X` to finiteness of the generic lengths, of every closed subscheme of the zero
fibre; implication from Noetherianity of `X` to Noetherianity of the total space; and,
implication from Noetherianity of `X`, the formula for specialization of a prime cycle as the
fundamental cycle of the normal cone of the subvariety, with exact generic lengths.
Not claimed: uniqueness of families, regular immersions beyond affine charts, rational
equivalence, analytic specialization, the diagonal coefficient and the supported cup comparison;
these belong to later stages. The global zero fibre supplies the cone. Stage A3-B3 must construct
and use the global normal bundle of the diagonal, and a global cone cycle mapped into it; neither
is stated here. No projective completion `P(C ⊕ 1)` is presently needed.
-/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry

universe u

/-- Localizing the coefficient ring at one element localizes the extended Rees algebra,
through the functorial map sending `t` to `t` and `a/t` to `a/t`.
Source: Fulton, *Intersection Theory*, second edition, §5.1, p. 88; Atiyah–Macdonald,
*Introduction to Commutative Algebra*, Proposition 3.3 (localization is exact). -/
theorem a3b2_localization
    (R : Type*) [CommRing R] (I : Ideal R) (f : R) :
    letI : Algebra (a3cc3_deformationAlgebra I)
        (a3cc3_deformationAlgebra (I.map (algebraMap R (Localization.Away f)))) :=
      (a3b2_deformationMap (algebraMap R (Localization.Away f)) I _ le_rfl).toAlgebra
    IsLocalization.Away (algebraMap R (a3cc3_deformationAlgebra I) f)
      (a3cc3_deformationAlgebra (I.map (algebraMap R (Localization.Away f)))) :=
  a3b2_localization_aux R I f

example
    (R : Type*) [CommRing R] (I : Ideal R) (f : R) :
    letI : Algebra (a3cc3_deformationAlgebra I)
        (a3cc3_deformationAlgebra (I.map (algebraMap R (Localization.Away f)))) :=
      (a3b2_deformationMap (algebraMap R (Localization.Away f)) I _ le_rfl).toAlgebra
    IsLocalization.Away (algebraMap R (a3cc3_deformationAlgebra I) f)
      (a3cc3_deformationAlgebra (I.map (algebraMap R (Localization.Away f)))) :=
  a3b2_localization R I f

/-- Every scheme over a field has a deformation family along every quasi-coherent ideal sheaf.
Source: Fulton, *Intersection Theory*, second edition, §5.1, pp. 87–88; Hartshorne,
*Algebraic Geometry*, II, Exercise 5.17 (relative `Spec` of a quasi-coherent algebra). -/
theorem a3b2_exists
    (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) :
    Nonempty (A3b2Deformation k X p I) :=
  a3b2_exists_aux k X p I

example
    (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) :
    Nonempty (A3b2Deformation k X p I) :=
  a3b2_exists k X p I

/-- The punctured family is `X ×ₖ (𝔸¹ ∖ 0)`, through its two projections.
Source: Fulton, *Intersection Theory*, second edition, §5.1, p. 88. -/
theorem a3b2_punctured_isIso
    {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} (D : A3b2Deformation k X p I) :
    IsIso (a3b2_puncturedComparison D) :=
  a3b2_punctured_isIso_aux D

example
    {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} (D : A3b2Deformation k X p I) :
    IsIso (a3b2_puncturedComparison D) :=
  a3b2_punctured_isIso D

/-- The fibre over `t = 1` is `X`, through the projection.
Source: Fulton, *Intersection Theory*, second edition, §5.1, p. 88. -/
theorem a3b2_unitFibre
    {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} (D : A3b2Deformation k X p I) :
    IsIso (a3b2_unitFibreMap D) :=
  a3b2_unitFibre_aux D

example
    {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} (D : A3b2Deformation k X p I) :
    IsIso (a3b2_unitFibreMap D) :=
  a3b2_unitFibre D

/-- Over each affine open, the zero fibre is the spectrum of the normal cone ring, compatibly
with the chart and with the normalized quotient `a/t ↦ [a]₁`.
Source: Fulton, *Intersection Theory*, second edition, §§4.1 and 5.1, p. 88. -/
theorem a3b2_zeroFibre_cone
    {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} (D : A3b2Deformation k X p I)
    (U : X.affineOpens) :
    ∃ e : ((pullback.fst D.toLine (a3b2_point k 0)) ⁻¹ᵁ (D.toX ⁻¹ᵁ U.1)).toScheme ≅
        Spec (CommRingCat.of (a3cc3_normalConeRing (I.ideal U))),
      e.hom ≫ Spec.map (CommRingCat.ofHom (a3b2_coneQuotient (I.ideal U))) =
        a3b2_zeroFibreRestrict D U ≫ (D.chart U).hom :=
  a3b2_zeroFibre_cone_aux D U

example
    {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} (D : A3b2Deformation k X p I)
    (U : X.affineOpens) :
    ∃ e : ((pullback.fst D.toLine (a3b2_point k 0)) ⁻¹ᵁ (D.toX ⁻¹ᵁ U.1)).toScheme ≅
        Spec (CommRingCat.of (a3cc3_normalConeRing (I.ideal U))),
      e.hom ≫ Spec.map (CommRingCat.ofHom (a3b2_coneQuotient (I.ideal U))) =
        a3b2_zeroFibreRestrict D U ≫ (D.chart U).hom :=
  a3b2_zeroFibre_cone D U

/-- The family is flat over the parameter line, for every scheme over a field.
Source: Fulton, *Intersection Theory*, second edition, §5.1, p. 88; Stacks Project, Lemma 15.22.11 (tag 0549). -/
theorem a3b2_flat
    {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} (D : A3b2Deformation k X p I) :
    Flat D.toLine :=
  a3b2_flat_aux D

example
    {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} (D : A3b2Deformation k X p I) :
    Flat D.toLine :=
  a3b2_flat D

/-- Implication from local Noetherianity of `X` to finite type of the projection to `X`.
Source: Fulton, *Intersection Theory*, second edition, §5.1; Hartshorne, *Algebraic Geometry*, II,
Exercise 3.3 (finite type is affine-local). -/
theorem a3b2_locallyOfFiniteType
    {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} [IsLocallyNoetherian X]
    (D : A3b2Deformation k X p I) :
    LocallyOfFiniteType D.toX :=
  a3b2_locallyOfFiniteType_aux D

example
    {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} [IsLocallyNoetherian X]
    (D : A3b2Deformation k X p I) :
    LocallyOfFiniteType D.toX :=
  a3b2_locallyOfFiniteType D

/-- Implication from Noetherianity of `X` to Noetherianity of the total space. The projection
`toX` is affine, with the chart over an affine open `U` the spectrum of the finitely generated
`Γ(X, U)`-algebra `Γ(X, U)[t, I(U)/t]`, and `X` is covered by finitely many affine opens.
Source: Fulton, *Intersection Theory*, second edition, §5.1, pp. 87–88; Hilbert basis theorem
(Atiyah–Macdonald, *Introduction to Commutative Algebra*, Corollary 7.7); Hartshorne,
*Algebraic Geometry*, II, Proposition 3.2 (Noetherianity is affine-local). -/
theorem a3b2_isNoetherian
    {k : Type u} [Field k] {X : Scheme.{u}} [IsNoetherian X]
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} (D : A3b2Deformation k X p I) :
    IsNoetherian D.M :=
  a3b2_isNoetherian_aux D

example
    {k : Type u} [Field k] {X : Scheme.{u}} [IsNoetherian X]
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} (D : A3b2Deformation k X p I) :
    IsNoetherian D.M :=
  a3b2_isNoetherian D

/-- The punctured family is scheme-theoretically dense in the family.
Source: Fulton, *Intersection Theory*, second edition, §5.1, p. 88 (`t` is a nonzerodivisor on
`A[t, I/t]`); Mathlib, `AlgebraicGeometry.IsSchemeTheoreticallyDominant`. -/
theorem a3b2_puncturedDense
    {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} (D : A3b2Deformation k X p I) :
    IsSchemeTheoreticallyDominant (pullback.fst D.toLine (a3b2_punctured k)) :=
  a3b2_puncturedDense_aux D

example
    {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} (D : A3b2Deformation k X p I) :
    IsSchemeTheoreticallyDominant (pullback.fst D.toLine (a3b2_punctured k)) :=
  a3b2_puncturedDense D

/-- The family of a closed subscheme, along the scheme-theoretic inverse image of the centre,
embeds as a closed subscheme of the family over both projections.
Source: Fulton, *Intersection Theory*, second edition, §5.2. -/
theorem a3b2_subvariety
    {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} (D : A3b2Deformation k X p I)
    (K : X.IdealSheafData)
    (DV : A3b2Deformation k K.subscheme (K.subschemeι ≫ p) (I.comap K.subschemeι)) :
    ∃ f : DV.M ⟶ D.M, IsClosedImmersion f ∧
      f ≫ D.toX = DV.toX ≫ K.subschemeι ∧ f ≫ D.toLine = DV.toLine :=
  a3b2_subvariety_aux D K DV

example
    {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} (D : A3b2Deformation k X p I)
    (K : X.IdealSheafData)
    (DV : A3b2Deformation k K.subscheme (K.subschemeι ≫ p) (I.comap K.subschemeι)) :
    ∃ f : DV.M ⟶ D.M, IsClosedImmersion f ∧
      f ≫ D.toX = DV.toX ≫ K.subschemeι ∧ f ≫ D.toLine = DV.toLine :=
  a3b2_subvariety D K DV

/-- Implication from Noetherianity of `X` to finiteness of the irreducible components of every
closed subscheme of the zero fibre.
Source: Fulton, *Intersection Theory*, second edition, §5.1, p. 88 (the zero fibre over an affine
open is `Spec gr_I A`, a finitely generated `A`-algebra); Hartshorne, *Algebraic Geometry*, I,
Proposition 1.5 (a Noetherian space has finitely many irreducible components). -/
theorem a3b2_zeroFibre_components_finite
    {k : Type u} [Field k] {X : Scheme.{u}} [IsNoetherian X]
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} (D : A3b2Deformation k X p I)
    (J : (a3b2_zeroFibre D).IdealSheafData) :
    (irreducibleComponents J.subscheme).Finite :=
  a3b2_zeroFibre_components_finite_aux D J

example
    {k : Type u} [Field k] {X : Scheme.{u}} [IsNoetherian X]
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} (D : A3b2Deformation k X p I)
    (J : (a3b2_zeroFibre D).IdealSheafData) :
    (irreducibleComponents J.subscheme).Finite :=
  a3b2_zeroFibre_components_finite D J

/-- Implication from local Noetherianity of `X` to finiteness of the length of the local ring of
every closed subscheme of the zero fibre at each generic point.
Source: Fulton, *Intersection Theory*, second edition, §§1.5 and 5.1; Stacks Project, Tag 02QS
and Lemma 10.60.5 (tag 00KH) (a Noetherian local ring of dimension zero is Artinian). -/
theorem a3b2_zeroFibre_length_finite
    {k : Type u} [Field k] {X : Scheme.{u}} [IsLocallyNoetherian X]
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} (D : A3b2Deformation k X p I)
    (J : (a3b2_zeroFibre D).IdealSheafData) :
    ∀ y ∈ genericPoints J.subscheme,
      Module.length (J.subscheme.presheaf.stalk y) (J.subscheme.presheaf.stalk y) ≠ ⊤ :=
  a3b2_zeroFibre_length_finite_aux D J

example
    {k : Type u} [Field k] {X : Scheme.{u}} [IsLocallyNoetherian X]
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} (D : A3b2Deformation k X p I)
    (J : (a3b2_zeroFibre D).IdealSheafData) :
    ∀ y ∈ genericPoints J.subscheme,
      Module.length (J.subscheme.presheaf.stalk y) (J.subscheme.presheaf.stalk y) ≠ ⊤ :=
  a3b2_zeroFibre_length_finite D J

/-- Implication from Noetherianity of `X`: specialization of a prime cycle is the fundamental
cycle of the normal cone of the scheme-theoretic inverse image of the centre in the subvariety,
transported along the zero fibres, with its exact generic lengths. Both cycles use the finiteness
statements `a3b2_zeroFibre_components_finite` and `a3b2_zeroFibre_length_finite`.
Source: Fulton, *Intersection Theory*, second edition, §5.2, `σ[V] = [C_{V ∩ X} V]`. -/
theorem a3b2_specializePrime_eq
    {k : Type u} [Field k] {X : Scheme.{u}} [IsNoetherian X]
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} (D : A3b2Deformation k X p I)
    (x : X)
    (DV : A3b2Deformation k (ccm3_primeIdeal X x).subscheme
      ((ccm3_primeIdeal X x).subschemeι ≫ p) (I.comap (ccm3_primeIdeal X x).subschemeι))
    (f : DV.M ⟶ D.M) (hX : f ≫ D.toX = DV.toX ≫ (ccm3_primeIdeal X x).subschemeι)
    (hL : f ≫ D.toLine = DV.toLine) :
    (∀ z : a3b2_zeroFibre DV,
      a3b2_specializePrime D x (a3b2_zeroFibre_components_finite D _)
          (a3b2_zeroFibre_length_finite D _) (a3b2_zeroFibreMap DV f hL z) =
        a3b2_idealCycle (⊥ : (a3b2_zeroFibre DV).IdealSheafData)
          (a3b2_zeroFibre_components_finite DV ⊥)
          (a3b2_zeroFibre_length_finite DV ⊥) z) ∧
      ∀ y : a3b2_zeroFibre D, y ∉ Set.range (a3b2_zeroFibreMap DV f hL) →
        a3b2_specializePrime D x (a3b2_zeroFibre_components_finite D _)
          (a3b2_zeroFibre_length_finite D _) y = 0 :=
  a3b2_specializePrime_eq_aux D x DV f hX hL

example
    {k : Type u} [Field k] {X : Scheme.{u}} [IsNoetherian X]
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} (D : A3b2Deformation k X p I)
    (x : X)
    (DV : A3b2Deformation k (ccm3_primeIdeal X x).subscheme
      ((ccm3_primeIdeal X x).subschemeι ≫ p) (I.comap (ccm3_primeIdeal X x).subschemeι))
    (f : DV.M ⟶ D.M) (hX : f ≫ D.toX = DV.toX ≫ (ccm3_primeIdeal X x).subschemeι)
    (hL : f ≫ D.toLine = DV.toLine) :
    (∀ z : a3b2_zeroFibre DV,
      a3b2_specializePrime D x (a3b2_zeroFibre_components_finite D _)
          (a3b2_zeroFibre_length_finite D _) (a3b2_zeroFibreMap DV f hL z) =
        a3b2_idealCycle (⊥ : (a3b2_zeroFibre DV).IdealSheafData)
          (a3b2_zeroFibre_components_finite DV ⊥)
          (a3b2_zeroFibre_length_finite DV ⊥) z) ∧
      ∀ y : a3b2_zeroFibre D, y ∉ Set.range (a3b2_zeroFibreMap DV f hL) →
        a3b2_specializePrime D x (a3b2_zeroFibre_components_finite D _)
          (a3b2_zeroFibre_length_finite D _) y = 0 :=
  a3b2_specializePrime_eq D x DV f hX hL

/-! ## Chain checks

Stage A3-B4 consumes the family, its punctured part, its fibre over one, flatness and density.
Stage A3-B3 consumes the closed family of a subvariety with its specialization formula, and the
zero fibre over a chart where the centre is cut out by a regular sequence. The examples below
derive these shapes from the statements above and the proved stage A3-B1 statements only. -/

/-- Chain check for A3-B4: one family carries all of its punctured, unit, flatness and density
properties.
Source: Fulton, *Intersection Theory*, second edition, §§5.1 and 19.2. -/
example (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) :
    ∃ D : A3b2Deformation k X p I, IsIso (a3b2_puncturedComparison D) ∧
      IsIso (a3b2_unitFibreMap D) ∧ Flat D.toLine ∧
      IsSchemeTheoreticallyDominant (pullback.fst D.toLine (a3b2_punctured k)) := by
  obtain ⟨D⟩ := a3b2_exists k X p I
  exact ⟨D, a3b2_punctured_isIso D, a3b2_unitFibre D, a3b2_flat D, a3b2_puncturedDense D⟩

/-- Chain check for A3-B3: over a Noetherian scheme, the closed family of the subvariety
`closure {x}` computes the specialization of `[closure {x}]` on the zero fibres, with both cycles
defined through the finiteness statements.
Source: Fulton, *Intersection Theory*, second edition, §§5.2 and 6.1. -/
example {k : Type u} [Field k] {X : Scheme.{u}} [IsNoetherian X]
    {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} (D : A3b2Deformation k X p I) (x : X)
    (DV : A3b2Deformation k (ccm3_primeIdeal X x).subscheme
      ((ccm3_primeIdeal X x).subschemeι ≫ p) (I.comap (ccm3_primeIdeal X x).subschemeι)) :
    ∃ (f : DV.M ⟶ D.M) (hL : f ≫ D.toLine = DV.toLine), IsClosedImmersion f ∧
      ∀ z : a3b2_zeroFibre DV,
        a3b2_specializePrime D x (a3b2_zeroFibre_components_finite D _)
            (a3b2_zeroFibre_length_finite D _) (a3b2_zeroFibreMap DV f hL z) =
          a3b2_idealCycle (⊥ : (a3b2_zeroFibre DV).IdealSheafData)
            (a3b2_zeroFibre_components_finite DV ⊥) (a3b2_zeroFibre_length_finite DV ⊥) z := by
  obtain ⟨f, hf, hX, hL⟩ := a3b2_subvariety D (ccm3_primeIdeal X x) DV
  exact ⟨f, hL, hf, (a3b2_specializePrime_eq D x DV f hX hL).1⟩

/-- Chain check for A3-B3: the specialization of `[closure {x}]` has a positive coefficient, its
exact generic length, at the image of each generic point of the zero fibre of the closed family.
No component of the normal cone is erased.
Source: Fulton, *Intersection Theory*, second edition, §§1.5 and 5.2. -/
example {k : Type u} [Field k] {X : Scheme.{u}} [IsNoetherian X]
    {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} (D : A3b2Deformation k X p I) (x : X)
    (DV : A3b2Deformation k (ccm3_primeIdeal X x).subscheme
      ((ccm3_primeIdeal X x).subschemeι ≫ p) (I.comap (ccm3_primeIdeal X x).subschemeι))
    (f : DV.M ⟶ D.M) (hX : f ≫ D.toX = DV.toX ≫ (ccm3_primeIdeal X x).subschemeι)
    (hL : f ≫ D.toLine = DV.toLine)
    (w : genericPoints (⊥ : (a3b2_zeroFibre DV).IdealSheafData).subscheme) :
    0 < a3b2_specializePrime D x (a3b2_zeroFibre_components_finite D _)
      (a3b2_zeroFibre_length_finite D _)
      (a3b2_zeroFibreMap DV f hL ((⊥ : (a3b2_zeroFibre DV).IdealSheafData).subschemeι w.1)) := by
  rw [(a3b2_specializePrime_eq D x DV f hX hL).1, a3b2_idealCycle_apply]
  exact_mod_cast a3b2_genericLength_pos _ _ w

/-- Chain check for A3-B3: over a Noetherian scheme the specialization of every rational cycle is
defined through the finiteness statements, as a finite sum over its support.
Source: Fulton, *Intersection Theory*, second edition, §5.2. -/
example {k : Type u} [Field k] {X : Scheme.{u}} [IsNoetherian X]
    {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} (D : A3b2Deformation k X p I) (c : AlgebraicCycle X ℚ) :
    AlgebraicCycle (a3b2_zeroFibre D) ℚ :=
  a3b2_specialize D (fun _ => a3b2_zeroFibre_components_finite D _)
    (fun _ => a3b2_zeroFibre_length_finite D _) c

/-- Chain check for A3-B4: over a Noetherian scheme, every nonempty closed subscheme of the total
space, such as the support of a cycle on the family, has a fundamental cycle with a positive
coefficient at the generic point of an irreducible component. Both finiteness arguments come from
the Noetherianity of the total space.
Source: Fulton, *Intersection Theory*, second edition, §§1.5 and 5.2. -/
example {k : Type u} [Field k] {X : Scheme.{u}} [IsNoetherian X]
    {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} (D : A3b2Deformation k X p I) (J : D.M.IdealSheafData)
    [Nonempty J.subscheme] :
    ∃ y : genericPoints J.subscheme,
      0 < (haveI := a3b2_isNoetherian D
        a3b2_idealCycle J (a3b2_components_finite_of_isNoetherian J)
          (a3b2_length_ne_top_of_isLocallyNoetherian J)) (J.subschemeι y.1) := by
  have := a3b2_isNoetherian D
  obtain ⟨y₀⟩ := ‹Nonempty J.subscheme›
  have hZ : IsIrreducible (irreducibleComponent y₀) := isIrreducible_irreducibleComponent
  have hy : hZ.genericPoint ∈ genericPoints J.subscheme := by
    change closure {hZ.genericPoint} ∈ irreducibleComponents J.subscheme
    rw [hZ.closure_genericPoint isClosed_irreducibleComponent]
    exact irreducibleComponent_mem_irreducibleComponents y₀
  refine ⟨⟨_, hy⟩, ?_⟩
  rw [a3b2_idealCycle_apply J _ _ ⟨_, hy⟩]
  exact_mod_cast a3b2_genericLength_pos J _ ⟨_, hy⟩

/-- Satisfiable instance of the finiteness arguments, not on the empty scheme: on `Spec k` the
whole scheme has a fundamental cycle with a positive coefficient at its point. The finiteness
arguments come from the proved Noetherian lemmas of the definitions file.
Source: Fulton, *Intersection Theory*, second edition, §1.5, the cycle `[X]` of a scheme. -/
example (k : Type u) [Field k] :
    ∃ y : (⊥ : (Spec (CommRingCat.of k)).IdealSheafData).subscheme,
      0 < a3b2_idealCycle (⊥ : (Spec (CommRingCat.of k)).IdealSheafData)
        (a3b2_components_finite_of_isNoetherian _) (a3b2_length_ne_top_of_isLocallyNoetherian _)
        ((⊥ : (Spec (CommRingCat.of k)).IdealSheafData).subschemeι y) := by
  set J := (⊥ : (Spec (CommRingCat.of k)).IdealSheafData)
  obtain ⟨y, -⟩ : IsLocalRing.closedPoint k ∈ Set.range J.subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_bot]
    exact Set.mem_univ _
  have hsub : Subsingleton J.subscheme :=
    ⟨fun a b => J.subschemeι.isEmbedding.injective (Subsingleton.elim _ _)⟩
  have hy : y ∈ genericPoints J.subscheme := by
    change closure {y} ∈ irreducibleComponents J.subscheme
    have : closure ({y} : Set J.subscheme) = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro z
      rw [Subsingleton.elim z y]
      exact subset_closure rfl
    rw [this]
    have : IrreducibleSpace J.subscheme :=
      { isPreirreducible_univ := Set.subsingleton_of_subsingleton.isPreirreducible
        toNonempty := Nonempty.intro y }
    rw [irreducibleComponents_eq_singleton]
    rfl
  refine ⟨y, ?_⟩
  rw [a3b2_idealCycle_apply J _ _ ⟨y, hy⟩]
  exact_mod_cast a3b2_genericLength_pos J _ ⟨y, hy⟩

/-- Chain check for A3-B3: over a chart where the centre is cut out by a regular sequence, the
zero fibre is the spectrum of a polynomial ring over the centre, the restricted normal bundle.
Source: Fulton, *Intersection Theory*, second edition, §§5.1 and 6.1, and Appendix B.7.1. -/
example {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} (D : A3b2Deformation k X p I) (U : X.affineOpens)
    (rs : List Γ(X, U.1)) (hreg : RingTheory.Sequence.IsRegular Γ(X, U.1) rs)
    (h : I.ideal U = Ideal.ofList rs) :
    Nonempty (((pullback.fst D.toLine (a3b2_point k 0)) ⁻¹ᵁ (D.toX ⁻¹ᵁ U.1)).toScheme ≅
      Spec (CommRingCat.of (MvPolynomial (Fin rs.length) (Γ(X, U.1) ⧸ Ideal.ofList rs)))) := by
  obtain ⟨e, -⟩ := a3b2_zeroFibre_cone D U
  obtain ⟨e', -⟩ := a3b1_regularSequence_normalBundle Γ(X, U.1) rs hreg
  rw [h] at e
  exact ⟨e ≪≫ Scheme.Spec.mapIso e'.toRingEquiv.toCommRingCatIso.op⟩

/-- Satisfiability of the binders of the localization statement: the unit ideal of `ℤ`
localized at `2`.
Source: Atiyah–Macdonald, *Introduction to Commutative Algebra*, Chapter 3. -/
example :
    letI : Algebra (a3cc3_deformationAlgebra (⊤ : Ideal ℤ))
        (a3cc3_deformationAlgebra ((⊤ : Ideal ℤ).map (algebraMap ℤ (Localization.Away (2 : ℤ))))) :=
      (a3b2_deformationMap (algebraMap ℤ (Localization.Away (2 : ℤ))) ⊤ _ le_rfl).toAlgebra
    IsLocalization.Away (algebraMap ℤ (a3cc3_deformationAlgebra (⊤ : Ideal ℤ)) 2)
      (a3cc3_deformationAlgebra ((⊤ : Ideal ℤ).map (algebraMap ℤ (Localization.Away (2 : ℤ))))) :=
  a3b2_localization ℤ ⊤ 2


end HodgeLean.Adapters
