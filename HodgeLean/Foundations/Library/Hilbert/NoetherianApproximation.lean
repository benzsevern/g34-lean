module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.FixedHilbertFamilyDefs
public import HodgeLean.Foundations.Library.Hilbert.ProjectiveEmbeddedDescent

/-! # Noetherian approximation of flat embedded families in `ℙⁿ` (library unit)

PAPER: weil-qsqrt3-v1.5.tex l.357 (relative Hilbert schemes, citing Voisin II §3.3.2 pp.90-94).
Paper silent; standard source EGA IV₃ (Publ. IHÉS 28, 1966) §8 (Thm 8.8.2: finitely
presented closed subschemes descend to a finitely generated subalgebra) and §11.2 (Cor. 11.2.6.1:
flatness descends), and Stacks Project Tags 01ZM and 04AI, citation not checked against the text.

* `embeddedFlat_noetherianApproximation`: a flat, finitely presented closed subscheme of `ℙⁿ_T`
  over an affine base `T` is pulled back from a flat, finitely presented closed subscheme of
  `ℙⁿ_{T₀}` over an affine locally Noetherian base `T₀`. It composes the finite-stage descent
  `projectiveFlattening_exists_finiteType_embeddedModel` with the flat refinement
  `projectiveFlattening_exists_flat_refinement`; nothing is restated.
* `hasGeometricHilbertPolynomial_comap`: the geometric Hilbert polynomial is stable under base
  change of the parameter scheme.
* `isOpen_connectedComponent_of_noetherianSpace`: connected components of a Noetherian space are
  open (used to restrict a family over a Noetherian base to the components a map meets).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

/-- In a Noetherian topological space every connected component is open: its complement is the
finite union of the irreducible components that miss it. Source: Stacks Project (2026), §5.9 (a
Noetherian space has finitely many irreducible components) and §5.7 (connected components are unions
of irreducible components), citation not checked against the text. -/
theorem isOpen_connectedComponent_of_noetherianSpace {α : Type*} [TopologicalSpace α]
    [TopologicalSpace.NoetherianSpace α] (x : α) : IsOpen (connectedComponent x) := by
  let S : Set (Set α) := {Z | Z ∈ irreducibleComponents α ∧ Z ⊆ (connectedComponent x)ᶜ}
  have hS : S.Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset fun Z hZ => hZ.1
  have hcompl : (connectedComponent x)ᶜ = ⋃ Z ∈ S, Z := by
    ext y
    rw [Set.mem_iUnion₂]
    constructor
    · intro hy
      refine ⟨irreducibleComponent y,
        ⟨irreducibleComponent_mem_irreducibleComponents y, ?_⟩, mem_irreducibleComponent⟩
      have h1 : irreducibleComponent y ⊆ connectedComponent y :=
        isIrreducible_irreducibleComponent.isConnected.isPreconnected.subset_connectedComponent
          mem_irreducibleComponent
      intro z hz hzx
      apply hy
      have hy' : connectedComponent y = connectedComponent z := connectedComponent_eq (h1 hz)
      have hx' : connectedComponent x = connectedComponent z := connectedComponent_eq hzx
      rw [hx', ← hy']
      exact mem_connectedComponent
    · rintro ⟨Z, hZ, hyZ⟩
      exact hZ.2 hyZ
  rw [← isClosed_compl_iff, hcompl]
  exact hS.isClosed_biUnion fun Z hZ => isClosed_of_mem_irreducibleComponents Z hZ.1

#print axioms isOpen_connectedComponent_of_noetherianSpace

/-- The geometric Hilbert polynomial is stable under base change of the parameter scheme: every
geometric point of `T'` gives one of `T` by composition.
Source: Stacks Project (2026), Tag 0CZX (Hilbert functor), and Mathlib,
`Scheme.IdealSheafData.comap_comp`, citation not checked against the text. -/
theorem hasGeometricHilbertPolynomial_comap {X T T' : Over (Spec ↧ℂ)}
    {twist : ℕ → X.left.Modules} {P : Polynomial ℚ} {I : (Product X T).IdealSheafData}
    (g : T' ⟶ T) (h : HasGeometricHilbertPolynomial X T twist P I) :
    HasGeometricHilbertPolynomial X T' twist P (I.comap (productMap X g)) := by
  intro K _ _ s t
  have hfiber := HodgeLean.Foundations.Curves.Picard.Families.ideal_pullback_comp X t g I
  have htest := h K s (t ≫ g)
  dsimp only at htest ⊢
  rw [hfiber] at htest
  exact htest

#print axioms hasGeometricHilbertPolynomial_comap

/-- Noetherian approximation of a flat finitely presented closed subscheme of `ℙⁿ_T`, `T`
affine: it is the pullback, along a map `T ⟶ T₀` over `ℂ`, of a flat finitely presented closed
subscheme of `ℙⁿ_{T₀}` with `T₀` affine and locally Noetherian.
Source: EGA IV₃ (Publ. IHÉS 28, 1966), Thm 8.8.2 and Cor. 11.2.6.1, and Stacks Project (2026),
Lemmas 32.10.1 (Tag 01ZM) and 32.8.7 (Tag 04AI), citation not checked against the text. -/
theorem embeddedFlat_noetherianApproximation (n : ℕ)
    (T : Over (Spec ↧ℂ)) [IsAffine T.left]
    (J : (Product (degreeProjectiveSpace n) T).IdealSheafData)
    (hflat : Flat (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T.hom))
    (hfp : LocallyOfFinitePresentation
      (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T.hom))
    (hqc : QuasiCompact (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T.hom))
    (hqs : QuasiSeparated (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T.hom)) :
    ∃ (T₀ : Over (Spec ↧ℂ)) (_ : IsAffine T₀.left) (_ : IsLocallyNoetherian T₀.left)
      (f : T ⟶ T₀) (J₀ : (Product (degreeProjectiveSpace n) T₀).IdealSheafData),
      Flat (J₀.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T₀.hom) ∧
        LocallyOfFinitePresentation
          (J₀.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T₀.hom) ∧
        J₀.comap (productMap (degreeProjectiveSpace n) f) = J := by
  obtain ⟨S, aS, nS, g, I, _, hIfp, hIJ⟩ :=
    projectiveFlattening_exists_finiteType_embeddedModel n T J hfp hqc hqs
  let _ := aS
  let _ := nS
  have hflatI : Flat ((I.comap (productMap (degreeProjectiveSpace n) g)).subschemeι ≫
      pullback.snd (degreeProjectiveSpace n).hom T.hom) := by
    rw [hIJ]
    exact hflat
  obtain ⟨S', aS', nS', f, h, hfh, _, hflat'⟩ :=
    projectiveFlattening_exists_flat_refinement n g I hIfp hflatI
  have square :=
    HodgeLean.Foundations.Curves.Picard.Families.ideal_parameter_square
      (degreeProjectiveSpace n) h I
  refine ⟨S', aS', nS', f, I.comap (productMap (degreeProjectiveSpace n) h), hflat',
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) square hIfp, ?_⟩
  rw [← HodgeLean.Foundations.Curves.Picard.Families.ideal_pullback_comp, hfh, hIJ]

#print axioms embeddedFlat_noetherianApproximation

end HodgeLean.Foundations.Library.Hilbert
