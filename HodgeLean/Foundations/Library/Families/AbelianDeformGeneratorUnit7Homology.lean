module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7HomologyProofs

/-! # Homology of the coefficient functor

Degree-`n` homology of the coefficient functor of the Unit 7 transport split (S3), kept
apart from the steps of that split.
-/

public section

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGenerator

open AbelianDeformUnpolarized.AbelianDeformTangentCoordinates (coefficientFunctor)

universe u

/-- Over a field, tensoring with a coefficient module and restricting scalars commutes with cochain
homology. The comparison is pinned on pure tensors of cycles, and is natural in cochain maps and in
coefficient maps. Source: Weibel, *An Introduction to Homological Algebra* (1994), §3.6 (Künneth
formula over a field, citation not checked against the text). Mathlib v4.36.0 route: flat
`tensorRight` preserves finite limits (`RingTheory/Flat/CategoryTheory.lean`), `restrictScalars`
preserves finite limits (`Algebra/Category/ModuleCat/ChangeOfRingsExact.lean`),
`preservesHomology_of_preservesEpis_and_kernels` (`CategoryTheory/Abelian/Exact.lean`),
`ShortComplex.mapHomologyIso` and `mapHomologyIso_hom_naturality`
(`Algebra/Homology/ShortComplex/PreservesHomology.lean`). -/
theorem exists_homology_coefficientFunctor_equiv
    {k S : Type u} [Field k] [CommRing S] (ρ : S →+* k) (T : ModuleCat.{u} k) (n : ℕ) :
    let E := (coefficientFunctor ρ T).mapHomologicalComplex (ComplexShape.up ℕ)
    ∃ e : ∀ C : CochainComplex (ModuleCat.{u} k) ℕ, (E.obj C).homology n ≃+ (C.homology n ⊗[k] T),
      (∀ (C : CochainComplex (ModuleCat.{u} k) ℕ) (w : (E.obj C).cycles n) (z : C.cycles n) (t : T),
        ((E.obj C).iCycles n).hom w =
            (show ((E.obj C).X n : Type u) from (C.iCycles n).hom z ⊗ₜ[k] t) →
          e C (((E.obj C).homologyπ n).hom w) = (C.homologyπ n).hom z ⊗ₜ[k] t) ∧
      (∀ (C C' : CochainComplex (ModuleCat.{u} k) ℕ) (f : C ⟶ C') (x : (E.obj C).homology n),
        e C' ((HomologicalComplex.homologyMap (E.map f) n).hom x) =
          (HomologicalComplex.homologyMap f n).hom.rTensor T (e C x)) ∧
      ∀ (D : T ⟶ T) (C : CochainComplex (ModuleCat.{u} k) ℕ) (x : (E.obj C).homology n),
        e C ((HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex
          (Functor.whiskerRight ((MonoidalCategory.tensoringRight (ModuleCat.{u} k)).map D)
            (ModuleCat.restrictScalars ρ)) (ComplexShape.up ℕ)).app C) n).hom x) =
          D.hom.lTensor _ (e C x) :=
  exists_homology_coefficientFunctor_equiv_aux ρ T n

#print axioms exists_homology_coefficientFunctor_equiv

end HodgeLean.Foundations.Library.Families.AbelianDeformGenerator
