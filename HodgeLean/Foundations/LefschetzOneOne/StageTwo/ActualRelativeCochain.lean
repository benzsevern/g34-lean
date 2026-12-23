module

public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The actual degreewise singular-chain short complex of a topological pair.
Source: HodgeConjecture relativeChainShortComplex. -/
abbrev relativeChainDegreeShortComplex (R : Type) [CommRing R] (X : TopPair) (n : ℕ) :=
  (relativeChainShortComplex R X).map
    (HomologicalComplex.eval (ModuleCat R) (ComplexShape.down ℕ) n)

/-- The actual degreewise relative-chain sequence is short exact.
Source: HodgeConjecture relativeChainShortComplex_shortExact. -/
theorem relativeChainDegreeShortComplex_shortExact (R : Type) [CommRing R]
    (X : TopPair) (n : ℕ) : (relativeChainDegreeShortComplex R X n).ShortExact :=
  ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp
    (relativeChainShortComplex_shortExact R X)) n

/-- An actual ambient cochain vanishing on subspace chains descends to the relative chain quotient.
Source: Bredon, Sheaf Theory, III.1; Mathlib ShortComplex.Exact.desc. -/
def relativeCochainOfAmbient (R : Type) [CommRing R] (X : TopPair) (n : ℕ)
    (b : Module.Dual R (((chainPairFunctor R).obj X).right.X n))
    (hb : b.comp (((chainPairFunctor R).obj X).hom.f n).hom = 0) :
    Module.Dual R (((relativeChainFunctor R).obj X).X n) := by
  let S := relativeChainDegreeShortComplex R X n
  have hS := relativeChainDegreeShortComplex_shortExact R X n
  haveI : Epi S.g := hS.epi_g
  have hk : S.f ≫ ModuleCat.ofHom b = 0 := by
    apply ModuleCat.hom_ext
    exact hb
  exact (hS.exact.desc (ModuleCat.ofHom b) hk).hom

/-- The descended relative cochain retains the original ambient cochain on every projected chain.
Source: Mathlib ShortComplex.Exact.g_desc. -/
theorem relativeCochainOfAmbient_projection (R : Type) [CommRing R] (X : TopPair) (n : ℕ)
    (b : Module.Dual R (((chainPairFunctor R).obj X).right.X n))
    (hb : b.comp (((chainPairFunctor R).obj X).hom.f n).hom = 0) :
    (relativeCochainOfAmbient R X n b hb).comp ((relativeChainProjection R X).f n).hom = b := by
  let S := relativeChainDegreeShortComplex R X n
  have hS := relativeChainDegreeShortComplex_shortExact R X n
  haveI : Epi S.g := hS.epi_g
  have hk : S.f ≫ ModuleCat.ofHom b = 0 := by
    apply ModuleCat.hom_ext
    exact hb
  exact congrArg ModuleCat.Hom.hom (hS.exact.g_desc (ModuleCat.ofHom b) hk)

/-- Descent of an actual ambient cocycle remains a cocycle in the relative complex.
Source: Bredon, Sheaf Theory, III.1; naturality of relativeChainProjection. -/
theorem relativeCochainOfAmbient_cocycle (R : Type) [CommRing R] (X : TopPair) (n m : ℕ)
    (b : Module.Dual R (((chainPairFunctor R).obj X).right.X n))
    (hb : b.comp (((chainPairFunctor R).obj X).hom.f n).hom = 0)
    (hd : b.comp (((chainPairFunctor R).obj X).right.d m n).hom = 0) :
    (relativeCochainOfAmbient R X n b hb).comp
      (((relativeChainFunctor R).obj X).d m n).hom = 0 := by
  let q := relativeChainProjection R X
  have hS := relativeChainDegreeShortComplex_shortExact R X m
  haveI : Epi (q.f m) := hS.epi_g
  have hr : q.f n ≫ ModuleCat.ofHom (relativeCochainOfAmbient R X n b hb) =
      ModuleCat.ofHom b := by
    apply ModuleCat.hom_ext
    exact relativeCochainOfAmbient_projection R X n b hb
  have he : ((relativeChainFunctor R).obj X).d m n ≫
      ModuleCat.ofHom (relativeCochainOfAmbient R X n b hb) = 0 := by
    apply (cancel_epi (q.f m)).mp
    rw [← Category.assoc, q.comm m n, Category.assoc, hr, comp_zero]
    apply ModuleCat.hom_ext
    exact hd
  exact congrArg ModuleCat.Hom.hom he

#print axioms relativeCochainOfAmbient_cocycle
#print axioms relativeCochainOfAmbient_projection
#print axioms relativeChainDegreeShortComplex_shortExact
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
