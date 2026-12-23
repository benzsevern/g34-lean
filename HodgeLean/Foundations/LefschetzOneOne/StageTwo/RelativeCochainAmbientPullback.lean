module

public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.RelativeHomotopyInvariance

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Pullback of an actual relative cochain retains its ambient representative under the actual map of pairs.
Source: Bredon, Sheaf Theory, III.1; TopPair.Homotopy.relativeChainProjection_naturality. -/
theorem relativeCochain_ambient_pullback (R : Type) [CommRing R]
    {P Q : TopPair} (f : P ⟶ Q) (n : ℕ)
    (c : Module.Dual R (((relativeChainFunctor R).obj Q).X n)) :
    (c.comp (((relativeChainFunctor R).map f).f n).hom).comp
      ((relativeChainProjection R P).f n).hom =
    (c.comp ((relativeChainProjection R Q).f n).hom).comp
      (((chainPairFunctor R).map f).right.f n).hom := by
  apply LinearMap.ext
  intro x
  exact congrArg c (ConcreteCategory.congr_hom
    (congrArg (fun g => g.f n)
      (TopPair.Homotopy.relativeChainProjection_naturality (R := R) f)) x)

/-- An actual ambient differential representing a relative cochain remains that representative after arbitrary pair pullback.
Source: Bredon, Sheaf Theory, III.1; naturality of the singular chain differential. -/
theorem relativeCochain_differential_pullback (R : Type) [CommRing R]
    {P Q : TopPair} (f : P ⟶ Q) (n m : ℕ)
    (b : Module.Dual R (((chainPairFunctor R).obj Q).right.X n))
    (c : Module.Dual R (((relativeChainFunctor R).obj Q).X m))
    (hd : b.comp (((chainPairFunctor R).obj Q).right.d m n).hom =
      c.comp ((relativeChainProjection R Q).f m).hom) :
    (b.comp (((chainPairFunctor R).map f).right.f n).hom).comp
      (((chainPairFunctor R).obj P).right.d m n).hom =
    (c.comp (((relativeChainFunctor R).map f).f m).hom).comp
      ((relativeChainProjection R P).f m).hom := by
  rw [relativeCochain_ambient_pullback, ← hd]
  apply LinearMap.ext
  intro x
  exact (congrArg b (ConcreteCategory.congr_hom
    (((chainPairFunctor R).map f).right.comm m n) x)).symm

/-- Restriction of an ambient cochain to subspace chains commutes with actual pair pullback.
Source: Bredon, Sheaf Theory, III.1; the commuting square of chainPairFunctor. -/
theorem ambientCochain_restriction_pullback (R : Type) [CommRing R]
    {P Q : TopPair} (f : P ⟶ Q) (n : ℕ)
    (b : Module.Dual R (((chainPairFunctor R).obj Q).right.X n)) :
    (b.comp (((chainPairFunctor R).map f).right.f n).hom).comp
      (((chainPairFunctor R).obj P).hom.f n).hom =
    (b.comp (((chainPairFunctor R).obj Q).hom.f n).hom).comp
      (((chainPairFunctor R).map f).left.f n).hom := by
  apply LinearMap.ext
  intro x
  exact (congrArg b (ConcreteCategory.congr_hom
    (congrArg (fun g => g.f n) ((chainPairFunctor R).map f).w) x)).symm

#print axioms ambientCochain_restriction_pullback
#print axioms relativeCochain_differential_pullback
#print axioms relativeCochain_ambient_pullback
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
