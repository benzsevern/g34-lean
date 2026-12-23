module

public import HodgeConjecture.Mathlib.Algebra.Homology.LiftToInjective
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy

@[expose] public section

/-! Uniqueness up to homotopy of augmentation-preserving injective comparisons. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory HomologicalComplex
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

attribute [local instance] HasDerivedCategory.standard

/-- Maps into a termwise injective nonnegative complex are homotopic when they
agree after a quasi-isomorphism. -/
def injectiveComparisonHomotopy {C : Type*} [Category* C] [Abelian C]
    {A K I : CochainComplex C ℕ} (a : A ⟶ K) [QuasiIso a]
    (f g : K ⟶ I) (hI : ∀ n, Injective (I.X n)) (h : a ≫ f = a ≫ g) :
    Homotopy f g := by
  letI : ∀ n, Injective (I.X n) := hI
  let e := ComplexShape.embeddingUpNat
  let q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  let a' := extendMap a e
  let f' := extendMap f e
  let g' := extendMap g e
  have he : a' ≫ f' = a' ≫ g' := by
    change (e.extendFunctor C).map a ≫ (e.extendFunctor C).map f =
      (e.extendFunctor C).map a ≫ (e.extendFunctor C).map g
    rw [← Functor.map_comp, ← Functor.map_comp, h]
  have hq : q.map f' = q.map g' := by
    apply (CochainComplex.IsKInjective.Qh_map_bijective
      (q.obj (K.extend e)) (I.extend e)).injective
    have hi : IsIso (DerivedCategory.Q.map a') := inferInstance
    have hd : DerivedCategory.Q.map f' = DerivedCategory.Q.map g' := by
      apply (cancel_epi (DerivedCategory.Q.map a')).mp
      rw [← Functor.map_comp, ← Functor.map_comp, he]
    apply (cancel_mono ((DerivedCategory.quotientCompQhIso C).hom.app (I.extend e))).mp
    change DerivedCategory.Qh.map ((HomotopyCategory.quotient C _).map f') ≫ _ =
      DerivedCategory.Qh.map ((HomotopyCategory.quotient C _).map g') ≫ _
    rw [DerivedCategory.quotientCompQhIso_hom_naturality,
      DerivedCategory.quotientCompQhIso_hom_naturality, hd]
  exact Homotopy.ofExtend (HomotopyCategory.homotopyOfEq _ _ hq)

#print axioms injectiveComparisonHomotopy
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
