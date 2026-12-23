module

public import HodgeConjecture.Mathlib.Algebra.Homology.StupidTruncation
public import Mathlib.Algebra.Homology.Factorizations.CM5a

@[expose] public section

noncomputable section
open CategoryTheory HomologicalComplex
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- Every nonnegative complex in an abelian category with enough injectives maps by a
quasi-isomorphism to a nonnegative complex of injective objects. -/
theorem exists_nonnegative_injective_resolution {C : Type*} [Category* C]
    [Abelian C] [EnoughInjectives C] (K : CochainComplex C ℕ) :
    ∃ (J : CochainComplex C ℕ) (f : K ⟶ J), QuasiIso f ∧ ∀ n, Injective (J.X n) := by
  let e : (ComplexShape.up ℕ).Embedding (ComplexShape.up ℤ) :=
    ComplexShape.embeddingUpIntGE 0
  letI : e.IsRelIff := inferInstanceAs (ComplexShape.embeddingUpIntGE (0 : ℤ)).IsRelIff
  letI : e.IsTruncGE := inferInstanceAs (ComplexShape.embeddingUpIntGE (0 : ℤ)).IsTruncGE
  haveI : CochainComplex.IsStrictlyGE (K.extend e) 0 := by
    change (K.extend e).IsStrictlySupported e
    infer_instance
  obtain ⟨L, i, hi, hJ, hL⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (K.extend e) 0
  letI := hi
  letI : L.IsStrictlySupported e := hL
  let J := L.restriction e
  let g : K.extend e ⟶ J.extend e :=
    i ≫ (asIso (HomologicalComplex.stupidTruncInclusion L e)).inv
  haveI : QuasiIso g := by
    dsimp [g]
    infer_instance
  let f : K ⟶ J := (e.extendFunctor C).preimage g
  have hf : QuasiIso f := by
    apply (quasiIso_extendMap_iff f e).mp
    change QuasiIso ((e.extendFunctor C).map ((e.extendFunctor C).preimage g))
    rw [Functor.map_preimage]
    infer_instance
  exact ⟨J, f, hf, fun n => hJ (e.f n)⟩

end HodgeLean.Foundations.Motives
