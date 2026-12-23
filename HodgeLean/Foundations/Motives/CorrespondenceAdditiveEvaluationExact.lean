module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The free additive diagram at an object preserves monomorphisms. -/
theorem additiveEvaluationLeftAdjoint_preservesMonomorphisms
    (C : Type) [SmallCategory C] (c : C) :
    (evaluationLeftAdjoint AddCommGrpCat.{0} c).PreservesMonomorphisms := by
  constructor
  intro A B f hf
  haveI : ∀ t, Mono (((evaluationLeftAdjoint AddCommGrpCat.{0} c).map f).app t) := by
    intro t
    let φ : (Discrete.functor (fun _ : c ⟶ t => A)) ⟶
        (Discrete.functor (fun _ : c ⟶ t => B)) :=
      Discrete.natTrans (fun _ => f)
    haveI : ∀ j, Mono (φ.app j) := by
      intro j
      change Mono f
      infer_instance
    haveI : Mono φ := NatTrans.mono_of_mono_app φ
    apply colim.map_mono' φ (coproductIsCoproduct _) (coproductIsCoproduct _)
    intro j
    simp only [evaluationLeftAdjoint_map_app, φ, Discrete.natTrans_app]
    simp
  exact NatTrans.mono_of_mono_app _

end HodgeLean.Foundations.Motives
