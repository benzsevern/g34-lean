module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.MatchingSheaf

@[expose] public section

/-! # Reindexing matching coordinates

An equivalent chart index retains the same transition units and sections.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- Transition data with an equivalent chart index. -/
abbrev Cocycle.reindex {X : Scheme} (c : Cocycle X) {J : Type} (e : J ≃ c.I) :
    Cocycle X where
  I := J
  opens j := c.opens (e j)
  covers x := by
    obtain ⟨i, hi⟩ := c.covers x
    refine ⟨e.symm i, ?_⟩
    change x ∈ c.opens (e (e.symm i))
    rw [e.apply_symm_apply]
    exact hi
  value i j := c.value (e i) (e j)
  restrict i j := c.restrict (e i) (e j)
  identity i := c.identity (e i)
  cocycle i j k := c.cocycle (e i) (e j) (e k)

/-- Reindexing gives an equivalence of actual matching sections. -/
def Matching.reindexEquiv {X : Scheme} (c : Cocycle X) {J : Type}
    (e : J ≃ c.I) (V : X.Opens) : Matching c V ≃ Matching (c.reindex e) V where
  toFun s := ⟨fun j => s.value (e j), fun i j => s.compatible (e i) (e j)⟩
  invFun t := {
    value := Equiv.piCongrLeft (fun i => Γ(X, V ⊓ c.opens i)) e t.value
    compatible := by
      intro i j
      obtain ⟨i, rfl⟩ := e.surjective i
      obtain ⟨j, rfl⟩ := e.surjective j
      simpa using t.compatible i j }
  left_inv s := by
    apply Matching.ext
    intro i
    obtain ⟨j, rfl⟩ := e.surjective i
    simp
  right_inv t := by
    apply Matching.ext
    intro j
    simp

/-- Reindexing preserves the actual module sheaf of matching coordinates. -/
def Matching.reindexIso {X : Scheme} (c : Cocycle X) {J : Type} (e : J ≃ c.I) :
    Matching.sheaf c ≅ Matching.sheaf (c.reindex e) := by
  apply (SheafOfModules.fullyFaithfulForget _).preimageIso
  refine PresheafOfModules.isoMk (fun V => ?_) ?_
  · exact (show Matching c V.unop ≃ₗ[Γ(X, V.unop)] Matching (c.reindex e) V.unop from
      { toEquiv := Matching.reindexEquiv c e V.unop
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }).toModuleIso
  · intro V W f
    ext s j
    rfl

end HodgeLean.Foundations.Curves.Picard.LineBundles
