module

public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Mathlib.Analysis.Complex.Basic

/-! # Ordered finite fibre products of projective schemes -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeLean.Foundations.Library.Hilbert.FiniteFibreProduct

universe u

/-- A product cone of schemes over one base with a proper structure map. -/
structure Product {M : Scheme.{u}} {n : ℕ} {X : Fin n → Scheme.{u}}
    (f : ∀ i, X i ⟶ M) where
  /-- The cone, with its map to the base and its ordered projections. -/
  cone : WidePullbackCone f
  /-- The universal property over the base. -/
  isLimit : IsLimit cone
  /-- Properness of the map to the base. -/
  proper : IsProper cone.base

/-- The iterated fibre product of an ordered tuple of projective schemes over `M`.
The empty tuple gives the identity on `M`. The projections satisfy `cone.condition`.
Source: The Stacks Project (2026), Schemes §§26.16–26.17, Tags 01JM and 01JP, and Morphisms of
Schemes §§29.42 and 29.44, Tags 01W3, 01W4 and 01WC.
Consumer: W2 and then `G34PaperHmwcProofs.exists_resolvedHilbertWords_aux` in the proof
of Benjamin Severn, *Weil classes on abelian sixfolds and eightfolds of Weil type*,
v1.5, Lemma `lem:locus`, TeX lines 357 and 359. -/
def finiteFibreProduct {M : Scheme.{u}} :
    {n : ℕ} → {X : Fin n → Scheme.{u}} → (f : ∀ i, X i ⟶ M) →
      (∀ i, IsProjective (f i)) → Product f
  | 0, _, f, _ =>
    let cone : WidePullbackCone f :=
      WidePullbackCone.mk (𝟙 M) (fun i ↦ i.elim0) (fun i ↦ i.elim0)
    ⟨cone, WidePullbackCone.IsLimit.mk cone (fun t ↦ t.base)
      (fun t ↦ Category.comp_id t.base) (fun _ i ↦ i.elim0)
      (fun _ m hbase _ ↦ (Category.comp_id m).symm.trans hbase),
      inferInstanceAs (IsProper (𝟙 M))⟩
  | n + 1, X, f, hf => by
    let tail := finiteFibreProduct (fun i : Fin n ↦ f i.succ) (fun i ↦ hf i.succ)
    let front := pullback.fst (f 0) tail.cone.base
    let back := pullback.snd (f 0) tail.cone.base
    let slot : ∀ i, pullback (f 0) tail.cone.base ⟶ X i :=
      Fin.cases (motive := fun i ↦ pullback (f 0) tail.cone.base ⟶ X i)
        front (fun i ↦ back ≫ tail.cone.π i)
    let cone : WidePullbackCone f := WidePullbackCone.mk (back ≫ tail.cone.base) slot (by
      intro i
      cases i using Fin.cases with
      | zero => exact pullback.condition
      | succ i =>
        exact (Category.assoc _ _ _).trans (congrArg (back ≫ ·) (tail.cone.condition i)))
    letI : IsProjective (f 0) := hf 0
    letI : IsProper tail.cone.base := tail.proper
    refine ⟨cone, ?_, inferInstanceAs (IsProper (back ≫ tail.cone.base))⟩
    let liftTail (t : WidePullbackCone f) : t.pt ⟶ tail.cone.pt :=
      WidePullbackCone.IsLimit.lift tail.isLimit t.base (fun i ↦ t.π i.succ)
        (fun i ↦ t.condition i.succ)
    have liftTail_base (t : WidePullbackCone f) : liftTail t ≫ tail.cone.base = t.base :=
      WidePullbackCone.IsLimit.lift_base tail.isLimit _ _ _
    have liftTail_slot (t : WidePullbackCone f) (i : Fin n) :
        liftTail t ≫ tail.cone.π i = t.π i.succ :=
      WidePullbackCone.IsLimit.lift_π tail.isLimit _ _ _ i
    let lift (t : WidePullbackCone f) : t.pt ⟶ cone.pt :=
      pullback.lift (t.π 0) (liftTail t) ((t.condition 0).trans (liftTail_base t).symm)
    refine WidePullbackCone.IsLimit.mk cone lift ?_ ?_ ?_
    · intro t
      change lift t ≫ back ≫ tail.cone.base = t.base
      exact (pullback.lift_snd_assoc _ _ _ _).trans (liftTail_base t)
    · intro t i
      cases i using Fin.cases with
      | zero => exact pullback.lift_fst _ _ _
      | succ i =>
        change lift t ≫ back ≫ tail.cone.π i = t.π i.succ
        exact (pullback.lift_snd_assoc _ _ _ _).trans (liftTail_slot t i)
    · intro t m hbase hslot
      apply pullback.hom_ext
      · exact (hslot 0).trans (pullback.lift_fst _ _ _).symm
      · have h : m ≫ back = liftTail t :=
          WidePullbackCone.IsLimit.hom_ext tail.isLimit
            ((Category.assoc _ _ _).trans (hbase.trans (liftTail_base t).symm))
            (fun i ↦ (Category.assoc _ _ _).trans
              ((hslot i.succ).trans (liftTail_slot t i).symm))
        exact h.trans (pullback.lift_snd _ _ _).symm

/-- Complex points of the product over `m : Spec ℂ ⟶ M` are tuples of complex points over
`m`. The equations identify the forward map with the projections and recover every coordinate
of a tuple from its lift.
Source: The Stacks Project (2026), Schemes §26.17, Tag 01JP, applied to the source `Spec ℂ`.
Consumer: `G34PaperHmwcProofs.exists_resolvedHilbertWords_aux` in the proof of
Benjamin Severn, *Weil classes on abelian sixfolds and eightfolds of Weil type*,
v1.5, Lemma `lem:locus`, TeX lines 359 and 361. -/
theorem exists_complexPointsOverEquiv {M : Scheme.{0}} {n : ℕ} {X : Fin n → Scheme.{0}}
    {f : ∀ i, X i ⟶ M} (P : Product f) (m : Spec (CommRingCat.of ℂ) ⟶ M) :
    ∃ e : {z : Spec (CommRingCat.of ℂ) ⟶ P.cone.pt // z ≫ P.cone.base = m} ≃
        (∀ i, {z : Spec (CommRingCat.of ℂ) ⟶ X i // z ≫ f i = m}),
      (∀ z i, (e z i).val = z.val ≫ P.cone.π i) ∧
      (∀ zs i, (e.symm zs).val ≫ P.cone.π i = (zs i).val) := by
  let project (z : {z : Spec (CommRingCat.of ℂ) ⟶ P.cone.pt // z ≫ P.cone.base = m})
      (i : Fin n) : {p : Spec (CommRingCat.of ℂ) ⟶ X i // p ≫ f i = m} :=
    ⟨z.val ≫ P.cone.π i, (Category.assoc _ _ _).trans
      ((congrArg (z.val ≫ ·) (P.cone.condition i)).trans z.property)⟩
  let assemble (zs : ∀ i, {z : Spec (CommRingCat.of ℂ) ⟶ X i // z ≫ f i = m}) :
      {z : Spec (CommRingCat.of ℂ) ⟶ P.cone.pt // z ≫ P.cone.base = m} :=
    ⟨WidePullbackCone.IsLimit.lift P.isLimit m (fun i ↦ (zs i).val) (fun i ↦ (zs i).property),
      WidePullbackCone.IsLimit.lift_base P.isLimit _ _ _⟩
  have assemble_slot (zs) (i : Fin n) : (assemble zs).val ≫ P.cone.π i = (zs i).val :=
    WidePullbackCone.IsLimit.lift_π P.isLimit _ _ _ i
  let e : _ ≃ _ :=
    { toFun := project
      invFun := assemble
      left_inv := fun z ↦ Subtype.ext (WidePullbackCone.IsLimit.hom_ext P.isLimit
        ((assemble (project z)).property.trans z.property.symm) (assemble_slot (project z)))
      right_inv := fun zs ↦ funext (fun i ↦ Subtype.ext (assemble_slot zs i)) }
  exact ⟨e, fun _ _ ↦ rfl, assemble_slot⟩

#print axioms finiteFibreProduct
#print axioms exists_complexPointsOverEquiv

end HodgeLean.Foundations.Library.Hilbert.FiniteFibreProduct
