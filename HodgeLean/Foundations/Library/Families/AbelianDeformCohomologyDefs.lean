module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.Algebra.DirectSum.Module
public import HodgeLean.Foundations.Library.Families.AbelianDeformMorphismDefs
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-! The structure sheaf Čech complex with geometric pullbacks and cup representatives. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct DirectSum MonoidalCategory CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.AbelianDeformCohomology

open Stacks.CategoryTheory.CechComplex (inter inter_eq_iInf)
open CategoryTheory.CartesianMonoidalCategory (fst snd lift)

universe u

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)
local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom
local notation "sectionRes" => Scheme.TwoAffineOpenCover.restrictAlgHom

/-- Sections of the structure sheaf as a presheaf of base-field modules.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
def structureSections (X : Over B) : X.left.Opensᵒᵖ ⥤ ModuleCat.{u} k where
  obj U :=
    letI := sectionAlg X.hom U.unop
    ModuleCat.of k Γ(X.left, U.unop)
  map {U V} e :=
    letI := sectionAlg X.hom U.unop
    letI := sectionAlg X.hom V.unop
    ModuleCat.ofHom (sectionRes X.hom (leOfHom e.unop)).toLinearMap
  map_id U := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change (X.left.presheaf.map (𝟙 U)).hom x = x
    simp only [X.left.presheaf.map_id, CommRingCat.id_apply]
  map_comp e f := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change (X.left.presheaf.map (e ≫ f)).hom x =
      (X.left.presheaf.map f).hom ((X.left.presheaf.map e).hom x)
    simp only [X.left.presheaf.map_comp, CommRingCat.comp_apply]

/-- The same all-tuples Čech model as the derivation complex in Unit 2,
with structure sheaf coefficients.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
noncomputable abbrev structureCech (X : Over B) (K : X.left.OrderedAffineCover) :=
  (cechComplexFunctor K.U).obj (structureSections X)

/-- A cochain map for a base-preserving morphism, with its component specified
on every intersection by pullback on sections. The chart assignment can repeat indices.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
structure CechPullback {X Y : Over B} (f : Y ⟶ X)
    (K : X.left.OrderedAffineCover) (L : Y.left.OrderedAffineCover) where
  chart : L.ι → K.ι
  mapsTo (i : L.ι) : L.U i ≤ f.left ⁻¹ᵁ K.U (chart i)
  tupleMapsTo (n : ℕ) (s : Fin (n + 1) → L.ι) :
    inter L.U s ≤ f.left ⁻¹ᵁ inter K.U (chart ∘ s)
  cochain : structureCech X K ⟶ structureCech Y L
  component_apply (n : ℕ) (s : Fin (n + 1) → L.ι) (z : (structureCech X K).X n) :
    (cechπ L.U (structureSections Y) n s).hom ((cochain.f n).hom z) =
      (f.left.appLE (inter K.U (chart ∘ s)) (inter L.U s) (tupleMapsTo n s)).hom
        ((cechπ K.U (structureSections X) n (chart ∘ s)).hom z)

/-- The map induced by the specified pullback of Čech cochains.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
noncomputable abbrev CechPullback.onH {X Y : Over B} {f : Y ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    (F : CechPullback f K L) (n : ℕ) :
    (structureCech X K).homology n →ₗ[k] (structureCech Y L).homology n :=
  (HomologicalComplex.homologyMap (K := structureCech X K) (L := structureCech Y L)
    F.cochain n).hom

variable {X : Over B} {K : X.left.OrderedAffineCover}

local notation "front[" a "," b "]" =>
  Fin.castLE (Nat.succ_le_succ (Nat.le_add_right a b))
local notation "back[" a "," b "]" =>
  fun i : Fin (b + 1) => Fin.cast (Eq.symm (Nat.add_assoc a b 1)) (Fin.natAdd a i)

/-- The product of the restrictions from the front and back faces of a tuple.
The two faces share vertex `a`.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
noncomputable def cupComponent {X : Over B} {K : X.left.OrderedAffineCover}
    {a b : ℕ} (s : Fin (a + b + 1) → K.ι)
    (x : Γ(X.left, inter K.U (s ∘ front[a, b])))
    (y : Γ(X.left, inter K.U (s ∘ back[a, b]))) :
    Γ(X.left, inter K.U s) :=
  have inter_le_subtuple {n : ℕ} (r : Fin n → Fin (a + b + 1)) :
      inter K.U s ≤ inter K.U (s ∘ r) := by
    rw [inter_eq_iInf, inter_eq_iInf]
    exact le_iInf (fun i => iInf_le (fun j => K.U (s j)) (r i))
  let hFront : inter K.U s ≤ inter K.U (s ∘ front[a, b]) :=
    inter_le_subtuple front[a, b]
  let hBack : inter K.U s ≤ inter K.U (s ∘ back[a, b]) :=
    inter_le_subtuple back[a, b]
  (X.left.presheaf.map (homOfLE hFront).op).hom x *
    (X.left.presheaf.map (homOfLE hBack).op).hom y

/-- Bilinear cup products with their values specified on cocycle representatives.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
structure CechCup (X : Over B) (K : X.left.OrderedAffineCover) where
  cup : ∀ a b, (structureCech X K).homology a →ₗ[k]
    (structureCech X K).homology b →ₗ[k] (structureCech X K).homology (a + b)
  represents : ∀ {a b} (x : (structureCech X K).cycles a)
    (y : (structureCech X K).cycles b),
    let C := structureCech X K
    let P := structureSections X
    ∃ z : C.cycles (a + b),
      (∀ s : Fin (a + b + 1) → K.ι,
        (cechπ K.U P (a + b) s).hom ((C.iCycles (a + b)).hom z) =
          cupComponent (X := X) (K := K) (a := a) (b := b) s
            ((cechπ K.U P a (s ∘ front[a, b])).hom ((C.iCycles a).hom x))
            ((cechπ K.U P b (s ∘ back[a, b])).hom ((C.iCycles b).hom y))) ∧
      (C.homologyπ (a + b)).hom z = cup a b ((C.homologyπ a).hom x) ((C.homologyπ b).hom y)

/-- The external cup comparison for the self-product, with the order of the
projection factors fixed by the image of each pure tensor.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
structure CechKunneth (X : Over B) (K : X.left.OrderedAffineCover)
    (P : (X ⊗ X).left.OrderedAffineCover) where
  first : CechPullback (fst X X) K P
  second : CechPullback (snd X X) K P
  baseCup : CechCup X K
  productCup : CechCup (X ⊗ X) P
  equiv : ∀ n : ℕ,
    (⨁ ij : {p : ℕ × ℕ // p.1 + p.2 = n},
      (structureCech X K).homology ij.val.1 ⊗[k] (structureCech X K).homology ij.val.2)
      ≃ₗ[k] (structureCech (X ⊗ X) P).homology n
  on_tensor : ∀ (n) (ij : {p : ℕ × ℕ // p.1 + p.2 = n})
    (x : (structureCech X K).homology ij.val.1) (y : (structureCech X K).homology ij.val.2),
    equiv n (DirectSum.lof k _ _ ij (x ⊗ₜ[k] y)) =
      (ij.property ▸ productCup.cup ij.val.1 ij.val.2 (first.onH ij.val.1 x)
        (second.onH ij.val.2 y))

/-- The map whose restriction to each bidegree is the external cup of the two
projection pullbacks, in that order.
Source: The Stacks Project (2026), Lemma 33.29.1, Tag 0BED (checked against source). -/
noncomputable def structureCechOrderedExternalCup (X : Over B) (K : X.left.OrderedAffineCover)
    (P : (X ⊗ X).left.OrderedAffineCover) (first : CechPullback (fst X X) K P)
    (second : CechPullback (snd X X) K P) (productCup : CechCup (X ⊗ X) P) (n : ℕ) :
    (⨁ ij : {p : ℕ × ℕ // p.1 + p.2 = n},
      (structureCech X K).homology ij.val.1 ⊗[k] (structureCech X K).homology ij.val.2)
      →ₗ[k] (structureCech (X ⊗ X) P).homology n :=
  DirectSum.toModule k _ _ fun ij => by
    rcases ij with ⟨⟨a, b⟩, h⟩
    change a + b = n at h
    subst n
    exact (TensorProduct.lift (productCup.cup a b)).comp
      (TensorProduct.map (first.onH a) (second.onH b))

/-- On a pure tensor the ordered external cup evaluates by the two specified projections.
Source: The Stacks Project (2026), Lemma 33.29.1, Tag 0BED (checked against source). -/
theorem structureCechOrderedExternalCup_on_tensor (X : Over B) (K : X.left.OrderedAffineCover)
    (P : (X ⊗ X).left.OrderedAffineCover) (first : CechPullback (fst X X) K P)
    (second : CechPullback (snd X X) K P) (productCup : CechCup (X ⊗ X) P)
    (n : ℕ) (ij : {p : ℕ × ℕ // p.1 + p.2 = n})
    (x : (structureCech X K).homology ij.val.1) (y : (structureCech X K).homology ij.val.2) :
    structureCechOrderedExternalCup X K P first second productCup n
      (DirectSum.lof k _ _ ij (x ⊗ₜ[k] y)) =
    (ij.property ▸ productCup.cup ij.val.1 ij.val.2 (first.onH ij.val.1 x)
      (second.onH ij.val.2 y)) := by
  rcases ij with ⟨⟨a, b⟩, h⟩
  change a + b = n at h
  subst n
  rw [structureCechOrderedExternalCup, DirectSum.toModule_lof]
  change TensorProduct.lift (productCup.cup a b)
    (TensorProduct.map (first.onH a) (second.onH b) (x ⊗ₜ[k] y)) = _
  rw [TensorProduct.map_tmul, TensorProduct.lift.tmul]

/-- The multiplication-by-two endomorphism used in the obstruction comparison.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
noncomputable abbrev double (A : Over B) [GrpObj A] : A ⟶ A :=
  lift (𝟙 A) (𝟙 A) ≫ μ[A]

/-- The ordered mixed-bidegree tensor associated to a pure degree-two wedge.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
def alternatingTensor {W : Type u} [AddCommGroup W] [Module k W] (x y : W) : W ⊗[k] W :=
  x ⊗ₜ[k] y - y ⊗ₜ[k] x

example (U : X.left.Opensᵒᵖ) :
    ((structureSections X).obj U : Type u) = Γ(X.left, U.unop) :=
  rfl

example {W : Type u} [AddCommGroup W] [Module k W] (x : W) :
    alternatingTensor (k := k) x x = 0 :=
  sub_self _

#print axioms cupComponent
#print axioms structureCechOrderedExternalCup
#print axioms structureCechOrderedExternalCup_on_tensor

end HodgeLean.Foundations.Library.Families.AbelianDeformCohomology
