module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGluingDefs
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! # Gluing sections tensored with a vector space

Sections of the structure sheaf of a scheme over a field, tensored with a fixed
vector space, are determined locally, and compatible families on a cover of a
quasi-compact open glue. Both facts are checked coordinatewise in a basis of the
vector space: each coordinate is a section of the structure sheaf, and
quasi-compactness bounds the coordinates that occur.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformTensorGluing

open AbelianDeformGluing (restrictIdealCoefficient)

universe u

local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom
local notation "sectionRes" => Scheme.TwoAffineOpenCover.restrictAlgHom

section Coordinates

variable {k : Type u} [Field k] (T : Type u) [AddCommGroup T] [Module k T]

/-- Tensors with a vector space with a chosen basis, as finitely supported families.
Source: Mathlib v4.36.0, `TensorProduct.finsuppScalarRight` (tensor with free modules). -/
private noncomputable def tensorFinsupp {A : Type u} [AddCommGroup A] [Module k A] {J : Type u}
    [DecidableEq J]
    (b : Module.Basis J k T) : A ⊗[k] T ≃ₗ[k] (J →₀ A) :=
  TensorProduct.congr (LinearEquiv.refl k A) b.repr ≪≫ₗ TensorProduct.finsuppScalarRight k k A J

/-- One coordinate of a tensor in a basis of the coefficient space.
Source: Mathlib v4.36.0, `TensorProduct.finsuppScalarRight` (tensor with free modules). -/
private noncomputable def tensorCoord {A : Type u} [AddCommGroup A] [Module k A] {J : Type u}
    [DecidableEq J]
    (b : Module.Basis J k T) (j : J) : A ⊗[k] T →ₗ[k] A :=
  Finsupp.lapply j ∘ₗ (tensorFinsupp T b).toLinearMap

private theorem tensorCoord_apply {A : Type u} [AddCommGroup A] [Module k A] {J : Type u}
    [DecidableEq J]
    (b : Module.Basis J k T) (j : J) (y : A ⊗[k] T) :
    tensorCoord T b j y = tensorFinsupp T b y j := rfl

private theorem tensorCoord_tmul {A : Type u} [AddCommGroup A] [Module k A] {J : Type u}
    [DecidableEq J]
    (b : Module.Basis J k T) (j : J) (a : A) (t : T) :
    tensorCoord T b j (a ⊗ₜ[k] t) = b.repr t j • a := by
  simp [tensorCoord_apply, tensorFinsupp]

/-- Coordinates commute with maps on the first tensor factor.
Source: Mathlib v4.36.0, `TensorProduct.finsuppScalarRight` (tensor with free modules). -/
private theorem tensorCoord_map {A A' : Type u} [AddCommGroup A] [Module k A] [AddCommGroup A']
    [Module k A'] {J : Type u} [DecidableEq J] (b : Module.Basis J k T) (j : J) (f : A →ₗ[k] A')
    (y : A ⊗[k] T) :
    tensorCoord T b j (TensorProduct.map f LinearMap.id y) = f (tensorCoord T b j y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a t =>
    rw [TensorProduct.map_tmul, LinearMap.id_apply, tensorCoord_tmul, tensorCoord_tmul, map_smul]

/-- A tensor is determined by its coordinates.
Source: Mathlib v4.36.0, `TensorProduct.finsuppScalarRight` (tensor with free modules). -/
private theorem tensor_ext_coord {A : Type u} [AddCommGroup A] [Module k A] {J : Type u}
    [DecidableEq J]
    (b : Module.Basis J k T) {y y' : A ⊗[k] T}
    (h : ∀ j, tensorCoord T b j y = tensorCoord T b j y') : y = y' :=
  (tensorFinsupp T b).injective (Finsupp.ext h)

end Coordinates

variable {k : Type u} [Field k] {Y : Scheme.{u}} (c : Y ⟶ Spec (CommRingCat.of k))
variable (T : Type u) [AddCommGroup T] [Module k T]

/-- Restriction of sections is transitive.
Source: Mathlib v4.36.0, `CategoryTheory.Functor.map_comp`. -/
private theorem sectionRes_comp {O O' O'' : Y.Opens} (e : O' ≤ O) (e' : O'' ≤ O') (a : Γ(Y, O)) :
    sectionRes c e' (sectionRes c e a) = sectionRes c (e'.trans e) a := by
  change (Y.presheaf.map (homOfLE e).op ≫ Y.presheaf.map (homOfLE e').op).hom a =
    (Y.presheaf.map (homOfLE (e'.trans e)).op).hom a
  rw [← Functor.map_comp]
  rfl

/-- Restriction of tensored sections is transitive.
Source: Mathlib v4.36.0, `TensorProduct.map_comp`. -/
private theorem restrictIdealCoefficient_comp {O O' O'' : Y.Opens} (e : O' ≤ O) (e' : O'' ≤ O')
    (y : letI := sectionAlg c O; Γ(Y, O) ⊗[k] T) :
    restrictIdealCoefficient c T e' (restrictIdealCoefficient c T e y) =
      restrictIdealCoefficient c T (e'.trans e) y := by
  letI := sectionAlg c O
  letI := sectionAlg c O'
  letI := sectionAlg c O''
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a t =>
    simp only [restrictIdealCoefficient, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
      LinearMap.id_apply]
    rw [sectionRes_comp]

/-- Tensored sections that agree on a cover agree.
Source: Mathlib v4.36.0, `TopCat.Sheaf.eq_of_locally_eq'` (sheaf locality). -/
private theorem tensor_eq_of_locally_eq {Z : Y.Opens} {ι : Type*} (O : ι → Y.Opens)
    (hO : ∀ i, O i ≤ Z)
    (hcover : ∀ x ∈ Z, ∃ i, x ∈ O i) (s t : letI := sectionAlg c Z; Γ(Y, Z) ⊗[k] T)
    (h : ∀ i, restrictIdealCoefficient c T (hO i) s = restrictIdealCoefficient c T (hO i) t) :
    s = t := by
  classical
  letI := sectionAlg c Z
  let b := Module.Free.chooseBasis k T
  have hsup : Z ≤ iSup O := fun x hx => by
    obtain ⟨i, hi⟩ := hcover x hx
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨i, hi⟩
  refine tensor_ext_coord T b fun j => ?_
  refine Y.sheaf.eq_of_locally_eq' O Z (fun i => homOfLE (hO i)) hsup _ _ fun i => ?_
  letI := sectionAlg c (O i)
  have hs := tensorCoord_map T b j (sectionRes c (hO i)).toLinearMap s
  have ht := tensorCoord_map T b j (sectionRes c (hO i)).toLinearMap t
  change (sectionRes c (hO i)).toLinearMap (tensorCoord T b j s) =
    (sectionRes c (hO i)).toLinearMap (tensorCoord T b j t)
  exact hs.symm.trans ((congrArg (tensorCoord T b j) (h i)).trans ht)

/-- Tensored sections on a cover of a quasi-compact open that agree on overlaps glue.
Source: Mathlib v4.36.0, `TopCat.Sheaf.existsUnique_gluing'` (sheaf gluing), applied
coordinatewise in a basis of the coefficient space. -/
private theorem exists_tensor_gluing {Z : Y.Opens} (hZ : IsCompact (Z : Set Y)) {ι : Type*}
    (O : ι → Y.Opens) (hO : ∀ i, O i ≤ Z) (hcover : ∀ x ∈ Z, ∃ i, x ∈ O i)
    (t : ∀ i, letI := sectionAlg c (O i); Γ(Y, O i) ⊗[k] T)
    (ht : ∀ i j, restrictIdealCoefficient c T (inf_le_left : O i ⊓ O j ≤ O i) (t i) =
      restrictIdealCoefficient c T (inf_le_right : O i ⊓ O j ≤ O j) (t j)) :
    letI := sectionAlg c Z
    ∃ s : Γ(Y, Z) ⊗[k] T, ∀ i, restrictIdealCoefficient c T (hO i) s = t i := by
  classical
  letI := sectionAlg c Z
  letI (i : ι) := sectionAlg c (O i)
  let b := Module.Free.chooseBasis k T
  let J := Module.Free.ChooseBasisIndex k T
  have hsup : Z ≤ iSup O := fun x hx => by
    obtain ⟨i, hi⟩ := hcover x hx
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨i, hi⟩
  have hres (i : ι) (j : J) {O' : Y.Opens} (e : O' ≤ O i) :
      letI := sectionAlg c O'
      tensorCoord T b j (restrictIdealCoefficient c T e (t i)) =
        sectionRes c e (tensorCoord T b j (t i)) :=
    by letI := sectionAlg c O'; exact tensorCoord_map T b j _ (t i)
  have hcompat (j : J) : TopCat.Presheaf.IsCompatible Y.sheaf.1 O
      (fun i => tensorCoord (A := Γ(Y, O i)) T b j (t i)) := by
    intro i i'
    letI := sectionAlg c (O i ⊓ O i')
    change sectionRes c inf_le_left (tensorCoord T b j (t i)) =
      sectionRes c inf_le_right (tensorCoord T b j (t i'))
    rw [← hres, ← hres, ht]
  choose a ha _ using fun j => Y.sheaf.existsUnique_gluing' O Z (fun i => homOfLE (hO i)) hsup
    (fun i => tensorCoord (A := Γ(Y, O i)) T b j (t i)) (hcompat j)
  have ha' (j : J) (i : ι) : sectionRes c (hO i) (a j) = tensorCoord T b j (t i) := ha j i
  obtain ⟨F, hF⟩ := hZ.elim_finite_subcover (fun i => (O i : Set Y)) (fun i => (O i).isOpen)
    fun x hx => by
      obtain ⟨i, hi⟩ := hcover x hx
      exact Set.mem_iUnion.2 ⟨i, hi⟩
  let J₀ : Finset J := F.biUnion fun i => (tensorFinsupp T b (t i)).support
  have hsupp (j : J) (hj : a j ≠ 0) : j ∈ J₀ := by
    by_contra hJ
    apply hj
    have hzero (i : F) : sectionRes c (hO i.1) (a j) = sectionRes c (hO i.1) 0 := by
      rw [ha', map_zero]
      by_contra hne
      exact hJ (Finset.mem_biUnion.2 ⟨i.1, i.2, Finsupp.mem_support_iff.2 hne⟩)
    refine Y.sheaf.eq_of_locally_eq' (fun i : F => O i.1) Z (fun i => homOfLE (hO i.1))
      (fun x hx => ?_) _ _ hzero
    obtain ⟨i, hiF, hxi⟩ := Set.mem_iUnion₂.1 (hF hx)
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨i, hiF⟩, hxi⟩
  refine ⟨(tensorFinsupp T b).symm (Finsupp.onFinset J₀ a hsupp), fun i => ?_⟩
  refine tensor_ext_coord T b fun j => ?_
  change tensorCoord T b j
      (TensorProduct.map (sectionRes c (hO i)).toLinearMap LinearMap.id _) = _
  rw [tensorCoord_map, AlgHom.toLinearMap_apply, tensorCoord_apply,
    LinearEquiv.apply_symm_apply, Finsupp.onFinset_apply, ha']

/-- Tensored sections on a cover of a quasi-compact open glue when they are
compatible along a refinement relation whose members cover every overlap.
Source: Mathlib v4.36.0, `TopCat.Sheaf.existsUnique_gluing'` (sheaf gluing), applied
coordinatewise in a basis of the coefficient space. -/
private theorem exists_tensor_gluing_of_refine {Z : Y.Opens} (hZ : IsCompact (Z : Set Y))
    {ι : Type*}
    (O : ι → Y.Opens) (r : ι → ι → Prop) (hr : ∀ {i l}, r l i → O l ≤ O i)
    (hO : ∀ i, O i ≤ Z) (hcover : ∀ x ∈ Z, ∃ i, x ∈ O i)
    (hrefine : ∀ i j, ∀ x ∈ O i, x ∈ O j → ∃ l, r l i ∧ r l j ∧ x ∈ O l)
    (t : ∀ i, letI := sectionAlg c (O i); Γ(Y, O i) ⊗[k] T)
    (ht : ∀ i l (h : r l i), restrictIdealCoefficient c T (hr h) (t i) = t l) :
    letI := sectionAlg c Z
    ∃ s : Γ(Y, Z) ⊗[k] T, ∀ i, restrictIdealCoefficient c T (hO i) s = t i := by
  refine exists_tensor_gluing c T hZ O hO hcover t fun i j => ?_
  let L := {l : ι // r l i ∧ r l j}
  have hL (l : L) : O l.1 ≤ O i ⊓ O j := le_inf (hr l.2.1) (hr l.2.2)
  refine tensor_eq_of_locally_eq c T (fun l : L => O l.1) hL (fun x hx => ?_) _ _ fun l => ?_
  · obtain ⟨l, hli, hlj, hx⟩ := hrefine i j x ((inf_le_left : O i ⊓ O j ≤ O i) hx)
      ((inf_le_right : O i ⊓ O j ≤ O j) hx)
    exact ⟨⟨l, hli, hlj⟩, hx⟩
  · rw [restrictIdealCoefficient_comp, restrictIdealCoefficient_comp, ht i l.1 l.2.1, ht j l.1 l.2.2]

#print axioms tensor_eq_of_locally_eq
#print axioms exists_tensor_gluing_of_refine

end HodgeLean.Foundations.Library.Families.AbelianDeformTensorGluing
