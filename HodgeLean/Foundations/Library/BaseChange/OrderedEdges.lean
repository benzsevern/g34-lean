module

public import HodgeLean.Foundations.Library.BaseChange.OrderedVertices

@[expose] public section

/-! # The degree-zero cocycle condition on chart intersections -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory
namespace AlgebraicGeometry
namespace Scheme.OrderedAffineCover
variable {X : Scheme.{u}} (K : X.OrderedAffineCover)

/-- The oriented edge joining two distinct ordered charts. -/
def edge (i j : K.ι) (h : i < j) : K.Idx 1 :=
  ⟨![i, j], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all⟩

theorem edge_inter (i j : K.ι) (h : i < j) :
    K.inter (K.edge i j h) = K.U i ⊓ K.U j := by
  apply le_antisymm
  · exact le_inf (iInf_le _ 0) (iInf_le _ 1)
  · apply le_iInf
    intro a
    fin_cases a
    · exact inf_le_left
    · exact inf_le_right

theorem edge_face_zero (i j : K.ι) (h : i < j) :
    K.face (K.edge i j h) 0 = K.vertex j := by
  apply Subtype.ext
  funext a
  fin_cases a
  rfl

theorem edge_face_one (i j : K.ι) (h : i < j) :
    K.face (K.edge i j h) 1 = K.vertex i := by
  apply Subtype.ext
  funext a
  fin_cases a
  rfl
end Scheme.OrderedAffineCover

namespace OModulePresheaf
variable {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (.of R)}
  (F : OModulePresheaf f) (K : X.OrderedAffineCover)

/-- A degree-zero cocycle gives compatible original sections on any pair
of charts, regardless of their ordering. -/
theorem cocycleZero_compatible (c : F.H0 K) (i j : K.ι) :
    F.res (inf_le_left : K.U i ⊓ K.U j ≤ K.U i) (F.cochainZeroEquiv K c i) =
      F.res (inf_le_right : K.U i ⊓ K.U j ≤ K.U j) (F.cochainZeroEquiv K c j) := by
  suffices h : ∀ i j, i < j →
      F.res (inf_le_left : K.U i ⊓ K.U j ≤ K.U i) (F.cochainZeroEquiv K c i) =
        F.res (inf_le_right : K.U i ⊓ K.U j ≤ K.U j) (F.cochainZeroEquiv K c j) by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact h i j hij
    · rfl
    · have hh := congrArg (F.res (le_of_eq (inf_comm (K.U i) (K.U j)))) (h j i hji)
      rw [F.res_res, F.res_res] at hh
      exact hh.symm
  intro i j hij
  have hc := congrFun c.property (K.edge i j hij)
  rw [F.d_apply, Fin.sum_univ_two] at hc
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
    Pi.zero_apply] at hc
  have hh := congrArg (F.res (le_of_eq (K.edge_inter i j hij).symm)) hc
  rw [map_add, map_neg, map_zero, F.res_res, F.res_res] at hh
  have hres : ∀ (a b : K.Idx 0) (h : a = b)
      (ha : K.U i ⊓ K.U j ≤ K.inter a) (hb : K.U i ⊓ K.U j ≤ K.inter b),
      F.res ha (c.val a) = F.res hb (c.val b) := by
    intro a b h ha hb
    subst b
    rfl
  let h₀ := (le_of_eq (K.edge_inter i j hij).symm).trans
    (K.inter_le_inter_face (K.edge i j hij) 0)
  let h₁ := (le_of_eq (K.edge_inter i j hij).symm).trans
    (K.inter_le_inter_face (K.edge i j hij) 1)
  rw [← sub_eq_add_neg] at hh
  change F.res h₀ (c.val (K.face (K.edge i j hij) 0)) -
    F.res h₁ (c.val (K.face (K.edge i j hij) 1)) = 0 at hh
  change F.res _ (F.res _ (c.val (K.vertex i))) =
    F.res _ (F.res _ (c.val (K.vertex j)))
  rw [F.res_res, F.res_res]
  calc
    _ = F.res h₁ (c.val (K.face (K.edge i j hij) 1)) :=
      (hres _ _ (K.edge_face_one i j hij) h₁ _).symm
    _ = F.res h₀ (c.val (K.face (K.edge i j hij) 0)) := (sub_eq_zero.mp hh).symm
    _ = _ := hres _ _ (K.edge_face_zero i j hij) h₀ _

#print axioms cocycleZero_compatible
end OModulePresheaf
end AlgebraicGeometry
