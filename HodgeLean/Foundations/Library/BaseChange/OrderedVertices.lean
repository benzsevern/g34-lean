module

public import HodgeLean.Foundations.Library.BaseChange.OrderedTwoChart

@[expose] public section

/-! # Vertices and sections of an ordered Čech cover -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory
namespace AlgebraicGeometry
namespace Scheme.OrderedAffineCover
variable {X : Scheme.{u}} (K : X.OrderedAffineCover)

/-- The degree-zero simplex at the specified chart. -/
def vertex (i : K.ι) : K.Idx 0 :=
  ⟨fun _ => i, by intro a b h; have := Fin.is_le a; have := Fin.is_le b; omega⟩

theorem vertex_inter (i : K.ι) : K.inter (K.vertex i) = K.U i := by
  change (⨅ _ : Fin 1, K.U i) = K.U i
  exact iInf_const

theorem vertex_unique (s : K.Idx 0) : s = K.vertex (s.val 0) := by
  apply Subtype.ext
  funext j
  have hj : j = 0 := by omega
  exact congrArg s.val hj
end Scheme.OrderedAffineCover

namespace OModulePresheaf
variable {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (.of R)}
  (F : OModulePresheaf f) (K : X.OrderedAffineCover)

/-- Restriction across an equality of opens, retaining the original sections. -/
def resEq {U V : X.Opens} (h : U = V) : F.obj U ≃ₗ[R] F.obj V where
  toLinearMap := F.res (le_of_eq h.symm)
  invFun := F.res (le_of_eq h)
  left_inv x := by
    change F.res _ (F.res _ x) = x
    rw [F.res_res]
    exact F.res_refl_apply _ x
  right_inv x := by
    change F.res _ (F.res _ x) = x
    rw [F.res_res]
    exact F.res_refl_apply _ x

/-- Degree-zero cochains are precisely one section on each chart. -/
def cochainZeroEquiv : F.cochain K 0 ≃ₗ[R] (∀ i, F.obj (K.U i)) where
  toFun c i := F.resEq (K.vertex_inter i) (c (K.vertex i))
  invFun c s := (F.resEq (K.vertex_inter (s.val 0))).symm (c (s.val 0)) |>
    F.res (le_of_eq (congrArg K.inter (K.vertex_unique s)))
  map_add' _ _ := by ext i; exact map_add _ _ _
  map_smul' _ _ := by ext i; exact map_smul _ _ _
  left_inv c := by
    funext s
    rw [K.vertex_unique s]
    change F.res _ ((F.resEq _).symm (F.resEq _ (c _))) = _
    rw [LinearEquiv.symm_apply_apply]
    exact F.res_refl_apply _ _
  right_inv c := by
    funext i
    change F.resEq _ (F.res _ ((F.resEq _).symm (c i))) = _
    change F.resEq _ (F.res (le_refl _) ((F.resEq _).symm (c i))) = _
    rw [F.res_refl_apply, LinearEquiv.apply_symm_apply]

#print axioms resEq
#print axioms cochainZeroEquiv
end OModulePresheaf
end AlgebraicGeometry
