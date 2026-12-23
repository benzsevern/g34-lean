module

public import HodgeLean.Foundations.Library.BaseChange.CechLocalBoundary

@[expose] public section

/-! # Restricting the native ordered Čech complex to an open subset

The index type and orientation remain those of the original cover.
-/
noncomputable section
universe u
open CategoryTheory
namespace AlgebraicGeometry.OModulePresheaf

variable {R : Type u} [CommRing R] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of R)} (F : OModulePresheaf f)
    (K : X.OrderedAffineCover) (W : X.Opens)

/-- Native cochains with all intersections restricted to `W`. -/
abbrev cochainOn (q : ℕ) := ∀ s : K.Idx q, F.obj (W ⊓ K.inter s)

/-- The actual restriction of a cochain to the open subset. -/
def restrictCochain (q : ℕ) : F.cochain K q →ₗ[R] F.cochainOn K W q :=
  LinearMap.pi fun s => (F.res inf_le_right).comp (LinearMap.proj s)

/-- Alternating original restrictions on the intersected opens. -/
def dOn (q : ℕ) : F.cochainOn K W q →ₗ[R] F.cochainOn K W (q + 1) :=
  LinearMap.pi fun s => ∑ j : Fin (q + 2), ((-1 : ℤ) ^ (j : ℕ)) •
    ((F.res (inf_le_inf_left W (K.inter_le_inter_face s j))).comp
      (LinearMap.proj (K.face s j)))

theorem restrictCochain_apply (q : ℕ) (c : F.cochain K q) (s : K.Idx q) :
    F.restrictCochain K W q c s = F.res inf_le_right (c s) := rfl

theorem dOn_apply (q : ℕ) (c : F.cochainOn K W q) (s : K.Idx (q + 1)) :
    F.dOn K W q c s = ∑ j : Fin (q + 2), ((-1 : ℤ) ^ (j : ℕ)) •
      F.res (inf_le_inf_left W (K.inter_le_inter_face s j)) (c (K.face s j)) := by
  simp only [dOn, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply]

/-- Open restriction commutes with the original differential, with no
choice of section or change of coefficient action. -/
theorem restrictCochain_d (q : ℕ) (c : F.cochain K q) :
    F.restrictCochain K W (q + 1) (F.d K q c) =
      F.dOn K W q (F.restrictCochain K W q c) := by
  funext s
  rw [restrictCochain_apply, F.d_apply, map_sum, F.dOn_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul, restrictCochain_apply, F.res_res, F.res_res]

#print axioms cochainOn
#print axioms restrictCochain
#print axioms dOn
#print axioms restrictCochain_apply
#print axioms dOn_apply
#print axioms restrictCochain_d
end AlgebraicGeometry.OModulePresheaf
