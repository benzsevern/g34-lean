module

public import HodgeLean.Foundations.Library.BaseChange.PushforwardSections
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

@[expose] public section

/-! # Pullback of ordered affine covers -/
noncomputable section
universe u
open CategoryTheory
namespace AlgebraicGeometry.Scheme.OrderedAffineCover
variable {X Y : Scheme.{u}} (K : Y.OrderedAffineCover) (g : X ⟶ Y) [IsAffineHom g]

/-- The inverse-image affine cover, with the same ordered index type. -/
def affinePullback : X.OrderedAffineCover where
  ι := K.ι
  U i := g ⁻¹ᵁ K.U i
  isAffineOpen i := (K.isAffineOpen i).preimage g
  iSup_eq_top := Scheme.Hom.iSup_preimage_eq_top g K.iSup_eq_top

/-- Intersections in the pulled-back cover are the actual inverse images. -/
theorem affinePullback_inter {q : ℕ} (s : K.Idx q) :
    (K.affinePullback g).inter s = g ⁻¹ᵁ K.inter s := by
  ext x
  change (x ∈ ⨅ j, (K.affinePullback g).U (s.val j)) ↔
    (g x ∈ ⨅ j, K.U (s.val j))
  simp only [← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
  rfl

#print axioms affinePullback
#print axioms affinePullback_inter
end AlgebraicGeometry.Scheme.OrderedAffineCover
