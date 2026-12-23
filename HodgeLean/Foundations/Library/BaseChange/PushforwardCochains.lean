module

public import HodgeLean.Foundations.Library.BaseChange.AffineCoverPullback
public import HodgeLean.Foundations.Library.BaseChange.GradedCechFiniteness

@[expose] public section

/-! # The actual Čech comparison for affine pushforward -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory
namespace AlgebraicGeometry.Scheme.Modules
variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
    (g : X ⟶ Y) [IsAffineHom g] (f : Y ⟶ Spec (.of R)) (M : X.Modules)
    (K : Y.OrderedAffineCover)

/-- Degreewise section comparison for the inverse-image cover. -/
def pushforwardCochainEquiv (q : ℕ) :
    (toOModulePresheaf f ((pushforward g).obj M)).cochain K q ≃ₗ[R] (toOModulePresheaf (g ≫ f) M).cochain (K.affinePullback g) q :=
  LinearEquiv.piCongrRight fun s =>
    (pushforwardSectionsEquiv g f M (K.inter s)).trans
      ((toOModulePresheaf (g ≫ f) M).resEq (K.affinePullback_inter g s).symm)

/-- The comparison preserves each actual face restriction. -/
theorem pushforwardCochainEquiv_face {q : ℕ} (s : K.Idx (q + 1))
    (j : Fin (q + 2)) (x : (toOModulePresheaf f ((pushforward g).obj M)).obj (K.inter (K.face s j))) :
    (pushforwardSectionsEquiv g f M (K.inter s)).trans
      ((toOModulePresheaf (g ≫ f) M).resEq (K.affinePullback_inter g s).symm)
      ((toOModulePresheaf f ((pushforward g).obj M)).res (K.inter_le_inter_face s j) x) =
    (toOModulePresheaf (g ≫ f) M).res ((K.affinePullback g).inter_le_inter_face s j)
      ((pushforwardSectionsEquiv g f M (K.inter (K.face s j))).trans
        ((toOModulePresheaf (g ≫ f) M).resEq (K.affinePullback_inter g (K.face s j)).symm) x) := by
  change (toOModulePresheaf (g ≫ f) M).res _ (pushforwardSectionsEquiv g f M _
    (sectionRestrictionOverBase f ((pushforward g).obj M) _ x)) =
    (toOModulePresheaf (g ≫ f) M).res _ ((toOModulePresheaf (g ≫ f) M).res _ (pushforwardSectionsEquiv g f M _ x))
  rw [pushforwardSectionsEquiv_res]
  change (toOModulePresheaf (g ≫ f) M).res _ ((toOModulePresheaf (g ≫ f) M).res _ _) = (toOModulePresheaf (g ≫ f) M).res _ ((toOModulePresheaf (g ≫ f) M).res _ _)
  rw [(toOModulePresheaf (g ≫ f) M).res_res, (toOModulePresheaf (g ≫ f) M).res_res]

/-- Affine pushforward preserves the original alternating differential. -/
theorem pushforwardCochainEquiv_d (q : ℕ) (c : (toOModulePresheaf f ((pushforward g).obj M)).cochain K q) :
    pushforwardCochainEquiv g f M K (q + 1) ((toOModulePresheaf f ((pushforward g).obj M)).d K q c) =
      (toOModulePresheaf (g ≫ f) M).d (K.affinePullback g) q (pushforwardCochainEquiv g f M K q c) := by
  funext s
  change ((pushforwardSectionsEquiv g f M (K.inter s)).trans
    ((toOModulePresheaf (g ≫ f) M).resEq (K.affinePullback_inter g s).symm)) ((toOModulePresheaf f ((pushforward g).obj M)).d K q c s) = _
  rw [(toOModulePresheaf f ((pushforward g).obj M)).d_apply, map_sum, (toOModulePresheaf (g ≫ f) M).d_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul, pushforwardCochainEquiv_face]
  rfl

/-- The degreewise comparison induces the original positive-degree
kernel/image quotient comparison. -/
def pushforwardHSuccEquiv (q : ℕ) :
    (toOModulePresheaf f ((pushforward g).obj M)).HSucc K q ≃ₗ[R] (toOModulePresheaf (g ≫ f) M).HSucc (K.affinePullback g) q :=
  OModulePresheaf.quotientKernelEquivOfCommuting _ _ _ _
    (pushforwardCochainEquiv g f M K q)
    (pushforwardCochainEquiv g f M K (q + 1))
    (pushforwardCochainEquiv g f M K (q + 2))
    (pushforwardCochainEquiv_d g f M K q)
    (pushforwardCochainEquiv_d g f M K (q + 1))

#print axioms pushforwardCochainEquiv
#print axioms pushforwardCochainEquiv_face
#print axioms pushforwardCochainEquiv_d
#print axioms pushforwardHSuccEquiv
end AlgebraicGeometry.Scheme.Modules
