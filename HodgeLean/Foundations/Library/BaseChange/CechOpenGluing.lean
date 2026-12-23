module

public import HodgeLean.Foundations.Library.BaseChange.CechOpenPresheaf

@[expose] public section

/-! # Degree-zero gluing on the actual intersections with an open -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory Opposite
namespace AlgebraicGeometry.Scheme.Modules
variable {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) (M : X.Modules) (K : X.OrderedAffineCover) (W : X.Opens)

/-- Restrict a section of `W` to every member of the original cover. -/
def toOpenH0 : sectionModuleOverBase f M W →ₗ[R]
    ((toOModulePresheaf f M).onOpen W).H0 K :=
  LinearMap.codRestrict _
    (LinearMap.pi fun _ => (toOModulePresheaf f M).res inf_le_left) (fun x => by
      apply LinearMap.mem_ker.mpr
      funext s
      rw [OModulePresheaf.d_apply, Fin.sum_univ_two]
      change ((-1 : ℤ) ^ (0 : ℕ)) • ((toOModulePresheaf f M).res _
        ((toOModulePresheaf f M).res _ x)) +
        ((-1 : ℤ) ^ (1 : ℕ)) • ((toOModulePresheaf f M).res _
          ((toOModulePresheaf f M).res _ x)) = 0
      rw [OModulePresheaf.res_res, OModulePresheaf.res_res]
      simp only [pow_zero, pow_one, one_zsmul, neg_one_zsmul, add_neg_cancel])

/-- Native sheaf gluing identifies the open sections with restricted H⁰.
Source: Hartshorne, Algebraic Geometry, II.1, sheaf gluing. -/
theorem toOpenH0_bijective : Function.Bijective (toOpenH0 f M K W) := by
  let F := toOModulePresheaf f M
  let G := F.onOpen W
  let S : TopCat.Sheaf AddCommGrpCat X := ⟨M.presheaf, M.isSheaf⟩
  have hcover : (⨆ i, W ⊓ K.U i) = W := by
    rw [← inf_iSup_eq, K.iSup_eq_top, inf_top_eq]
  constructor
  · intro x y h
    apply S.eq_of_locally_eq' (fun i => W ⊓ K.U i) W (fun _ => homOfLE inf_le_left)
      hcover.ge
    intro i
    have hh := congrFun (congrArg (fun z : G.H0 K => G.cochainZeroEquiv K z.val) h) i
    change F.res _ (F.res _ x) = F.res _ (F.res _ y) at hh
    rw [F.res_res, F.res_res] at hh
    exact hh
  · intro c
    let sf : ∀ i, Γ(M, W ⊓ K.U i) := G.cochainZeroEquiv K c.val
    have hs : TopCat.Presheaf.IsCompatible M.presheaf (fun i => W ⊓ K.U i) sf := by
      intro i j
      have hh := G.cocycleZero_compatible K c i j
      change F.res _ (sf i) = F.res _ (sf j) at hh
      have he : (W ⊓ K.U i) ⊓ (W ⊓ K.U j) = W ⊓ (K.U i ⊓ K.U j) := by
        apply le_antisymm
        · exact le_inf (inf_le_left.trans inf_le_left)
            (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))
        · exact le_inf (le_inf inf_le_left (inf_le_right.trans inf_le_left))
            (le_inf inf_le_left (inf_le_right.trans inf_le_right))
      have ht := congrArg (F.res (le_of_eq he)) hh
      rw [F.res_res, F.res_res] at ht
      exact ht
    obtain ⟨g, hg, _⟩ := S.existsUnique_gluing' (fun i => W ⊓ K.U i) W
      (fun _ => homOfLE inf_le_left) hcover.ge sf hs
    refine ⟨g, Subtype.ext ((G.cochainZeroEquiv K).injective ?_)⟩
    funext i
    change F.res _ (F.res _ g) = sf i
    rw [F.res_res]
    exact hg i

/-- The equivalence is the original restriction map over the original ring. -/
def openSectionsEquivH0 : sectionModuleOverBase f M W ≃ₗ[R]
    ((toOModulePresheaf f M).onOpen W).H0 K :=
  LinearEquiv.ofBijective _ (toOpenH0_bijective f M K W)

#print axioms toOpenH0
#print axioms toOpenH0_bijective
#print axioms openSectionsEquivH0
end AlgebraicGeometry.Scheme.Modules
