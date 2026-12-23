module

public import HodgeLean.Foundations.Library.BaseChange.OrderedEdges

@[expose] public section

/-! # Global sections and ordered degree-zero Čech cohomology -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory Opposite
namespace AlgebraicGeometry.Scheme.Modules
variable {R : Type u} [CommRing R] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of R)) (M : X.Modules) (K : X.OrderedAffineCover)

/-- Original global sections restrict to degree-zero ordered cocycles. -/
def toOrderedH0 : sectionModuleOverBase f M ⊤ →ₗ[R] (toOModulePresheaf f M).H0 K :=
  LinearMap.codRestrict _
    (LinearMap.pi fun _ => (toOModulePresheaf f M).res le_top) (fun x => by
      apply LinearMap.mem_ker.mpr
      funext s
      rw [OModulePresheaf.d_apply, Fin.sum_univ_two]
      change ((-1 : ℤ) ^ (0 : ℕ)) • ((toOModulePresheaf f M).res _
        ((toOModulePresheaf f M).res _ x)) +
        ((-1 : ℤ) ^ (1 : ℕ)) • ((toOModulePresheaf f M).res _
          ((toOModulePresheaf f M).res _ x)) = 0
      rw [OModulePresheaf.res_res, OModulePresheaf.res_res]
      simp only [pow_zero, pow_one, one_zsmul, neg_one_zsmul, add_neg_cancel])

/-- The canonical restriction map is bijective by the sheaf gluing axiom,
for every ordered affine cover. No coherence assumption is needed. -/
theorem toOrderedH0_bijective : Function.Bijective (toOrderedH0 f M K) := by
  let F := toOModulePresheaf f M
  let S : TopCat.Sheaf AddCommGrpCat X := ⟨M.presheaf, M.isSheaf⟩
  constructor
  · intro x y h
    apply S.eq_of_locally_eq' K.U ⊤ (fun _ => homOfLE le_top)
      (by rw [K.iSup_eq_top])
    intro i
    have hh := congrFun (congrArg (fun z : F.H0 K => F.cochainZeroEquiv K z.val) h) i
    change F.res _ (F.res _ x) = F.res _ (F.res _ y) at hh
    rw [F.res_res, F.res_res] at hh
    exact hh
  · intro c
    let sf : ∀ i, Γ(M, K.U i) := F.cochainZeroEquiv K c.val
    have hs : TopCat.Presheaf.IsCompatible M.presheaf K.U sf := by
      intro i j
      exact F.cocycleZero_compatible K c i j
    obtain ⟨g, hg, _⟩ := S.existsUnique_gluing' K.U ⊤ (fun _ => homOfLE le_top)
      (by rw [K.iSup_eq_top]) sf hs
    refine ⟨g, Subtype.ext ((F.cochainZeroEquiv K).injective ?_)⟩
    funext i
    change F.res _ (F.res _ g) = sf i
    rw [F.res_res]
    exact hg i

/-- The canonical global restriction identifies global sections with
ordered H⁰, for the original base-ring action. -/
def globalSectionsEquivOrderedH0 :
    sectionModuleOverBase f M ⊤ ≃ₗ[R] (toOModulePresheaf f M).H0 K :=
  LinearEquiv.ofBijective _ (toOrderedH0_bijective f M K)

/-- Finiteness of ordered H⁰ transfers to any affine cover through the
original global sections. -/
def orderedH0CoverEquiv (L : X.OrderedAffineCover) :
    (toOModulePresheaf f M).H0 K ≃ₗ[R] (toOModulePresheaf f M).H0 L :=
  (globalSectionsEquivOrderedH0 f M K).symm.trans (globalSectionsEquivOrderedH0 f M L)

#print axioms toOrderedH0
#print axioms toOrderedH0_bijective
#print axioms globalSectionsEquivOrderedH0
#print axioms orderedH0CoverEquiv
end AlgebraicGeometry.Scheme.Modules
