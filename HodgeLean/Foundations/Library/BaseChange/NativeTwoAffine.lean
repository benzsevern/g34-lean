module

public import HodgeLean.Foundations.Library.BaseChange.PairGluing
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf

@[expose] public section

/-! # The two-chart complex of an actual module sheaf

The terms are the original chart section modules. They are not asserted to
be finite over the base ring.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme.Modules

universe u
variable {R : Type u} [CommRing R] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of R)) (𝒱 : X.TwoAffineOpenCover) (M : X.Modules)

/-- The actual chart sections and their actual restrictions form two-chart Čech data. -/
def twoAffineSections : TwoChartCech.Sections (𝒱.cover f) :=
  let F := toOModulePresheaf f M
  { M0 := F.obj 𝒱.U0
    M1 := F.obj 𝒱.U1
    M01 := F.obj (𝒱.U0 ⊓ 𝒱.U1)
    M0_moduleA := F.moduleSections 𝒱.U0
    M1_moduleA := F.moduleSections 𝒱.U1
    M01_moduleA := F.moduleSections (𝒱.U0 ⊓ 𝒱.U1)
    M0_tower := F.isScalarTower 𝒱.U0
    M1_tower := F.isScalarTower 𝒱.U1
    M01_tower := F.isScalarTower (𝒱.U0 ⊓ 𝒱.U1)
    r0 := F.res inf_le_left
    r1 := F.res inf_le_right
    r0_smul := F.res_smul inf_le_left
    r1_smul := F.res_smul inf_le_right }

/-- The original global section restricts to a cocycle in the actual chart complex. -/
def toTwoAffineH0 : sectionModuleOverBase f M ⊤ →ₗ[R] (twoAffineSections f 𝒱 M).H0 :=
  LinearMap.codRestrict _
    ((sectionRestrictionOverBase f M (le_top : 𝒱.U0 ≤ ⊤)).prod
      (sectionRestrictionOverBase f M (le_top : 𝒱.U1 ≤ ⊤))) (fun s => by
        apply (TwoChartCech.Sections.mem_H0_iff _ _).mpr
        exact ((toOModulePresheaf f M).res_res inf_le_left le_top s).trans
          ((toOModulePresheaf f M).res_res inf_le_right le_top s).symm)

/-- The canonical restriction map for any native module sheaf is bijective. -/
theorem toTwoAffineH0_bijective : Function.Bijective (toTwoAffineH0 f 𝒱 M) := by
  let F : TopCat.Sheaf AddCommGrpCat X := ⟨M.presheaf, M.isSheaf⟩
  constructor
  · intro s t h
    have hp := congrArg (fun x : (twoAffineSections f 𝒱 M).H0 => x.val) h
    exact F.eq_of_locally_eq₂
      (homOfLE (le_top : 𝒱.U0 ≤ ⊤)) (homOfLE (le_top : 𝒱.U1 ≤ ⊤))
      (by rw [𝒱.sup_eq_top]) (show Γ(M, ⊤) from s) (show Γ(M, ⊤) from t)
      (show M.presheaf.map (homOfLE (le_top : 𝒱.U0 ≤ ⊤)).op s =
        M.presheaf.map (homOfLE (le_top : 𝒱.U0 ≤ ⊤)).op t from congrArg Prod.fst hp)
      (show M.presheaf.map (homOfLE (le_top : 𝒱.U1 ≤ ⊤)).op s =
        M.presheaf.map (homOfLE (le_top : 𝒱.U1 ≤ ⊤)).op t from congrArg Prod.snd hp)
  · intro p
    have hp := (TwoChartCech.Sections.mem_H0_iff _ _).mp p.property
    obtain ⟨g, h₀, h₁⟩ := F.exists_gluing_pair
      (le_top : 𝒱.U0 ≤ ⊤) (le_top : 𝒱.U1 ≤ ⊤) (by rw [𝒱.sup_eq_top]) p.val.1 p.val.2 hp
    exact ⟨g, Subtype.ext (Prod.ext h₀ h₁)⟩

/-- Global sections of the original module sheaf are the kernel of its chart differential. -/
def globalSectionsEquivTwoAffineH0 :
    sectionModuleOverBase f M ⊤ ≃ₗ[R] (twoAffineSections f 𝒱 M).H0 :=
  LinearEquiv.ofBijective (toTwoAffineH0 f 𝒱 M) (toTwoAffineH0_bijective f 𝒱 M)

/-- The equivalence retains the original first and second restrictions. -/
theorem globalSectionsEquivTwoAffineH0_apply (s : sectionModuleOverBase f M ⊤) :
    (globalSectionsEquivTwoAffineH0 f 𝒱 M s).val =
      (sectionRestrictionOverBase f M (le_top : 𝒱.U0 ≤ ⊤) s,
        sectionRestrictionOverBase f M (le_top : 𝒱.U1 ≤ ⊤) s) := rfl

end AlgebraicGeometry.Scheme.Modules
