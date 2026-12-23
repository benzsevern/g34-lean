module

public import HodgeLean.Foundations.Library.BaseChange.CoherentTwistH0

@[expose] public section

/-! # The native module morphism induced by a global tensor factor -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory Opposite MonoidalCategory
namespace AlgebraicGeometry.Scheme.Modules

/-- Tensoring with an actual global section defines a native module morphism. -/
def tensorGlobalSectionHom {X : Scheme.{u}} (F : X.Modules)
    {L : X.Modules} (s : Γ(L, ⊤)) : F ⟶ F ⊗ L :=
  ⟨PresheafOfModules.homMk
    { app := fun W => AddCommGrpCat.ofHom
        { toFun := fun m : Γ(F, W.unop) =>
            tensorSections m (L.presheaf.map (homOfLE le_top).op s)
          map_zero' := tensorSections_zero_left _
          map_add' := fun m m' => tensorSections_add_left m m' _ }
      naturality := fun {W W'} i => by
        ext m
        let m' : Γ(F, W.unop) := m
        have hmap := map_tensorSections i.unop m'
          (L.presheaf.map (homOfLE (le_top : W.unop ≤ ⊤)).op s)
        have hres : L.presheaf.map i
            (L.presheaf.map (homOfLE (le_top : W.unop ≤ ⊤)).op s) =
            L.presheaf.map (homOfLE (le_top : W'.unop ≤ ⊤)).op s := by
          change (L.presheaf.map (homOfLE le_top).op ≫ L.presheaf.map i) s = _
          rw [← Functor.map_comp]
          rfl
        exact (congrArg (tensorSections (F.presheaf.map i m')) hres).symm.trans hmap.symm }
    (fun W r m => tensorSections_smul_left r m _)⟩

/-- The original component of tensoring by a global section. -/
theorem tensorGlobalSectionHom_app {X : Scheme.{u}} (F : X.Modules)
    {L : X.Modules} (s : Γ(L, ⊤)) (U : X.Opens) (m : Γ(F, U)) :
    (tensorGlobalSectionHom F s).app U m =
      tensorSections m (L.presheaf.map (homOfLE le_top).op s) := rfl

#print axioms tensorGlobalSectionHom
#print axioms tensorGlobalSectionHom_app
end AlgebraicGeometry.Scheme.Modules
