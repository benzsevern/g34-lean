module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.Transport
public import Mathlib.Topology.Sheaves.Stalks

@[expose] public section

/-! # Detection of module isomorphisms on open neighbourhoods

The actual restriction comparisons identify the local and global stalk maps.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- An actual module map that is invertible near every point is invertible globally. -/
theorem module_isIso_of_local_restrictions {X : Scheme} {M N : X.Modules} (h : M ⟶ N)
    (hloc : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      IsIso ((Scheme.Modules.restrictFunctor U.ι).map h)) : IsIso h := by
  have hs (x : X) : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
      ((Scheme.Modules.toPresheaf X).map h)) := by
    obtain ⟨U, hx, hU⟩ := hloc x
    letI := hU
    let q : U.toScheme := ⟨x, hx⟩
    have hrest : IsIso ((TopCat.Presheaf.stalkFunctor (X := TopCat.of U.toScheme)
        AddCommGrpCat q).map ((Scheme.Modules.toPresheaf U.toScheme).map
          ((Scheme.Modules.restrictFunctor U.ι).map h))) := inferInstance
    have he := (NatIso.isIso_map_iff (Scheme.Modules.restrictStalkNatIso U.ι q) h).mp hrest
    exact he
  let S : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨M.presheaf, M.isSheaf⟩
  let T : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨N.presheaf, N.isSheaf⟩
  let φ : S ⟶ T := ⟨(Scheme.Modules.toPresheaf X).map h⟩
  haveI (x : X) : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map φ.1) := hs x
  haveI : IsIso φ := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso φ
  haveI : IsIso ((Scheme.Modules.toPresheaf X).map h) :=
    inferInstanceAs (IsIso ((TopCat.Sheaf.forget AddCommGrpCat (TopCat.of X)).map φ))
  exact isIso_of_reflects_iso (C := X.Modules) h (Scheme.Modules.toPresheaf X)

end HodgeLean.Foundations.Curves.Picard.LineBundles
