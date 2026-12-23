module

public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheaf
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Descent.GlueOfCocycleTwistIso

/-! # Reconstruction from an identity projective presentation -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
open Scheme.Modules Opposite

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem restrict_comp {X : Scheme} (M : X.Modules)
    {U V W : X.Opens} (hVU : V ≤ U) (hWV : W ≤ V) (s : Γ(M, U)) :
    M.presheaf.map (homOfLE hWV).op (M.presheaf.map (homOfLE hVU).op s) =
      M.presheaf.map (homOfLE (hWV.trans hVU)).op s := by
  rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
  rfl

theorem twistingSheaf_iso_of_identityPresentation_aux (R : Type) [CommRing R] (n : ℕ)
    (M : (Proj (homogeneousSubmodule (Fin (n + 1)) R)).Modules)
    (P : M.ProjPresentation (ProjSpace.π R n) n) (hP : P.toProj = 𝟙 _) :
    Nonempty (M ≅ ProjSpace.twistingSheaf R n) := by
  let X := Proj (homogeneousSubmodule (Fin (n + 1)) R)
  let U := ProjSpace.twistingCover R n
  let s (i : ULift.{0} (Fin (n + 1))) : Γ(M, U i) :=
    M.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op (P.σ i.down)
  have hs (i : ULift.{0} (Fin (n + 1))) : IsFrameOn (s i) (U i) := by
    have hi : IsFrameOn (P.σ i.down) (U i) := by
      intro W hW hWi
      have h := P.frame i.down W
      rw [hP] at h
      exact h hWi
    exact hi.map (homOfLE (le_top : U i ≤ ⊤))
  have htrans (i j : ULift.{0} (Fin (n + 1))) :
      M.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (s j) =
        (ProjSpace.twistingCocycle R n).u i j •
          M.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (s i) := by
    let a : Γ(X, U i) := ProjSpace.coordinateRatioSection R n i.down j.down
    have hr := P.app_ratio_smul i.down j.down
    rw [hP] at hr
    change a • s i = M.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op (P.σ j.down) at hr
    have h := congrArg (M.presheaf.map
      (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op) hr
    let W := U i ⊓ U j
    have hj : (M.presheaf.map (homOfLE (inf_le_right : W ≤ U j)).op) (s j) =
        (M.presheaf.map (homOfLE (inf_le_left : W ≤ U i)).op)
          (M.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op (P.σ j.down)) :=
      (restrict_comp M le_top inf_le_right _).trans
        (restrict_comp M le_top inf_le_left _).symm
    exact hj.trans (h.symm.trans (M.map_smul (homOfLE (inf_le_left : W ≤ U i)) a (s i)))
  obtain ⟨e, _⟩ := exists_iso_glueOfCocycle_app_eq_glueFrame
    (ProjSpace.iSup_twistingCover R n) (ProjSpace.twistingCocycle R n) s hs htrans
  exact ⟨e⟩

end HodgeLean.Foundations.Library.Hilbert
