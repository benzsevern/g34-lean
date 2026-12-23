module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.Transport

@[expose] public section

/-! # Detecting actual unit-source morphisms on global sections

Naturality and linearity determine a morphism by the image of the global unit.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- Actual unit-source module morphisms are determined by the global section at one. -/
theorem unit_hom_ext_top {X : Scheme} {M : X.Modules} {f g : unit X ⟶ M}
    (h : f.app ⊤ (1 : Γ(X, ⊤)) = g.app ⊤ (1 : Γ(X, ⊤))) : f = g := by
  have hone (k : unit X ⟶ M) (U : X.Opens) :
      k.app U (1 : Γ(X, U)) =
        M.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (k.app ⊤ (1 : Γ(X, ⊤))) := by
    have hk := PresheafOfModules.naturality_apply k.val
      (homOfLE (show U ≤ ⊤ from le_top)).op (1 : Γ(X, ⊤))
    change k.app U (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op 1) =
      M.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op
        (k.app ⊤ (1 : Γ(X, ⊤))) at hk
    simpa only [map_one] using hk
  have hmul (k : unit X ⟶ M) (U : X.Opens) (r : Γ(X, U)) :
      k.app U r = r • k.app U (1 : Γ(X, U)) := by
    have hk := (k.val.app (Opposite.op U)).hom.map_smul r (1 : Γ(X, U))
    change k.app U (r * (1 : Γ(X, U))) = r • k.app U (1 : Γ(X, U)) at hk
    simpa only [mul_one] using hk
  ext U r
  rw [hmul f U r, hmul g U r, hone f U, hone g U, h]

end HodgeLean.Foundations.Curves.Picard.LineBundles
