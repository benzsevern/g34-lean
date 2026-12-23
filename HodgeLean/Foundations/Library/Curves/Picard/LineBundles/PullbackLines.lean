module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.Transport

@[expose] public section

/-! # Pullback of local line frames

Local trivializations transport along the literal restriction square.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- Restricting a pulled-back module agrees with pulling back its restriction. -/
def pullbackRestrict {X Y : Scheme} (f : X ⟶ Y) (M : Y.Modules) (U : Y.Opens) :
    ((Scheme.Modules.pullback f).obj M).restrict (f ⁻¹ᵁ U).ι ≅
      (Scheme.Modules.pullback (f ∣_ U)).obj (M.restrict U.ι) :=
  (Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).app _ ≪≫
    (Scheme.Modules.pullbackComp (f ⁻¹ᵁ U).ι f).app M ≪≫
    (Scheme.Modules.pullbackCongr (morphismRestrict_ι f U).symm).app M ≪≫
    ((Scheme.Modules.pullbackComp (f ∣_ U) U.ι).app M).symm ≪≫
    (Scheme.Modules.pullback (f ∣_ U)).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app M).symm

/-- Pullback of an actual locally rank-one module sheaf. -/
def Line.pullback {X Y : Scheme} (f : X ⟶ Y) (L : Line Y) : Line X where
  module := (Scheme.Modules.pullback f).obj L.module
  trivial x := by
    obtain ⟨U, hx, ⟨e⟩⟩ := L.trivial (f x)
    refine ⟨f ⁻¹ᵁ U, hx, ⟨?_⟩⟩
    exact pullbackRestrict f L.module U ≪≫
      (Scheme.Modules.pullback (f ∣_ U)).mapIso e ≪≫ pullbackUnit (f ∣_ U)

end HodgeLean.Foundations.Curves.Picard.LineBundles
