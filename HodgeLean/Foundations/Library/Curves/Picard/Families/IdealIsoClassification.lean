module

public import HodgeLean.Foundations.Library.Curves.Picard.Families.Defs

@[expose] public section

/-! # Literal ideal classification equations across ambient scheme isomorphisms
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.Families
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000

theorem ideal_comap_iso_eq_iff {X Y : Scheme} (e : X ≅ Y)
    (I : Y.IdealSheafData) (J : X.IdealSheafData) :
    I.comap e.hom = J ↔ I = J.comap e.inv := by
  constructor
  · intro h
    have hh := congrArg (fun K => K.comap e.inv) h
    simpa only [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id,
      Scheme.IdealSheafData.comap_id] using hh
  · intro h
    rw [h, ← Scheme.IdealSheafData.comap_comp, Iso.hom_inv_id,
      Scheme.IdealSheafData.comap_id]

end HodgeLean.Foundations.Curves.Picard.Families
