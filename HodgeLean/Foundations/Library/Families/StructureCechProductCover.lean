module

import HodgeLean.Foundations.Library.Families.StructureCechProductDefs
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_isAffineOpen_pullback_fst_preimage_inf_snd_preimage

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace HodgeLean.Foundations.Library.Families.StructureCechProductCover

private noncomputable def productCover {S X Y P : Scheme.{u}} [IsAffine S]
    {f : X ⟶ S} {g : Y ⟶ S} {p : P ⟶ X} {q : P ⟶ Y} (sq : IsPullback p q f g)
    (K : X.OrderedAffineCover) (L : Y.OrderedAffineCover) : P.OrderedAffineCover where
  ι := K.ι ×ₗ L.ι
  instFintype := inferInstanceAs (Fintype (K.ι × L.ι))
  instLinearOrder := inferInstance
  U ab := p ⁻¹ᵁ K.U (ofLex ab).1 ⊓ q ⁻¹ᵁ L.U (ofLex ab).2
  isAffineOpen ab := by
    have ha := isAffineOpen_pullback_fst_preimage_inf_snd_preimage f g
      (K.isAffineOpen (ofLex ab).1) (L.isAffineOpen (ofLex ab).2)
    simpa only [Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage,
      sq.isoPullback_hom_fst, sq.isoPullback_hom_snd] using ha.preimage sq.isoPullback.hom
  iSup_eq_top := by
    apply top_unique
    intro x _
    have hx : p x ∈ ⨆ a, K.U a := by rw [K.iSup_eq_top]; trivial
    have hy : q x ∈ ⨆ b, L.U b := by rw [L.iSup_eq_top]; trivial
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hx
    obtain ⟨b, hb⟩ := Opens.mem_iSup.mp hy
    exact Opens.mem_iSup.mpr ⟨toLex (a, b), ha, hb⟩

#print axioms productCover

end HodgeLean.Foundations.Library.Families.StructureCechProductCover
