module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeLean.Foundations.Library.Hilbert.SlotFibreIdeal

universe u

/-- The fibre at `σ` of the ideal pulled back along a slot over the base agrees, via
the pullback pasting isomorphism, with the original ideal restricted to `σ ≫ slot`.
Source: G34 v1.5, §6, proof of Lemma 6.1 (`lem:locus`), TeX line 359 (checked against source). -/
theorem comap_fibre_of_slot {X M H S P : Scheme.{u}}
    (f : X ⟶ M) (b : H ⟶ M) (g : S ⟶ M) (slot : S ⟶ H) (hslot : slot ≫ b = g)
    (σ : P ⟶ S) (J : (pullback f b).IdealSheafData) :
    let e := pullbackLeftPullbackSndIso f g σ ≪≫
      pullback.congrHom rfl ((Category.assoc σ slot b).trans (congrArg (σ ≫ ·) hslot)).symm ≪≫
      (pullbackLeftPullbackSndIso f b (σ ≫ slot)).symm
    let map := pullback.map f g f b (𝟙 X) slot (𝟙 M)
      (by simp only [Category.id_comp, Category.comp_id]) (by rw [Category.comp_id, hslot])
    (J.comap map).comap (pullback.fst (pullback.snd f g) σ) =
      (J.comap (pullback.fst (pullback.snd f b) (σ ≫ slot))).comap e.hom := by
  intro e map
  have hmap : pullback.fst (pullback.snd f g) σ ≫ map =
      e.hom ≫ pullback.fst (pullback.snd f b) (σ ≫ slot) := by
    apply pullback.hom_ext
    · simp only [map, e, Iso.trans_hom, Iso.symm_hom, Category.assoc, pullback.congrHom_hom,
        pullback.map, pullback.lift_fst, Category.comp_id, pullbackLeftPullbackSndIso_inv_fst,
        pullbackLeftPullbackSndIso_hom_fst]
    · simp only [map, e, Iso.trans_hom, Iso.symm_hom, Category.assoc, pullback.congrHom_hom,
        pullback.map, pullback.lift_snd, pullback.lift_snd_assoc, Category.comp_id,
        pullbackLeftPullbackSndIso_inv_fst_snd, pullbackLeftPullbackSndIso_hom_snd_assoc,
        pullback.condition_assoc (f := pullback.snd f g) (g := σ)]
  simp only [← Scheme.IdealSheafData.comap_comp, hmap]

#print axioms comap_fibre_of_slot

end HodgeLean.Foundations.Library.Hilbert.SlotFibreIdeal
