module

public import HodgeLean.Adapters.NormalConeB2Sub
public import HodgeLean.Adapters.NormalConeB2Punctured
public import HodgeLean.Adapters.NormalConeB2Cycle

@[expose] public section

/-! # Specialization of a subvariety

For a closed subscheme `K` of `X`, a family `DV` of `K` along `I.comap ι` and a map `f` of
families over `X` and the line, the scheme-theoretic inverse image of `K` in the punctured
family of `X` is the punctured family of `K`, by the product description of both punctured
families. That punctured family is scheme-theoretically dense in `DV.M`, so the closure ideal
of `K` is the kernel of `f`. The zero fibre of `DV` is the base change of `f` to the zero fibre,
so the zero fibre of the closure is the zero fibre of `DV`.
-/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry

universe u

/-- Precomposition with a scheme-theoretically dominant quasi-compact map does not change the
kernel.
Source: Mathlib, `AlgebraicGeometry.Scheme.IdealSheafData.map_ker` and
`AlgebraicGeometry.Scheme.Hom.ker_eq_bot`. -/
theorem a3b2_ker_comp_of_dominant {X Y Z : Scheme.{u}} (g : X ⟶ Y) (f : Y ⟶ Z)
    [IsSchemeTheoreticallyDominant g] [QuasiCompact g] : (g ≫ f).ker = f.ker := by
  rw [← Scheme.IdealSheafData.map_ker, g.ker_eq_bot, Scheme.IdealSheafData.map_bot]

/-- The kernel of a base change of a closed immersion, from a pullback square.
Source: Mathlib, `AlgebraicGeometry.Scheme.IdealSheafData.ker_fst_of_isClosedImmersion`. -/
theorem a3b2_ker_of_isPullback {P X Y Z : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} [IsClosedImmersion g] (h : IsPullback fst snd f g) :
    fst.ker = g.ker.comap f ∧ IsClosedImmersion fst := by
  rw [← h.isoPullback_hom_fst]
  exact ⟨by rw [Scheme.Hom.ker_comp_of_isIso,
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion], inferInstance⟩

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} (D : A3b2Deformation k X p I) {K : X.IdealSheafData}
    (DV : A3b2Deformation k K.subscheme (K.subschemeι ≫ p) (I.comap K.subschemeι))

/-- A map of families over `X` and the line is the glued closed immersion.
Source: theorem `a3b2_hom_ext`. -/
theorem a3b2_eq_subMap (f : DV.M ⟶ D.M) (hX : f ≫ D.toX = DV.toX ≫ K.subschemeι)
    (hL : f ≫ D.toLine = DV.toLine) : f = a3b2_subMap D DV := by
  haveI : Flat (f ≫ D.toLine) := hL ▸ a3b2_flat_toLine DV
  exact a3b2_hom_ext D _ _ (hX.trans (a3b2_subMap_toX D DV).symm)
    (hL.trans (a3b2_subMap_toLine D DV).symm)

/-- The product of `K` with the punctured line is the base change of `K` to `X ×ₖ (𝔸¹ ∖ 0)`.
Source: Mathlib, `CategoryTheory.IsPullback.of_right`. -/
theorem a3b2_isPullback_product :
    IsPullback (pullback.map (K.subschemeι ≫ p) (a3b2_puncturedToBase k) p
        (a3b2_puncturedToBase k) K.subschemeι (𝟙 _) (𝟙 _) (by simp) (by simp))
      (pullback.fst _ _) (pullback.fst _ _) K.subschemeι := by
  have s : IsPullback (pullback.map (K.subschemeι ≫ p) (a3b2_puncturedToBase k) p
      (a3b2_puncturedToBase k) K.subschemeι (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
        pullback.snd p (a3b2_puncturedToBase k))
      (pullback.fst _ _) (a3b2_puncturedToBase k) (K.subschemeι ≫ p) := by
    rw [pullback.lift_snd, Category.comp_id]
    exact (IsPullback.of_hasPullback _ _).flip
  exact IsPullback.of_right s (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback _ _).flip

/-- The map of punctured families induced by a map of families.
Source: Fulton, *Intersection Theory*, second edition, §5.2. -/
def a3b2_puncturedMap (f : DV.M ⟶ D.M) (hL : f ≫ D.toLine = DV.toLine) :
    a3b2_puncturedFamily DV ⟶ a3b2_puncturedFamily D :=
  pullback.map DV.toLine (a3b2_punctured k) D.toLine (a3b2_punctured k) f (𝟙 _) (𝟙 _)
    (by rw [hL, Category.comp_id]) (by rw [Category.id_comp, Category.comp_id])

/-- The punctured family of `K` is the scheme-theoretic inverse image of `K` in the punctured
family of `X`.
Source: Fulton, *Intersection Theory*, second edition, §5.2; theorems
`a3b2_punctured_isIso'` and `a3b2_isPullback_product`. -/
theorem a3b2_isPullback_punctured (f : DV.M ⟶ D.M) (hX : f ≫ D.toX = DV.toX ≫ K.subschemeι)
    (hL : f ≫ D.toLine = DV.toLine) :
    IsPullback (a3b2_puncturedMap D DV f hL) (pullback.fst _ _ ≫ DV.toX)
      (pullback.fst _ _ ≫ D.toX) K.subschemeι := by
  haveI := a3b2_punctured_isIso' DV
  haveI := a3b2_punctured_isIso' D
  refine (a3b2_isPullback_product (k := k) (p := p) (K := K)).of_iso'
    (asIso (a3b2_puncturedComparison DV)) (asIso (a3b2_puncturedComparison D))
    (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · apply pullback.hom_ext
    · simp only [asIso_hom, Category.assoc, a3b2_puncturedComparison, a3b2_puncturedMap,
        pullback.lift_fst, pullback.lift_fst_assoc]
      rw [hX]
    · simp only [asIso_hom, Category.assoc, a3b2_puncturedComparison, a3b2_puncturedMap,
        pullback.lift_snd, pullback.lift_snd_assoc, Category.comp_id]
  · simp [a3b2_puncturedComparison]
  · simp [a3b2_puncturedComparison]
  · simp

/-- The closure ideal of a closed subscheme is the kernel of a map of families.
Source: Fulton, *Intersection Theory*, second edition, §5.2; theorems
`a3b2_isPullback_punctured` and `a3b2_puncturedDense'`. -/
theorem a3b2_closure_ker (f : DV.M ⟶ D.M) (hX : f ≫ D.toX = DV.toX ≫ K.subschemeι)
    (hL : f ≫ D.toLine = DV.toLine) :
    ((K.comap (pullback.fst D.toLine (a3b2_punctured k) ≫ D.toX)).subschemeι ≫
      pullback.fst D.toLine (a3b2_punctured k)).ker = f.ker := by
  obtain ⟨hker, hci⟩ := a3b2_ker_of_isPullback (a3b2_isPullback_punctured D DV f hX hL)
  rw [Scheme.IdealSheafData.ker_subschemeι] at hker
  rw [← hker]
  change ((a3b2_puncturedMap D DV f hL).imageι ≫ _).ker = _
  rw [← Scheme.Hom.ker_comp_of_isIso (a3b2_puncturedMap D DV f hL).toImage, ← Category.assoc,
    Scheme.Hom.toImage_imageι, a3b2_puncturedMap, pullback.lift_fst]
  haveI := a3b2_puncturedDense' DV
  exact a3b2_ker_comp_of_dominant _ _

/-- The zero fibre of a subscheme family is the base change of the map of families to the
zero fibre.
Source: Mathlib, `CategoryTheory.IsPullback.of_right`. -/
theorem a3b2_isPullback_zeroFibre (f : DV.M ⟶ D.M) (hL : f ≫ D.toLine = DV.toLine) :
    IsPullback (a3b2_zeroFibreMap DV f hL) (pullback.fst _ _) (pullback.fst _ _) f := by
  have s : IsPullback (a3b2_zeroFibreMap DV f hL ≫ pullback.snd D.toLine (a3b2_point k 0))
      (pullback.fst _ _) (a3b2_point k 0) (f ≫ D.toLine) := by
    rw [a3b2_zeroFibreMap, pullback.lift_snd, Category.comp_id, hL]
    exact (IsPullback.of_hasPullback _ _).flip
  exact IsPullback.of_right s (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback _ _).flip

/-- The zero fibre of the closure ideal is the kernel of the map of zero fibres, which is a
closed immersion.
Source: Fulton, *Intersection Theory*, second edition, §5.2; theorems `a3b2_closure_ker` and
`a3b2_isPullback_zeroFibre`. -/
theorem a3b2_zeroClosure_ker (x : X) {DV : A3b2Deformation k (ccm3_primeIdeal X x).subscheme
      ((ccm3_primeIdeal X x).subschemeι ≫ p) (I.comap (ccm3_primeIdeal X x).subschemeι)}
    (f : DV.M ⟶ D.M) (hX : f ≫ D.toX = DV.toX ≫ (ccm3_primeIdeal X x).subschemeι)
    (hL : f ≫ D.toLine = DV.toLine) :
    a3b2_zeroClosureIdeal D x = (a3b2_zeroFibreMap DV f hL).ker ∧
      IsClosedImmersion (a3b2_zeroFibreMap DV f hL) := by
  haveI : IsClosedImmersion f := by
    rw [a3b2_eq_subMap D DV f hX hL]
    exact a3b2_subMap_isClosedImmersion D DV
  obtain ⟨hker, hci⟩ := a3b2_ker_of_isPullback (a3b2_isPullback_zeroFibre D DV f hL)
  refine ⟨?_, hci⟩
  rw [hker, a3b2_zeroClosureIdeal, a3b2_closureIdeal, a3b2_closure_ker D DV f hX hL]

end HodgeLean.Adapters
