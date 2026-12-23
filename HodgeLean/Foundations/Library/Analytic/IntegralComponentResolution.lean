module

public import HodgeLean.Foundations.Library.Analytic.Analytification
public import HodgeLean.Foundations.Library.Mathlib.ZmtIsoDefs
import HodgeLean.Foundations.Motives.ComponentResolutionIntegrality
import HodgeLean.Ported.Hironaka.Resolution.Algebraic.Kol07.Thm36.Theorem36
import HodgeLean.Ported.Hironaka.Scheme.Resolution.Basic
import HodgeLean.Ported.Hironaka.Scheme.Snc.RelativeDimensionConstant
import HodgeLean.Ported.Hironaka.Scheme.BlowUpSequence.Triple

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint

namespace HodgeLean.Foundations.Analytic

/-- A resolution over the complex numbers with the map to its integral component retained. -/
structure IntegralComponentResolution (Z : Over (Spec ↧ℂ)) where
  source : Over (Spec ↧ℂ)
  map : source ⟶ Z
  dim : ℕ
  integral : IsIntegral source.left
  targetIntegral : IsIntegral Z.left
  smooth : SmoothOfRelativeDimension dim source.hom
  locallyOfFiniteType : LocallyOfFiniteType source.hom
  quasiCompact : QuasiCompact source.hom
  separated : IsSeparated source.hom
  proper : IsProper map.left
  denseIso : ∃ U : Z.left.Opens, Dense (U : Set Z.left) ∧ IsIso (map.left ∣_ U)
  birational : @zmtiso_IsBirational _ _ integral targetIntegral map.left
  lifts : Function.Surjective (Point.map map)

private theorem birational_of_denseIso {Y Z : Scheme.{0}} [IsIntegral Y] [IsIntegral Z]
    (f : Y ⟶ Z) (U : Z.Opens) (hU : Dense (U : Set Z)) [IsIso (f ∣_ U)] :
    zmtiso_IsBirational f := by
  obtain ⟨z, hz⟩ := hU.nonempty
  let : Nonempty U.toScheme := ⟨⟨z, hz⟩⟩
  let : Nonempty (f ⁻¹ᵁ U) := ⟨inv (f ∣_ U) (⟨z, hz⟩ : U.toScheme)⟩
  let y := genericPoint (f ⁻¹ᵁ U).toScheme
  have hy : (f ⁻¹ᵁ U).ι y = genericPoint Y := genericPoint_eq_of_isOpenImmersion _
  refine ⟨?_, ?_⟩
  · rw [← hy, ← Scheme.Hom.comp_apply, ← morphismRestrict_ι, Scheme.Hom.comp_apply]
    rw [show (f ∣_ U) y = genericPoint U.toScheme from genericPoint_eq_of_isOpenImmersion _]
    exact genericPoint_eq_of_isOpenImmersion U.ι
  · have hcomp : IsIso (((f ⁻¹ᵁ U).ι ≫ f).stalkMap y) := by
      rw [← morphismRestrict_ι, Scheme.Hom.stalkMap_comp]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _
        (IsOpenImmersion.instIsIsoCommRingCatStalkMap U.ι _)
        (((isIso_iff_isIso_stalkMap (f ∣_ U)).mp inferInstance).2 y)
    rw [Scheme.Hom.stalkMap_comp] at hcomp
    rw [← hy]
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _
      (IsOpenImmersion.instIsIsoCommRingCatStalkMap _ y) hcomp

private def resolutionOfDenseIso {Z Y : Over (Spec ↧ℂ)} (p : Y ⟶ Z) (d : ℕ)
    (hd : SmoothOfRelativeDimension d Y.hom)
    [IsIntegral Z.left] [IsIntegral Y.left] [LocallyOfFiniteType Y.hom]
    [QuasiCompact Y.hom] [IsSeparated Y.hom] [IsProper p.left]
    (hiso : ∃ U : Z.left.Opens, Dense (U : Set Z.left) ∧ IsIso (p.left ∣_ U)) :
    IntegralComponentResolution Z := by
  haveI : IsDominant p.left := by
    obtain ⟨U, hU, hi⟩ := hiso
    let := hi
    refine ⟨hU.mono ?_⟩
    intro z hz
    obtain ⟨y, hy⟩ := (p.left ∣_ U).surjective ⟨z, hz⟩
    exact ⟨y.val, (morphismRestrict_base_coe p.left U y).symm.trans (congrArg Subtype.val hy)⟩
  have hbirational : zmtiso_IsBirational p.left := by
    obtain ⟨U, hU, hi⟩ := hiso
    let := hi
    exact birational_of_denseIso p.left U hU
  exact ⟨Y, p, d, inferInstance, inferInstance, hd, inferInstance, inferInstance,
    inferInstance, inferInstance, hiso, hbirational, f4_map_surjective p⟩

/-- Resolve an integral separated finite-type scheme over ℂ. Specialize the field
parameter of the port to `k := ℂ`, using the usual `Field ℂ` and `CharZero ℂ`
instances (`Theorem36.lean:261–263`). The dense-open isomorphism identifies the
generic points and induces an isomorphism of their stalks, giving the
`zmtiso_IsBirational` certificate required by `ResolvedWords.resolvesComponent`.
Source: Hironaka, *Resolution of singularities of an algebraic variety over a
field of characteristic zero* (1964), Main Theorem I, p. 132, via Kollár,
*Resolution of Singularities — Seattle Lecture* (arXiv:math/0508332v3, 2007), Theorem 27
(checked against source), ported as `AlgebraicGeometry.exists_strong_resolution`.
Use: G34 v1.5, §6, Lemma 6.1 `lem:locus`, TeX lines 359 and 361. -/
theorem exists_integralComponentResolution (Z : Over (Spec ↧ℂ)) [IsIntegral Z.left]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom] :
    Nonempty (IntegralComponentResolution Z) := by
  let A : AlgScheme ℂ := AlgScheme.ofHom Z.hom inferInstance inferInstance
  have : IsNoetherian Z.left := Z.hom.isNoetherian_of_field
  obtain ⟨S, hS⟩ := exists_strong_resolution (k := ℂ) A
  let Y : Over (Spec ↧ℂ) := Over.mk (S.composite ≫ Z.hom)
  let p : Y ⟶ Z := Over.homMk S.composite
  have : IsProper S.composite := S.isProper_composite
  have : IsIntegral S.last :=
    HodgeLean.Foundations.Motives.component_resolution_sequence_integral_of_dense_iso
      S hS.exists_dense_isIso
  have : Smooth (S.composite ≫ Z.hom) := hS.smooth
  obtain ⟨d, hd⟩ := exists_smoothOfRelativeDimension_of_preconnectedSpace
    (S.composite ≫ Z.hom)
  have : IsIntegral Y.left := ‹IsIntegral S.last›
  have : IsProper p.left := ‹IsProper S.composite›
  have : LocallyOfFiniteType Y.hom :=
    inferInstanceAs (LocallyOfFiniteType (S.composite ≫ Z.hom))
  have : QuasiCompact Y.hom := inferInstanceAs (QuasiCompact (S.composite ≫ Z.hom))
  have : IsSeparated Y.hom := inferInstanceAs (IsSeparated (S.composite ≫ Z.hom))
  exact ⟨resolutionOfDenseIso p d hd hS.exists_dense_isIso⟩

#print axioms exists_integralComponentResolution

end HodgeLean.Foundations.Analytic
