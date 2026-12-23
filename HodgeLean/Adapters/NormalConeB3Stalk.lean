module

public import HodgeLean.Adapters.NormalConeB3Defs
public import HodgeLean.Adapters.IntersectionProductDefs

@[expose] public section

/-! # Diagonal cone coefficient: stalks of ideal sheaves

The stalk at `x` of an ideal sheaf is the image of its ideal over any one affine open through `x`.
The prime of `closure {u}` in the local ring at `z` used by `a3i_stalkIdeal` is the stalk of the
vanishing ideal sheaf of `closure {u}`.
-/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry

universe u

/-- The stalk of an ideal sheaf is computed on any affine open containing the point.
Source: Hartshorne, *Algebraic Geometry*, II, Proposition 5.9 (quasi-coherence); Mathlib,
`Scheme.IdealSheafData.map_ideal` and `exists_basicOpen_le_affine_inter`. -/
theorem a3b3_stalkIdeal_eq {X : Scheme.{u}} (K : X.IdealSheafData) {x : X} (U : X.affineOpens)
    (hx : x ∈ U.1) :
    a3b3_stalkIdeal K x = (K.ideal U).map (X.presheaf.germ U.1 x hx).hom := by
  have key : ∀ (U' : X.affineOpens) (hU' : x ∈ U'.1),
      (K.ideal U').map (X.presheaf.germ U'.1 x hU').hom =
        (K.ideal U).map (X.presheaf.germ U.1 x hx).hom := by
    intro U' hU'
    obtain ⟨f, g, hfg, hxf⟩ := exists_basicOpen_le_affine_inter U.2 U'.2 x ⟨hx, hU'⟩
    let D : X.affineOpens := ⟨X.basicOpen f, U.2.basicOpen f⟩
    have hDU : D ≤ U := X.basicOpen_le f
    have hDU' : D ≤ U' := by
      change X.basicOpen f ≤ U'.1
      rw [hfg]
      exact X.basicOpen_le g
    have e1 := K.map_ideal hDU'
    have e2 := K.map_ideal hDU
    have g1 := X.presheaf.germ_res (homOfLE hDU') x hxf
    have g2 := X.presheaf.germ_res (homOfLE hDU) x hxf
    calc (K.ideal U').map (X.presheaf.germ U'.1 x hU').hom
        = ((K.ideal U').map (X.presheaf.map (homOfLE hDU').op).hom).map
            (X.presheaf.germ D.1 x hxf).hom := by
          rw [Ideal.map_map, ← CommRingCat.hom_comp]
          exact congrArg (fun φ => Ideal.map (CommRingCat.Hom.hom φ) (K.ideal U')) g1.symm
      _ = ((K.ideal U).map (X.presheaf.map (homOfLE hDU).op).hom).map
            (X.presheaf.germ D.1 x hxf).hom := by rw [e1, e2]
      _ = (K.ideal U).map (X.presheaf.germ U.1 x hx).hom := by
          rw [Ideal.map_map, ← CommRingCat.hom_comp]
          exact congrArg (fun φ => Ideal.map (CommRingCat.Hom.hom φ) (K.ideal U)) g2
  apply le_antisymm
  · exact iSup₂_le fun U' hU' => (key U' hU').le
  · exact le_iSup₂_of_le (f := fun (U' : X.affineOpens) (hU' : x ∈ U'.1) =>
      (K.ideal U').map (X.presheaf.germ U'.1 x hU').hom) U hx le_rfl


/-- The prime of `closure {u}` in the local ring at `z` (the unit ideal when `u` does not specialize
to `z`) is the stalk at `z` of the vanishing ideal sheaf of `closure {u}`.
Source: Mathlib, `AlgebraicGeometry.Scheme.range_fromSpecStalk`,
`IsAffineOpen.isLocalization_stalk` and `PrimeSpectrum.vanishingIdeal_singleton`. -/
theorem a3b3_a3i_stalkIdeal_eq (Y : Scheme.{u}) (z u : Y) :
    a3i_stalkIdeal Y z u = a3b3_stalkIdeal (ccm3_primeIdeal Y u) z := by
  obtain ⟨_, ⟨V, hV₀, rfl⟩, hzV, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  have hV : IsAffineOpen V := hV₀
  rw [a3b3_stalkIdeal_eq _ ⟨V, hV⟩ hzV, ccm3_primeIdeal,
    Scheme.IdealSheafData.vanishingIdeal_ideal]
  let := (Y.presheaf.germ V z hzV).hom.toAlgebra
  have := hV.isLocalization_stalk ⟨z, hzV⟩
  set Pz := hV.primeIdealOf ⟨z, hzV⟩
  unfold a3i_stalkIdeal
  split_ifs with h
  · have hp := Classical.choose_spec h
    set p := Classical.choose h
    rw [← hV.fromSpecStalk_eq_fromSpecStalk hzV] at hp
    change (Spec.map (Y.presheaf.germ V z hzV) ≫ hV.fromSpec) _ = u at hp
    rw [Scheme.Hom.comp_apply] at hp
    set q := Spec.map (Y.presheaf.germ V z hzV) p
    have hcl : hV.fromSpec ⁻¹' closure {u} = closure {q} := by
      rw [← hp, ← Set.image_singleton,
        hV.fromSpec.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image]
    change p.asIdeal = Ideal.map (algebraMap Γ(Y, V) (Y.presheaf.stalk z))
      (PrimeSpectrum.vanishingIdeal (hV.fromSpec ⁻¹' closure {u}))
    have e := (congrArg PrimeSpectrum.vanishingIdeal hcl).trans
      ((PrimeSpectrum.vanishingIdeal_closure _).trans (PrimeSpectrum.vanishingIdeal_singleton q))
    refine Eq.trans ?_ (congrArg (Ideal.map (algebraMap Γ(Y, V) (Y.presheaf.stalk z))) e.symm)
    exact (IsLocalization.map_under Pz.asIdeal.primeCompl _ p.asIdeal).symm
  · symm
    change Ideal.map (algebraMap Γ(Y, V) (Y.presheaf.stalk z))
      (PrimeSpectrum.vanishingIdeal (hV.fromSpec ⁻¹' closure {u})) = ⊤
    by_contra hne
    have hle : (PrimeSpectrum.vanishingIdeal (hV.fromSpec ⁻¹' closure {u}) : Set Γ(Y, V)) ⊆
        (Pz.asIdeal.primeCompl : Set Γ(Y, V))ᶜ := by
      by_contra hns
      exact hne (IsLocalization.map_eq_top_of_not_subset (M := Pz.asIdeal.primeCompl)
        (S := Y.presheaf.stalk z) hns)
    have hmem : Pz ∈ PrimeSpectrum.zeroLocus
        (PrimeSpectrum.vanishingIdeal (hV.fromSpec ⁻¹' closure {u}) : Set Γ(Y, V)) := by
      intro a ha
      have := hle ha
      simpa [Ideal.primeCompl] using this
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure] at hmem
    replace hmem := (isClosed_closure.preimage hV.fromSpec.continuous).closure_subset hmem
    have hz : z ∈ closure {u} := by
      have : hV.fromSpec Pz = z := hV.fromSpec_primeIdealOf ⟨z, hzV⟩
      exact this ▸ hmem
    apply h
    have hr : u ∈ Set.range (Y.fromSpecStalk z) := by
      rw [Scheme.range_fromSpecStalk]
      exact specializes_iff_mem_closure.2 hz
    exact hr

end HodgeLean.Adapters
