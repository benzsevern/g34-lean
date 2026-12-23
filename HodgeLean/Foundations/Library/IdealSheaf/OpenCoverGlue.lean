module
-- shake: keep-all

public import HodgeLean.Foundations.Library.IdealSheaf.OpenCoverGlueProofs

/-! # Ideal sheaves glue along open covers

For an open cover `𝒰` of a scheme `X`:
* two ideal sheaves on `X` with the same pullback to every member of `𝒰` are equal
  (`idealSheafData_eq_of_comap_openCover`, with proof here);
* ideal sheaves on the members of `𝒰` whose pullbacks to the pairwise fibre products agree are
  the pullbacks of one ideal sheaf on `X` (`idealSheafData_exists_comap_openCover`).

Scope: arbitrary schemes and arbitrary open covers (no affineness, finiteness or Noetherian
assumption). Pullback is `Scheme.IdealSheafData.comap`, the ideal of the scheme-theoretic
preimage. This is the gluing input for `fixedHilbertPresheaf_isZariskiSheaf`.
-/

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeLean.Foundations.Library.IdealSheaf

/-- An ideal sheaf is determined by its pullbacks to the members of an open cover.
Source: Hartshorne, Algebraic Geometry (GTM 52, 1977), Ch. II, §1, the sheaf axiom (4) of the
definition of a sheaf, applied to the ideal sheaf; citation not checked against the text. -/
theorem idealSheafData_eq_of_comap_openCover {X : Scheme.{u}} (𝒰 : X.OpenCover)
    {I I' : X.IdealSheafData} (h : ∀ i, I.comap (𝒰.f i) = I'.comap (𝒰.f i)) : I = I' := by
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (ι := Σ i : 𝒰.I₀, (𝒰.X i).affineOpens)
    (fun k => ⟨𝒰.f k.1 ''ᵁ k.2.1, k.2.2.image_of_isOpenImmersion (𝒰.f k.1)⟩) ?_ ?_
  · rw [eq_top_iff]
    rintro x -
    obtain ⟨y, hy⟩ := 𝒰.covers x
    have hy' : y ∈ (⊤ : (𝒰.X (𝒰.idx x)).Opens) := trivial
    rw [← iSup_affineOpens_eq_top] at hy'
    obtain ⟨V, hyV⟩ := TopologicalSpace.Opens.mem_iSup.mp hy'
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨𝒰.idx x, V⟩, ⟨y, hyV, hy⟩⟩
  · rintro ⟨i, V⟩
    have e₁ := Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I (𝒰.f i) V
    have e₂ := Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I' (𝒰.f i) V
    rw [h i] at e₁
    refine Ideal.comap_injective_of_surjective _ ?_ (e₁.symm.trans e₂)
    intro r
    exact ⟨((𝒰.f i).appIso V).hom.hom r, by simp⟩

/-- Ideal sheaves on the members of an open cover that agree on the pairwise overlaps are the
pullbacks of one ideal sheaf on the whole scheme.
Source: Hartshorne, Algebraic Geometry (GTM 52, 1977), Ch. II, Ex. 1.22 (glueing sheaves),
with quasi-coherence local (Ch. II, §5); citation not checked against the text. -/
theorem idealSheafData_exists_comap_openCover {X : Scheme.{u}} (𝒰 : X.OpenCover)
    (J : ∀ i, (𝒰.X i).IdealSheafData)
    (hJ : ∀ i j, (J i).comap (pullback.fst (𝒰.f i) (𝒰.f j)) =
      (J j).comap (pullback.snd (𝒰.f i) (𝒰.f j))) :
    ∃ I : X.IdealSheafData, ∀ i, I.comap (𝒰.f i) = J i :=
  idealSheafData_exists_comap_openCover_aux 𝒰 J hJ

example {X : Scheme.{u}} (𝒰 : X.OpenCover) (J : ∀ i, (𝒰.X i).IdealSheafData)
    (hJ : ∀ i j, (J i).comap (pullback.fst (𝒰.f i) (𝒰.f j)) =
      (J j).comap (pullback.snd (𝒰.f i) (𝒰.f j))) :
    ∃! I : X.IdealSheafData, ∀ i, I.comap (𝒰.f i) = J i := by
  obtain ⟨I, hI⟩ := idealSheafData_exists_comap_openCover 𝒰 J hJ
  exact ⟨I, hI, fun I' hI' => idealSheafData_eq_of_comap_openCover 𝒰 fun i => (hI' i).trans (hI i).symm⟩

#print axioms idealSheafData_eq_of_comap_openCover
#print axioms idealSheafData_exists_comap_openCover

end HodgeLean.Foundations.Library.IdealSheaf
