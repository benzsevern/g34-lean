module

public import HodgeLean.Foundations.Library.Hilbert.HilbertProjectiveChartsDefs
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-! # The standard charts of a projective family over an affine open are affine (H-hilb U9)

First conjunct of `chartOpen_affinePresentation`. A product of affine opens in a fibre product
over an affine base is affine (`isAffineOpen_pullback_fst_preimage_inf_snd_preimage`). The family
`Z ⊂ A ×_S H` is a closed subscheme of `H ×_ℤ ℙᵈ_ℤ` (through `A ⊂ ℙᵈ_S` and
`ℙᵈ_S ×_S H = H ×_ℤ ℙᵈ_ℤ`), and the chart `W i = Z_U ∩ D₊(x_i)` is the preimage of
`U ×_ℤ D₊(x_i)`; so `W i` is affine (`chartOpen_isAffineOpen`).
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency.types false in
/-- In a fibre product over an affine scheme, the product of two affine opens is affine. -/
theorem isAffineOpen_pullback_fst_preimage_inf_snd_preimage {X Y T : Scheme.{0}} [IsAffine T]
    (f : X ⟶ T) (g : Y ⟶ T) {U : X.Opens} (hU : IsAffineOpen U) {V : Y.Opens}
    (hV : IsAffineOpen V) :
    IsAffineOpen (pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V) := by
  have : IsAffine U := hU
  have : IsAffineHom (pullback.snd (U.ι ≫ f) g) :=
    MorphismProperty.pullback_snd _ _ (inferInstance : IsAffineHom (U.ι ≫ f))
  let j := pullback.snd U.ι (pullback.fst f g)
  have hrange : j.opensRange = pullback.fst f g ⁻¹ᵁ U := by
    simp only [j, Scheme.Hom.opensRange_pullbackSnd, Scheme.Opens.opensRange_ι]
  have hpre : j ⁻¹ᵁ (pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V) =
      (pullbackRightPullbackFstIso f g U.ι).hom ⁻¹ᵁ (pullback.snd (U.ι ≫ f) g ⁻¹ᵁ V) := by
    have h1 : j ⁻¹ᵁ (pullback.fst f g ⁻¹ᵁ U) = ⊤ := by
      rw [← Scheme.Hom.comp_preimage, ← pullback.condition, Scheme.Hom.comp_preimage,
        Scheme.Opens.ι_preimage_self, Scheme.Hom.preimage_top]
    have h2 : j ⁻¹ᵁ (pullback.snd f g ⁻¹ᵁ V) =
        (pullbackRightPullbackFstIso f g U.ι).hom ⁻¹ᵁ (pullback.snd (U.ι ≫ f) g ⁻¹ᵁ V) := by
      rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage,
        pullbackRightPullbackFstIso_hom_snd]
    rw [Scheme.Hom.preimage_inf, h1, h2, top_inf_eq]
  have hj : IsAffineOpen (j ⁻¹ᵁ (pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V)) := by
    rw [hpre]
    exact (hV.preimage (pullback.snd (U.ι ≫ f) g)).preimage_of_isIso _
  have himage := (j.isAffineOpen_iff_of_isOpenImmersion).mpr hj
  rwa [j.image_preimage_eq_opensRange_inf, hrange, inf_eq_right.mpr inf_le_left] at himage

section Charts

variable {S A H : Scheme.{0}} (p : A ⟶ S) [IsProjective p] (h : H ⟶ S)
  (Z : (pullback p h).IdealSheafData) (U : H.affineOpens)

set_option backward.isDefEq.respectTransparency false in
/-- The family `Z ⊂ A ×_S H` embeds as a closed subscheme of `H ×_ℤ ℙᵈ_ℤ`, compatibly with the
projection to `H` and the map `chartProjMap` to `ℙᵈ_ℤ`. -/
theorem exists_chartClosedEmbedding :
    ∃ g : Z.subscheme ⟶ pullback (h ≫ terminal.from S) (terminal.from (Proj
        (ComplexProjectiveSpace.UniversalGrading (chartPresentation p).ambientDimension))),
      IsClosedImmersion g ∧ g ≫ pullback.fst _ _ = Z.subschemeι ≫ pullback.snd p h ∧
        g ≫ pullback.snd _ _ = chartProjMap p h Z := by
  let P := chartPresentation p
  let a := terminal.from S
  let b := terminal.from (Proj (ComplexProjectiveSpace.UniversalGrading P.ambientDimension))
  have hp : p = P.immersion ≫ pullback.fst a b := P.immersion_toBase.symm
  let φ : pullback p h ⟶ pullback P.immersion (pullback.fst (pullback.fst a b) h) :=
    (pullback.congrHom hp rfl).hom ≫ (pullbackRightPullbackFstIso (pullback.fst a b) h
      P.immersion).inv
  let g : Z.subscheme ⟶ pullback (h ≫ a) b :=
    Z.subschemeι ≫ φ ≫ pullback.snd P.immersion (pullback.fst (pullback.fst a b) h) ≫
      (pullbackSymmetry (pullback.fst a b) h).hom ≫ (pullbackRightPullbackFstIso a b h).hom
  have : IsClosedImmersion P.immersion := P.isClosedImmersion
  refine ⟨g, by dsimp only [g, φ]; infer_instance, ?_, ?_⟩
  · dsimp only [g, φ, a, b, P]
    simp only [Category.assoc, pullbackRightPullbackFstIso_hom_fst,
      pullbackSymmetry_hom_comp_fst, pullbackRightPullbackFstIso_inv_snd_snd,
      pullback.congrHom_hom, pullback.lift_snd, Category.comp_id]
  · dsimp only [g, φ, a, b, P]
    simp only [Category.assoc, pullbackRightPullbackFstIso_hom_snd,
      pullbackSymmetry_hom_comp_snd_assoc]
    rw [← pullback.condition_assoc]
    simp only [pullbackRightPullbackFstIso_inv_fst_assoc, pullback.congrHom_hom,
      pullback.lift_fst_assoc, Category.id_comp]
    rfl

/-- Every chart `W i = Z_U ∩ D₊(x_i)` of the family over an affine open is affine: it is the
preimage of the affine open `U ×_ℤ D₊(x_i)` under the closed embedding `Z → H ×_ℤ ℙᵈ_ℤ`.
Source: Hartshorne, Algebraic Geometry, GTM 52 (1977), §II.2, Prop. 2.5(b) (`D₊(x_i)` is affine),
§II.7 (`ℙⁿ_S = ℙⁿ_ℤ ×_ℤ S`) and Ex. II.3.11(b) (a closed subscheme of an affine scheme is affine)
(citation not checked against the text). -/
theorem chartOpen_isAffineOpen (i : Fin ((chartPresentation p).ambientDimension + 1)) :
    IsAffineOpen (chartOpen p h Z U i) := by
  obtain ⟨g, hg, hfst, hsnd⟩ := exists_chartClosedEmbedding p h Z
  have := hg
  have hD : IsAffineOpen (Proj.basicOpen
      (ComplexProjectiveSpace.UniversalGrading (chartPresentation p).ambientDimension) (X i)) :=
    Proj.isAffineOpen_basicOpen _ (X i) ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X _ i)) Nat.one_pos
  have hW : chartOpen p h Z U i = g ⁻¹ᵁ
      (pullback.fst (h ≫ terminal.from S) (terminal.from (Proj
          (ComplexProjectiveSpace.UniversalGrading (chartPresentation p).ambientDimension))) ⁻¹ᵁ
          U.1 ⊓
        pullback.snd (h ≫ terminal.from S) (terminal.from (Proj
          (ComplexProjectiveSpace.UniversalGrading (chartPresentation p).ambientDimension))) ⁻¹ᵁ
          Proj.basicOpen
            (ComplexProjectiveSpace.UniversalGrading (chartPresentation p).ambientDimension)
            (X i)) := by
    rw [Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hfst,
      hsnd]
    rfl
  rw [hW]
  exact (isAffineOpen_pullback_fst_preimage_inf_snd_preimage _ _ U.2 hD).preimage g

end Charts

end HodgeLean.Foundations.Library.Hilbert
