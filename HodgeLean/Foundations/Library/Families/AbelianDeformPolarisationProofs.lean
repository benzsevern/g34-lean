module

public import HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationDefs
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import HodgeLean.Foundations.LefschetzOneOne.AnalyticDefs
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomology
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyAlgebraDegreeOne
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyCechSupport
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyCoordinates
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyVanishing
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyVanishingDefs
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_GeometricallyIrreducible_geometricallyConnected
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_orderedAffineCover_card_eq
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_grpObj_eq
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_smoothOfRelativeDimension_of_smooth
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationCartier
import HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationRosatiDual
import HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationStabilizer
import HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationAmpleInjective
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_bijective_specIso_inv_comp_appTop_of_isPullback
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_isClosedImmersion_forall_iff_isInStabilizer
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_isClosedImmersion_isFinite_forall_iff_isInStabilizer_of_eulerChar_ne_zero
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_tensorPow

/-! Auxiliary statements for the closed-fibre polarisation calculation. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory GoodReductionJacobian
open HodgeLean.Foundations.Library.Families.AbelianDeformCohomology (CechPullback structureCech)
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObj (IsAmpleBySections)
open HodgeLean.Foundations.LefschetzOneOne (holomorphicSheaf)

namespace HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation

universe u

theorem translation_stabilizer_closedImmersion_projectiveLinear_aux
    {k : Type} [Field k] [IsAlgClosed k]
    (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (hcomm : G.IsCommutative)
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]
    (L : X.left.Modules) (hInv : Scheme.Modules.IsInvertible L)
    (hAmp : IsAmpleBySections L X.hom)
    {S : Scheme.{0}} (i : S ⟶ X.left)
    (hi : IsClosedImmersion i) (hrep : RepresentsStabilizer G L i) :
    IsAffine S := by
  have : GeometricallyConnected X.hom := GeometricallyIrreducible.geometricallyConnected X.hom
  have hA : AbelianSchemePropertyBundle k X.hom :=
    ⟨inferInstance, inferInstance, X.hom.isConnected_preimage_singleton, ⟨G⟩⟩
  obtain ⟨n, -, hCI⟩ := hAmp
  have hInvn : Scheme.Modules.IsInvertible (L.tensorPow n) := hInv.tensorPow n
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨𝒦⟩ : Nonempty X.left.OrderedAffineCover := by
    classical
    let 𝒱 := X.left.affineCover.finiteSubcover
    exact ⟨Scheme.OrderedAffineCover.mk (ι := 𝒱.I₀)
      (instLinearOrder :=
        LinearOrder.lift' (Fintype.equivFin 𝒱.I₀) (Fintype.equivFin 𝒱.I₀).injective)
      (U := fun j => (𝒱.f j).opensRange)
      (isAffineOpen := fun j => isAffineOpen_opensRange (𝒱.f j))
      (iSup_eq_top := 𝒱.iSup_opensRange)⟩
  obtain ⟨KL, ι, hι, hfin, hKL⟩ :=
    RelativeGroupLaw.exists_isClosedImmersion_isFinite_forall_iff_isInStabilizer_of_eulerChar_ne_zero
      k G hA (L.tensorPow n) hInvn 𝒦
      (eulerChar_ne_zero_of_closedImmersionBySections k X.hom G hcomm hA (L.tensorPow n) hInvn
        hCI 𝒦)
  have hstab : G.IsInStabilizer L (i ≫ X.hom) ⟨i, rfl⟩ :=
    (hrep S (i ≫ X.hom) ⟨i, rfl⟩).2 ⟨𝟙 S, Category.id_comp i⟩
  obtain ⟨κ, hκ⟩ := (hKL (i ≫ X.hom) ⟨i, rfl⟩).2
    (isInStabilizer_tensorPow_of_isInStabilizer G L hInv n (i ≫ X.hom) ⟨i, rfl⟩ hstab)
  have := hι
  have := hfin
  have : IsClosedImmersion (κ ≫ ι) := hκ ▸ hi
  have : IsClosedImmersion κ := IsClosedImmersion.of_comp_isClosedImmersion κ ι
  have : IsAffine KL := isAffine_of_isAffineHom (ι ≫ X.hom)
  exact isAffine_of_isAffineHom κ

theorem finite_translation_stabilizer_etale_aux
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (hcomm : G.IsCommutative)
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]
    (L : X.left.Modules) (hInv : Scheme.Modules.IsInvertible L)
    {S : Scheme.{0}} (i : S ⟶ X.left)
    (hi : IsClosedImmersion i) (hrep : RepresentsStabilizer G L i) [IsAffine S] :
    IsFinite (i ≫ X.hom) ∧ Etale (i ≫ X.hom) := by
  have := hi
  have hfin : IsFinite (i ≫ X.hom) :=
    IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩
  refine ⟨hfin, ?_⟩
  obtain ⟨hgrp, hcm, -⟩ := exists_grpObj_of_representsStabilizer X G hcomm L i hi hrep
  have : IsFinite (Over.mk (i ≫ X.hom)).hom := hfin
  exact etale_of_isFinite_of_grpObj_of_charZero (Over.mk (i ≫ X.hom))

theorem ample_translation_tangent_injective_aux
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (hcomm : G.IsCommutative)
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]
    (L : X.left.Modules) (hInv : Scheme.Modules.IsInvertible L)
    (hAmp : IsAmpleBySections L X.hom)
    {K : X.left.OrderedAffineCover} (g : Scheme.Modules.UnitCocycle K.U)
    (hL : Nonempty (Scheme.Modules.glueOfCocycle g ≅ L))
    (C : TranslationCocycle X G g) :
    Function.Injective C.onH := by
  have : GeometricallyConnected X.hom := GeometricallyIrreducible.geometricallyConnected X.hom
  have hA : AbelianSchemePropertyBundle k X.hom :=
    ⟨inferInstance, inferInstance, X.hom.isConnected_preimage_singleton, ⟨G⟩⟩
  have hH0 (B : Type) [CommRing B] [Algebra k B] :
      Function.Bijective
        (Limits.pullback.snd X.hom (Spec.map (CommRingCat.ofHom (algebraMap k B)))).appTop := by
    let σ := Spec.map (CommRingCat.ofHom (algebraMap k B))
    exact (Function.Bijective.of_comp_iff (Limits.pullback.snd X.hom σ).appTop.hom
      (Scheme.ΓSpecIso (CommRingCat.of B)).commRingCatIsoToRingEquiv.symm.bijective).mp
      (hA.bijective_specIso_inv_comp_appTop_of_isPullback (algebraMap k B)
        (Limits.pullback.snd X.hom σ) (Limits.pullback.fst X.hom σ) (IsPullback.of_hasPullback _ _))
  obtain ⟨S, i, hi, hrep'⟩ := G.exists_isClosedImmersion_forall_iff_isInStabilizer hH0 L hInv
  have hrep : RepresentsStabilizer G L i := fun _ t x => (hrep' t x).symm
  have := translation_stabilizer_closedImmersion_projectiveLinear_aux X G hcomm L hInv hAmp i hi
    hrep
  have : Etale (i ≫ X.hom) :=
    (finite_translation_stabilizer_etale_aux X G hcomm L hInv i hi hrep).2
  refine (injective_iff_map_eq_zero C.onH).2 fun v hv => ?_
  obtain ⟨lift, hlift⟩ := (hrep _ (SquareZero.toBase k k)
      ⟨(tangentPoint X G v).val, (tangentPoint X G v).property.1⟩).1
    (isInStabilizer_tangentPoint_of_onH_eq_zero X G L g hL C v hv)
  exact eq_zero_of_tangentPoint_factors_formallyUnramified X G i v lift hlift

open scoped MonoidalCategory CategoryTheory.MonObj in
theorem complex_abelianVariety_H1_O_finrank_aux
    (X : Over (Spec (CommRingCat.of ℂ))) (G : RelativeGroupLaw ℂ X.hom)
    (hcomm : G.IsCommutative)
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]
    (K : X.left.OrderedAffineCover) :
    Module.Finite ℂ ((structureCech X K).homology 1) ∧
      Module.finrank ℂ ((structureCech X K).homology 1) ≤ Module.finrank ℂ (Lie X G) := by
  obtain ⟨g, hg⟩ := G.exists_smoothOfRelativeDimension_of_smooth
  -- A cover with `g + 1` charts has no Čech cohomology in degree `g + 1`.
  have : GeometricallyConnected X.hom := GeometricallyIrreducible.geometricallyConnected X.hom
  have hA : AbelianSchemePropertyBundle ℂ X.hom :=
    ⟨inferInstance, inferInstance, X.hom.isConnected_preimage_singleton, ⟨G⟩⟩
  obtain ⟨K₀, hK₀⟩ := AbelianSchemePropertyBundle.exists_orderedAffineCover_card_eq ℂ X.hom hA g
  have hK₀top : Subsingleton ((structureCech X K₀).homology (g + 1)) :=
    AbelianDeformCohomology.structureCech_homology_subsingleton_of_card_le X K₀ (g + 1) hK₀.le
  -- A common affine refinement `J` of `K` and `K₀` carries the vanishing to `K`.
  obtain ⟨J, hJ⟩ := AbelianDeformCohomology.exists_orderedAffineCover_subordinate K
    (fun p : K.ι × K₀.ι => K.U p.1 ⊓ K₀.U p.2) (by
      intro x
      obtain ⟨i, hi⟩ := AbelianDeformCohomology.orderedAffineCover_chart_at K x
      obtain ⟨i₀, hi₀⟩ := AbelianDeformCohomology.orderedAffineCover_chart_at K₀ x
      exact ⟨(i, i₀), TopologicalSpace.Opens.mem_inf.mpr ⟨hi, hi₀⟩⟩)
  choose c hc using hJ
  let R : CechPullback (𝟙 X) K J := AbelianDeformCohomology.cechPullbackOfCharts (𝟙 X) K J
    (fun j => (c j).1) fun j => (hc j).trans inf_le_left
  let R₀ : CechPullback (𝟙 X) K₀ J := AbelianDeformCohomology.cechPullbackOfCharts (𝟙 X) K₀ J
    (fun j => (c j).2) fun j => (hc j).trans inf_le_right
  have hJtop : Subsingleton ((structureCech X J).homology (g + 1)) :=
    (AbelianDeformCohomology.structureCech_affineRefinement_bijective X R₀ (g + 1)
      g.succ_pos).surjective.subsingleton
  have hKtop : Subsingleton ((structureCech X K).homology (g + 1)) :=
    (AbelianDeformCohomology.structureCech_affineRefinement_bijective X R (g + 1)
      g.succ_pos).injective.subsingleton
  -- The commutative group object on `X` and the Künneth data of its addition.
  obtain ⟨grp, -⟩ := G.exists_grpObj_eq
  let : GrpObj X := grp
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsIntegral (X ⊗ X).left :=
    show IsIntegral (Limits.pullback X.hom X.hom) from inferInstance
  have : IsCommMonObj X := isCommMonObj_of_isProper_of_isIntegral_tensorObj_of_isAlgClosed X
  obtain ⟨P, h₁, h₂, h₃⟩ := AbelianDeformCohomology.exists_kunneth_addition_cover X K
  obtain ⟨D⟩ := AbelianDeformCohomology.abelian_Cech_kunneth X K P h₁ h₂
  choose a ha using h₃
  let m : CechPullback μ[X] K P := AbelianDeformCohomology.cechPullbackOfCharts μ[X] K P a ha
  -- `g + 1` independent degree-one classes would have a nonzero cup in degree `g + 1`.
  have hli (x : Fin (g + 1) → (structureCech X K).homology 1) : ¬ LinearIndependent ℂ x :=
    fun hx => iteratedCup_ne_zero_of_linearIndependent X D m g x hx (Subsingleton.elim _ _)
  have hrank : Module.rank ℂ ((structureCech X K).homology 1) ≤ g := by
    refine rank_le fun s hs => ?_
    by_contra hlt
    exact hli _ (hs.comp _ ((Fin.castLEEmb (Nat.succ_le_of_lt (not_le.mp hlt))).trans
      s.equivFin.symm.toEmbedding).injective)
  refine ⟨Module.rank_lt_aleph0_iff.mp (hrank.trans_lt Cardinal.natCast_lt_aleph0), ?_⟩
  rw [finrank_Lie_eq_of_smoothOfRelativeDimension X G g]
  exact Module.finrank_le_of_rank_le hrank

theorem polarisation_tangent_equiv_H1_aux
    (X : Over (Spec (CommRingCat.of ℂ))) (G : RelativeGroupLaw ℂ X.hom)
    (hcomm : G.IsCommutative)
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]
    (L : X.left.Modules) (hInv : Scheme.Modules.IsInvertible L)
    (hAmp : IsAmpleBySections L X.hom)
    {K : X.left.OrderedAffineCover} (g : Scheme.Modules.UnitCocycle K.U)
    (hL : Nonempty (Scheme.Modules.glueOfCocycle g ≅ L))
    (C : TranslationCocycle X G g) :
    ∃ E : Lie X G ≃ₗ[ℂ] (structureCech X K).homology 1, E.toLinearMap = C.onH := by
  have hinj : Function.Injective C.onH :=
    ample_translation_tangent_injective_aux X G hcomm L hInv hAmp g hL C
  obtain ⟨hfin, hbound⟩ := complex_abelianVariety_H1_O_finrank_aux X G hcomm K
  have : Module.Finite ℂ (Lie X G) := Module.Finite.of_injective C.onH hinj
  exact ⟨LinearMap.linearEquivOfInjective C.onH hinj
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj) hbound),
    LinearMap.ext fun _ => rfl⟩

theorem polarisation_tangent_intertwines_conjugate_aux
    {k : Type u} [Field k]
    (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (hcomm : G.IsCommutative)
    (L : X.left.Modules) (hInv : Scheme.Modules.IsInvertible L)
    {K K' : X.left.OrderedAffineCover} (g : Scheme.Modules.UnitCocycle K.U)
    (hL : Nonempty (Scheme.Modules.glueOfCocycle g ≅ L)) (C : TranslationCocycle X G g)
    {I : Type*} (ι : I → (X.left ⟶ X.left)) (hι : ∀ a, ι a ≫ X.hom = X.hom)
    (star : I → I) (hstar : Function.Involutive star)
    (hRosati : Polarisation.RosatiCompatible X.hom G L ι hι star) (a : I)
    (F : CechPullback (Over.homMk (ι a) (hι a) : X ⟶ X) K K')
    (R : CechPullback (𝟙 X) K K')
    (D : Lie X G →ₗ[k] Lie X G)
    (hD : ∀ v, (tangentPoint X G (D v)).val = (tangentPoint X G v).val ≫ ι (star a)) :
    ∀ v, F.onH 1 (C.onH v) = R.onH 1 (C.onH (D v)) := by
  intro v
  exact translationClass_pullback_eq_of_iso X G L hInv g hL C (Over.homMk (ι a) (hι a)) F R v
    (D v) (rosati_translate_difference_iso X G L hInv ι hι star hstar hRosati a v (D v) (hD v))

theorem polarisation_tangent_intertwines_conjugate_on_cover_aux
    {k : Type u} [Field k]
    (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    [IsSeparated X.hom]
    (hcomm : G.IsCommutative)
    (L : X.left.Modules) (hInv : Scheme.Modules.IsInvertible L)
    {K K' : X.left.OrderedAffineCover} (g : Scheme.Modules.UnitCocycle K.U)
    (hL : Nonempty (Scheme.Modules.glueOfCocycle g ≅ L)) (C : TranslationCocycle X G g)
    {I : Type*} (ι : I → (X.left ⟶ X.left)) (hι : ∀ a, ι a ≫ X.hom = X.hom)
    (star : I → I) (hstar : Function.Involutive star)
    (hRosati : Polarisation.RosatiCompatible X.hom G L ι hι star) (a : I)
    (F : CechPullback (Over.homMk (ι a) (hι a) : X ⟶ X) K K')
    (R : CechPullback (𝟙 X) K K')
    (U : (structureCech X K).homology 1 →ₗ[k] (structureCech X K).homology 1)
    (hU : ∀ w, R.onH 1 (U w) = F.onH 1 w)
    (trace : k) (D : Lie X G →ₗ[k] Lie X G)
    (hD : ∀ v, (tangentPoint X G (trace • v - D v)).val =
      (tangentPoint X G v).val ≫ ι (star a)) :
    ∀ v, U (C.onH v) = trace • C.onH v - C.onH (D v) := by
  intro v
  have hrefine := polarisation_tangent_intertwines_conjugate_aux X G hcomm L hInv g hL C ι hι
    star hstar hRosati a F R (trace • LinearMap.id - D)
    (fun w => by
      rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
      exact hD w) v
  have hinj : Function.Injective (R.onH 1) :=
    (AbelianDeformCohomology.structureCech_affineRefinement_bijective X R 1 Nat.one_pos).injective
  apply hinj
  rw [hU, hrefine, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    map_sub C.onH, map_smul C.onH]


#print axioms ample_translation_tangent_injective_aux
#print axioms polarisation_tangent_equiv_H1_aux
#print axioms polarisation_tangent_intertwines_conjugate_aux
#print axioms polarisation_tangent_intertwines_conjugate_on_cover_aux
#print axioms translation_stabilizer_closedImmersion_projectiveLinear_aux
#print axioms finite_translation_stabilizer_etale_aux
#print axioms complex_abelianVariety_H1_O_finrank_aux

end HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation
