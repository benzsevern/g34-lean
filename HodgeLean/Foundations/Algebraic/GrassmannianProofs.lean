module

public import HodgeLean.Foundations.Algebraic.GrassmannianDefs
public import HodgeLean.Foundations.Algebraic.GrassmannianRepChartRing
public import HodgeLean.Foundations.Algebraic.GrassmannianRepRankOne
public import HodgeLean.Foundations.Algebraic.GrassmannianRepComplex
public import HodgeLean.Foundations.Algebraic.GrassmannianRepSmooth
public import HodgeLean.Foundations.Algebraic.GrassmannianProjProofs
public import HodgeLean.Foundations.Algebraic.GrassmannianSheafUnivProp

@[expose] public section

/-! # Proof obligations for the Grassmannian specification -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeLean.Foundations.Algebraic

attribute [local instance] MvPolynomial.gradedAlgebra

theorem f5_grassmannian_representation_aux (k n : ℕ) :
    Nonempty (f5_pointsFunctor (f5_grassmannian k n) ≅
      Module.Grassmannian.functor (R := ℤ) (M := Fin n → ℤ) k) :=
  f5rep_grassmannian_representation k n

theorem f5_grassmannian_charts_cover_aux (k n : ℕ) :
    (⨆ I, f5_chart k n I) = ⊤ :=
  f5rep_charts_cover k n

theorem f5_grassmannian_chart_affineSpace_aux (k n : ℕ) (I : f5_PluckerIndex k n) :
    ∃ e : (f5_chart k n I).toScheme ≅
        AffineSpace (Fin (f5_chartDimension k n)) (Spec (CommRingCat.of ℤ)),
      e.hom ≫ (AffineSpace (Fin (f5_chartDimension k n)) (Spec (CommRingCat.of ℤ)) ↘
          Spec (CommRingCat.of ℤ)) =
        (f5_chart k n I).ι ≫ (f5_grassmannian k n).hom :=
  f5rep_chart_affineSpace I

theorem f5_grassmannian_plucker_isClosedImmersion_aux (k n : ℕ) :
    IsClosedImmersion (f5_plucker k n) := by
  haveI : IsClosedImmersion
      (Proj.map (f5_pluckerGradedHom k n) (f5_irrelevant_le k n)) :=
    GrassmannianProj_map_isClosedImmersion k n
  haveI : IsIso (terminal.from (Spec (CommRingCat.of ℤ))) :=
    isIso_of_isTerminal specZIsTerminal terminalIsTerminal _
  let q : Proj (f5_pluckerGrading k n) ⟶
      ProjectiveSpace (f5_PluckerIndex k n) (Spec (CommRingCat.of ℤ)) := f5_plucker k n
  change IsClosedImmersion q
  let p : ProjectiveSpace (f5_PluckerIndex k n) (Spec (CommRingCat.of ℤ)) ⟶
      Proj (MvPolynomial.homogeneousSubmodule (f5_PluckerIndex k n) (ULift.{0} ℤ)) :=
    pullback.snd _ _
  haveI : IsIso p := by dsimp [p, ProjectiveSpace]; infer_instance
  apply (MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) q p).mp
  rw [show q ≫ p = Proj.map (f5_pluckerGradedHom k n) (f5_irrelevant_le k n) by
    dsimp [q, p, f5_plucker]
    exact pullback.lift_snd _ _ _]
  exact GrassmannianProj_map_isClosedImmersion k n

theorem f5_grassmannian_projective_aux (k n : ℕ) :
    IsProjective (f5_grassmannian k n).hom := by
  haveI : IsIso (terminal.from (Spec (CommRingCat.of ℤ))) :=
    isIso_of_isTerminal specZIsTerminal terminalIsTerminal _
  by_cases hkn : k ≤ n
  · let I : f5_PluckerIndex k n :=
      ⟨Finset.univ.map (Fin.castLEEmb hkn), by simp⟩
    have hne : Nonempty (f5_PluckerIndex k n) := ⟨I⟩
    let c := Fintype.card (f5_PluckerIndex k n)
    have hc : 0 < c := Fintype.card_pos_iff.mpr hne
    let d := c - 1
    have hdc : d + 1 = c := Nat.sub_add_cancel hc
    let e : f5_PluckerIndex k n ≃ Fin (d + 1) :=
      Fintype.equivFin (f5_PluckerIndex k n) |>.trans (finCongr hdc.symm)
    obtain ⟨φ⟩ := GrassmannianProj_projectiveSpaceIso e
    let i : (f5_grassmannian k n).left ⟶
        ProjectiveSpace (Fin (d + 1)) (Spec (CommRingCat.of ℤ)) :=
      f5_plucker k n ≫ φ.hom
    haveI : IsClosedImmersion (f5_plucker k n) :=
      f5_grassmannian_plucker_isClosedImmersion_aux k n
    haveI : IsClosedImmersion φ.hom := inferInstance
    haveI : IsClosedImmersion i := by
      dsimp [i]
      exact IsClosedImmersion.comp _ _
    refine ⟨⟨⟨d, i, ?_⟩⟩⟩
    exact specZIsTerminal.hom_ext _ _
  · have hnk : n < k := Nat.lt_of_not_ge hkn
    letI : IsEmpty (f5_grassmannian k n).left :=
      GrassmannianProj_isEmpty_of_lt k n hnk
    let i : (f5_grassmannian k n).left ⟶
        ProjectiveSpace (Fin 1) (Spec (CommRingCat.of ℤ)) :=
      isInitialOfIsEmpty.to _
    exact ⟨⟨⟨0, i, specZIsTerminal.hom_ext _ _⟩⟩⟩

theorem f5_grassmannian_proper_aux (k n : ℕ) :
    IsProper (f5_grassmannian k n).hom := by
  letI : Algebra.FiniteType (f5_pluckerGrading k n 0) (f5_PluckerRing k n) :=
    Algebra.FiniteType.of_surjective (GrassmannianProj_polyOverZero k n)
      (GrassmannianProj_polyOverZero_surjective k n)
  haveI : IsClosedImmersion
      (Spec.map (CommRingCat.ofHom (Int.castRingHom (f5_pluckerGrading k n 0)))) :=
    IsClosedImmersion.spec_of_surjective _ (GrassmannianProj_zeroCast_surjective k n)
  dsimp [f5_grassmannian]
  infer_instance

theorem f5_grassmannian_universalQuotient_aux (k n : ℕ) :
    ∃ (Q : (f5_grassmannian k n).left.Modules) (π : SheafOfModules.free (Fin n) ⟶ Q),
      f5_IsUniversalQuotient k n Q π :=
  f5sheaf_universalQuotient k n

theorem f5_grassmannian_rank_one_aux (n : ℕ) :
    Nonempty (f5_grassmannian 1 n ≅
      Over.mk (ProjectiveSpace.toBase (Fin n) (Spec (CommRingCat.of ℤ)))) :=
  f5rep_rank_one n

theorem f5_grassmannianOver_projective_aux (k n : ℕ) (S : Scheme.{0})
    (s : S ⟶ Spec (CommRingCat.of ℤ)) :
    IsProjective (f5_grassmannianOver k n S s).hom := by
  exact GrassmannianProj_isProjective_pullback_fst
    (f5_grassmannian k n).hom s (f5_grassmannian_projective_aux k n)

theorem f5_grassmannian_complex_points_aux (k n : ℕ) :
    ∃ e : ComplexPoint (f5_grassmannianOver k n (Spec ↧ℂ) f5_complexStructure) ≃
        Module.Grassmannian ℂ (Fin n → ℂ) k,
      ∀ (I : f5_PluckerIndex k n) z, z ∈ Point.overOpen (f5_complexChart k n I) ↔
        Submodule.span ℂ ((e z : Submodule ℂ (Fin n → ℂ)).mkQ ''
          ((fun i => Pi.single i 1) '' (I.1 : Set (Fin n)))) = ⊤ :=
  f5rep_complex_points

theorem f5_grassmannian_rank_zero_aux (n : ℕ) :
    Nonempty (f5_grassmannian 0 n ≅ Over.mk (𝟙 (Spec (CommRingCat.of ℤ)))) := by
  exact GrassmannianProj_pointIso_of_injective 0 n
    (GrassmannianProj_rankZero_injective n) (GrassmannianProj_rankZeroEquiv n)

theorem f5_grassmannian_full_rank_aux (n : ℕ) :
    Nonempty (f5_grassmannian n n ≅ Over.mk (𝟙 (Spec (CommRingCat.of ℤ)))) := by
  exact GrassmannianProj_pointIso_of_injective n n
    (GrassmannianProj_full_injective n) (GrassmannianProj_fullEquiv n)

theorem f5_grassmannian_isEmpty_aux (k n : ℕ) (hnk : n < k) :
    IsEmpty (f5_grassmannian k n).left := by
  exact GrassmannianProj_isEmpty_of_lt k n hnk

theorem f5_grassmannian_one_two_plucker_aux :
    IsIso (f5_plucker 1 2) := by
  exact GrassmannianProj_pluckerIso_of_injective 1 2 GrassmannianProj_oneTwo_injective

end HodgeLean.Foundations.Algebraic
