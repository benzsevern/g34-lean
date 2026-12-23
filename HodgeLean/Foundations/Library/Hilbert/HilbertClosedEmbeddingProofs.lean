/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: hironaka, https://github.com/resolutionorg/hironaka
Commit: 044d89c9455859446fc5e986667319f910e15f4b
File: Hironaka/Scheme/BlowUp/ClosedImmersionLift.lean
  Copyright (c) 2026 Resolution. All rights reserved.
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.HilbertClosedEmbeddingDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedRelativeHilbertSpacesDefs
public import HodgeLean.Foundations.Library.BaseChange.CechSchemeIsoTransport

/-! # Proofs for the closed-embedding reduction of Hilbert families

The two `_aux` bodies behind `HilbertClosedEmbedding`, with the general helpers they use
(namespace `HilbertClosedEmbeddingProofs`): the base change of a closed immersion and its
cartesian squares, the ideal correspondence along a closed immersion, its base-change
naturality, and the transfer of the conditions of `IsRelativeHilbertFamily` along an
isomorphism of subschemes.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace HodgeLean.Foundations.Library.Hilbert

namespace HilbertClosedEmbeddingProofs

/-- `e_T` followed by the second projection is the second projection. -/
@[reassoc]
theorem closedEmbeddingBaseChange_snd {X Y S T : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (e : X ⟶ Y) (hfe : e ≫ g = f) (t : T ⟶ S) :
    closedEmbeddingBaseChange f g e hfe t ≫ pullback.snd g t = pullback.snd f t := by
  simp [closedEmbeddingBaseChange]

/-- `e_T` followed by the first projection is the first projection followed by `e`. -/
@[reassoc]
theorem closedEmbeddingBaseChange_fst {X Y S T : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (e : X ⟶ Y) (hfe : e ≫ g = f) (t : T ⟶ S) :
    closedEmbeddingBaseChange f g e hfe t ≫ pullback.fst g t = pullback.fst f t ≫ e := by
  simp [closedEmbeddingBaseChange]

/-- The square of `e_T` over `e` is cartesian (pasting with the square of `Y ×_S T`). -/
theorem closedEmbeddingBaseChange_isPullback {X Y S T : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (e : X ⟶ Y) (hfe : e ≫ g = f) (t : T ⟶ S) :
    IsPullback (closedEmbeddingBaseChange f g e hfe t) (pullback.fst f t) (pullback.fst g t) e := by
  have s : IsPullback (closedEmbeddingBaseChange f g e hfe t ≫ pullback.snd g t)
      (pullback.fst f t) t (e ≫ g) := by
    rw [closedEmbeddingBaseChange_snd, hfe]
    exact (IsPullback.of_hasPullback f t).flip
  exact IsPullback.of_right s (closedEmbeddingBaseChange_fst f g e hfe t)
    (IsPullback.of_hasPullback g t).flip

/-- The base change of a closed immersion is a closed immersion. -/
theorem closedEmbeddingBaseChange_isClosedImmersion {X Y S T : Scheme.{u}} (f : X ⟶ S)
    (g : Y ⟶ S) (e : X ⟶ Y) [IsClosedImmersion e] (hfe : e ≫ g = f) (t : T ⟶ S) :
    IsClosedImmersion (closedEmbeddingBaseChange f g e hfe t) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion)
    (closedEmbeddingBaseChange_isPullback f g e hfe t).flip ‹_›

/-- The square of `e_{t'}` over `e_t`, along the comparisons for `u : T' ⟶ T` with
`u ≫ t = t'`, is cartesian. -/
theorem closedEmbeddingBaseChange_isPullback_comparison {X Y S T T' : Scheme.{u}}
    (f : X ⟶ S) (g : Y ⟶ S) (e : X ⟶ Y) (hfe : e ≫ g = f) (t : T ⟶ S) (t' : T' ⟶ S)
    (u : T' ⟶ T) (hu : u ≫ t = t') :
    IsPullback (closedEmbeddingBaseChange f g e hfe t')
      (pullback.map f t' f t (𝟙 X) u (𝟙 S) (by simp) (by simp [hu]))
      (pullback.map g t' g t (𝟙 Y) u (𝟙 S) (by simp) (by simp [hu]))
      (closedEmbeddingBaseChange f g e hfe t) := by
  subst hu
  have s : IsPullback (closedEmbeddingBaseChange f g e hfe (u ≫ t))
      (pullback.map f (u ≫ t) f t (𝟙 X) u (𝟙 S) (by simp) (by simp) ≫ pullback.fst f t)
      (pullback.map g (u ≫ t) g t (𝟙 Y) u (𝟙 S) (by simp) (by simp) ≫ pullback.fst g t) e := by
    simpa using closedEmbeddingBaseChange_isPullback f g e hfe (u ≫ t)
  refine IsPullback.of_bot s ?_ (closedEmbeddingBaseChange_isPullback f g e hfe t)
  apply pullback.hom_ext <;> simp [closedEmbeddingBaseChange]

/-- For a closed immersion, the map to its scheme-theoretic image is an isomorphism. -/
theorem isIso_toImage_of_isClosedImmersion {Z W : Scheme.{u}} (j : Z ⟶ W) [IsClosedImmersion j] :
    IsIso j.toImage :=
  IsClosedImmersion.isIso_of_ker_eq j j.imageι j.toImage j.toImage_imageι
    (Scheme.IdealSheafData.ker_subschemeι j.ker).symm

/-- The subscheme of an ideal is isomorphic to the subscheme of its image along a closed
immersion, compatibly with the inclusions. -/
theorem subscheme_iso_map {Z W : Scheme.{u}} (i : Z ⟶ W) [IsClosedImmersion i]
    (I : Z.IdealSheafData) (I' : W.IdealSheafData) (hI : I' = I.map i) :
    ∃ φ : I.subscheme ≅ I'.subscheme, φ.hom ≫ I'.subschemeι = I.subschemeι ≫ i := by
  subst hI
  haveI : IsClosedImmersion (I.subschemeι ≫ i) := IsClosedImmersion.comp _ _
  exact ⟨@asIso _ _ _ _ (I.subschemeι ≫ i).toImage
    (isIso_toImage_of_isClosedImmersion (I.subschemeι ≫ i)), (I.subschemeι ≫ i).toImage_imageι⟩

/-- Along a closed immersion, restricting the image of an ideal returns the ideal. -/
theorem comap_map_of_isClosedImmersion {Z W : Scheme.{u}} (i : Z ⟶ W) [IsClosedImmersion i]
    (I : Z.IdealSheafData) : (I.map i).comap i = I := by
  refine le_antisymm (Scheme.IdealSheafData.comap_map_le I i) ?_
  obtain ⟨φ, hφ⟩ := subscheme_iso_map i I _ rfl
  let d : pullback i (I.map i).subschemeι ⟶ I.subscheme :=
    pullback.snd i (I.map i).subschemeι ≫ φ.inv
  have hd : d ≫ I.subschemeι = pullback.fst i (I.map i).subschemeι := by
    rw [← cancel_mono i, Category.assoc, pullback.condition]
    calc (pullback.snd i (I.map i).subschemeι ≫ φ.inv) ≫ I.subschemeι ≫ i
        = (pullback.snd i (I.map i).subschemeι ≫ φ.inv) ≫ φ.hom ≫ (I.map i).subschemeι := by
          rw [hφ]
      _ = pullback.snd i (I.map i).subschemeι ≫ (I.map i).subschemeι := by
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
  calc I = I.subschemeι.ker := (Scheme.IdealSheafData.ker_subschemeι I).symm
    _ ≤ (d ≫ I.subschemeι).ker := Scheme.Hom.le_ker_comp _ _
    _ = (I.map i).comap i := by rw [hd]; rfl

/-- Along a closed immersion, an ideal above the kernel is the image of its restriction. -/
theorem map_comap_of_isClosedImmersion {Z W : Scheme.{u}} (i : Z ⟶ W) [IsClosedImmersion i]
    (J : W.IdealSheafData) (hJ : i.ker ≤ J) : (J.comap i).map i = J := by
  refine le_antisymm ?_ (Scheme.IdealSheafData.le_map_comap J i)
  have hc : i.ker ≤ J.subschemeι.ker := by rwa [Scheme.IdealSheafData.ker_subschemeι]
  let c := IsClosedImmersion.lift i J.subschemeι hc
  let s : J.subscheme ⟶ pullback i J.subschemeι :=
    pullback.lift c (𝟙 _) (by rw [IsClosedImmersion.lift_fac, Category.id_comp])
  calc (J.comap i).map i = ((J.comap i).subschemeι ≫ i).ker := rfl
    _ = ((J.comapIso i).hom ≫ pullback.fst i J.subschemeι ≫ i).ker := by
        rw [Scheme.IdealSheafData.comapIso_hom_fst_assoc]
    _ = (pullback.fst i J.subschemeι ≫ i).ker := Scheme.Hom.ker_comp_of_isIso _ _
    _ = (pullback.snd i J.subschemeι ≫ J.subschemeι).ker := by rw [pullback.condition]
    _ ≤ (s ≫ pullback.snd i J.subschemeι ≫ J.subschemeι).ker := Scheme.Hom.le_ker_comp _ _
    _ = J := by
        rw [pullback.lift_snd_assoc, Category.id_comp, Scheme.IdealSheafData.ker_subschemeι]

/-- The kernel of a closed immersion lies below the image of every ideal. -/
theorem ker_le_map {Z W : Scheme.{u}} (i : Z ⟶ W) (I : Z.IdealSheafData) : i.ker ≤ I.map i := by
  rw [← Scheme.IdealSheafData.map_bot]
  exact Scheme.IdealSheafData.map_mono i (bot_le : ⊥ ≤ I)

/-- Base change of the image of an ideal along a cartesian square of a closed immersion
(the argument of the Hironaka port's `comap_map_of_isPullback`, restated over Mathlib). -/
theorem comap_map_of_isPullback {X Y X' Y' : Scheme.{u}} {j : Y ⟶ X} [IsClosedImmersion j]
    {h : X' ⟶ X} {j' : Y' ⟶ X'} {hS : Y' ⟶ Y} (sq : IsPullback j' hS h j)
    (Z : Y.IdealSheafData) : (Z.map j).comap h = (Z.comap hS).map j' := by
  have h₁ : IsPullback (Z.comap hS).subschemeι
      (Scheme.IdealSheafData.subschemeMap (Z.comap hS) Z hS
        (Scheme.IdealSheafData.le_map_comap Z hS)) hS Z.subschemeι :=
    isPullback_of_isClosedImmersion _ _ _ _
      (Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _).symm
      (by rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι])
  have hsq : IsPullback ((Z.comap hS).subschemeι ≫ j')
      (Scheme.IdealSheafData.subschemeMap (Z.comap hS) Z hS
        (Scheme.IdealSheafData.le_map_comap Z hS)) h (Z.subschemeι ≫ j) :=
    h₁.paste_horiz sq
  calc (Z.map j).comap h = (Z.subschemeι ≫ j).ker.comap h := rfl
    _ = (pullback.fst h (Z.subschemeι ≫ j)).ker :=
        (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion _ h).symm
    _ = (hsq.isoPullback.hom ≫ pullback.fst h (Z.subschemeι ≫ j)).ker :=
        (Scheme.Hom.ker_comp_of_isIso _ _).symm
    _ = ((Z.comap hS).subschemeι ≫ j').ker := by rw [hsq.isoPullback_hom_fst]
    _ = (Z.comap hS).map j' := rfl

/-- The four morphism conditions of `IsRelativeHilbertFamily` transfer along an isomorphism of
sources. -/
theorem morphismConditions_iff_of_iso {A B T : Scheme.{u}} (φ : A ≅ B) (p : A ⟶ T) (p' : B ⟶ T)
    (h : φ.hom ≫ p' = p) :
    (Flat p ∧ LocallyOfFinitePresentation p ∧ QuasiCompact p ∧ QuasiSeparated p) ↔
      (Flat p' ∧ LocallyOfFinitePresentation p' ∧ QuasiCompact p' ∧ QuasiSeparated p') := by
  have h' : φ.inv ≫ p = p' := by rw [← h, Iso.inv_hom_id_assoc]
  constructor
  · rintro ⟨_, _, _, _⟩
    rw [← h']
    exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  · rintro ⟨_, _, _, _⟩
    rw [← h]
    exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Congruence for a five-fold conjunction whose first four conjuncts are compared together. -/
theorem and5_congr {a b c d k a' b' c' d' k' : Prop}
    (h : (a ∧ b ∧ c ∧ d) ↔ (a' ∧ b' ∧ c' ∧ d')) (h' : k ↔ k') :
    (a ∧ b ∧ c ∧ d ∧ k) ↔ (a' ∧ b' ∧ c' ∧ d' ∧ k') := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨g1, g2, g3, g4⟩ := h.mp ⟨h1, h2, h3, h4⟩
    exact ⟨g1, g2, g3, g4, h'.mp h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨g1, g2, g3, g4⟩ := h.mpr ⟨h1, h2, h3, h4⟩
    exact ⟨g1, g2, g3, g4, h'.mpr h5⟩

/-- The pushed-forward pulled-back twist has linearly equivalent global sections on two
isomorphic sources, when the maps to the ambients differ by `e` and the twists by `e^*`. -/
def sectionsEquivOfIso {X₀ A B X Y : Scheme.{0}} (pA : A ⟶ X₀) (pB : B ⟶ X₀)
    (jA : A ⟶ X) (jB : B ⟶ Y) (e : X ⟶ Y) (ψ : A ≅ B) (hp : ψ.hom ≫ pB = pA)
    (hj : ψ.hom ≫ jB = jA ≫ e) (MX : X.Modules) (MY : Y.Modules)
    (htw : MX ≅ (Scheme.Modules.pullback e).obj MY) :
    Γ((Scheme.Modules.pushforward pA).obj ((Scheme.Modules.pullback jA).obj MX), ⊤) ≃ₗ[Γ(X₀, ⊤)]
      Γ((Scheme.Modules.pushforward pB).obj ((Scheme.Modules.pullback jB).obj MY), ⊤) := by
  haveI : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction ψ.hom).unit.app
      ((Scheme.Modules.pullback jB).obj MY)) :=
    AlgebraicGeometry.Scheme.Modules.CechSchemeIsoTransport.isIso_pullbackUnit_of_iso ψ _
  let E : (Scheme.Modules.pushforward pA).obj ((Scheme.Modules.pullback jA).obj MX) ≅
      (Scheme.Modules.pushforward pB).obj ((Scheme.Modules.pullback jB).obj MY) :=
    (Scheme.Modules.pushforward pA).mapIso ((Scheme.Modules.pullback jA).mapIso htw) ≪≫
      (Scheme.Modules.pushforward pA).mapIso ((Scheme.Modules.pullbackComp jA e).app MY) ≪≫
      (Scheme.Modules.pushforward pA).mapIso ((Scheme.Modules.pullbackCongr hj.symm).app MY) ≪≫
      (Scheme.Modules.pushforward pA).mapIso ((Scheme.Modules.pullbackComp ψ.hom jB).app MY).symm ≪≫
      (Scheme.Modules.pushforwardCongr hp.symm).app _ ≪≫
      ((Scheme.Modules.pushforwardComp ψ.hom pB).app _).symm ≪≫
      (Scheme.Modules.pushforward pB).mapIso
        (asIso ((Scheme.Modules.pullbackPushforwardAdjunction ψ.hom).unit.app
          ((Scheme.Modules.pullback jB).obj MY))).symm
  exact ((SheafOfModules.evaluation X₀.ringCatSheaf (Opposite.op ⊤)).mapIso E).toLinearEquiv

end HilbertClosedEmbeddingProofs

open HilbertClosedEmbeddingProofs in
/-- Proofs for `idealSheafData_closedImmersion_equiv`. -/
theorem idealSheafData_closedImmersion_equiv_aux {X Y S T : Scheme.{u}} (f : X ⟶ S)
    (g : Y ⟶ S) (e : X ⟶ Y) [IsClosedImmersion e] (hfe : e ≫ g = f) (t : T ⟶ S) :
    ∃ E : (pullback f t).IdealSheafData ≃o
        {J : (pullback g t).IdealSheafData // (closedEmbeddingBaseChange f g e hfe t).ker ≤ J},
      (∀ I, (E I : (pullback g t).IdealSheafData) =
        I.map (closedEmbeddingBaseChange f g e hfe t)) ∧
      (∀ J, E.symm J = J.1.comap (closedEmbeddingBaseChange f g e hfe t)) ∧
      ∀ {T' : Scheme.{u}} (t' : T' ⟶ S) (u : T' ⟶ T) (hu : u ≫ t = t')
          (I : (pullback f t).IdealSheafData),
        (I.comap (pullback.map f t' f t (𝟙 X) u (𝟙 S) (by simp) (by simp [hu]))).map
            (closedEmbeddingBaseChange f g e hfe t') =
          (I.map (closedEmbeddingBaseChange f g e hfe t)).comap
            (pullback.map g t' g t (𝟙 Y) u (𝟙 S) (by simp) (by simp [hu])) := by
  haveI := closedEmbeddingBaseChange_isClosedImmersion f g e hfe t
  let i := closedEmbeddingBaseChange f g e hfe t
  refine ⟨{ toFun := fun I ↦ ⟨I.map i, ker_le_map i I⟩
            invFun := fun J ↦ J.1.comap i
            left_inv := fun I ↦ comap_map_of_isClosedImmersion i I
            right_inv := fun J ↦ Subtype.ext (map_comap_of_isClosedImmersion i J.1 J.2)
            map_rel_iff' := ?_ }, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  · intro I₁ I₂
    change I₁.map i ≤ I₂.map i ↔ I₁ ≤ I₂
    constructor
    · intro h
      have h' := Scheme.IdealSheafData.comap_mono i h
      simpa only [comap_map_of_isClosedImmersion] using h'
    · intro h
      exact Scheme.IdealSheafData.map_mono i h
  · intro T' t' u hu I
    haveI := closedEmbeddingBaseChange_isClosedImmersion f g e hfe t
    exact (comap_map_of_isPullback
      (closedEmbeddingBaseChange_isPullback_comparison f g e hfe t t' u hu) I).symm

open HilbertClosedEmbeddingProofs in
/-- Proofs for `isRelativeHilbertFamily_closedImmersion_iff`. -/
theorem isRelativeHilbertFamily_closedImmersion_iff_aux {X Y S T : Scheme.{0}} (f : X ⟶ S)
    (g : Y ⟶ S) (e : X ⟶ Y) [IsClosedImmersion e] (hfe : e ≫ g = f) (t : T ⟶ S)
    (twistX : ℕ → X.Modules) (twistY : ℕ → Y.Modules)
    (htwist : ∀ d, Nonempty (twistX d ≅ (Scheme.Modules.pullback e).obj (twistY d)))
    (P : Polynomial ℚ) (I : (pullback f t).IdealSheafData) :
    Program.G34Native.IsRelativeHilbertFamily f t twistX P I ↔
      Program.G34Native.IsRelativeHilbertFamily g t twistY P
        (I.map (closedEmbeddingBaseChange f g e hfe t)) := by
  haveI := closedEmbeddingBaseChange_isClosedImmersion f g e hfe t
  obtain ⟨φ, hφ⟩ := subscheme_iso_map (closedEmbeddingBaseChange f g e hfe t) I _ rfl
  have hp : φ.hom ≫ (I.map (closedEmbeddingBaseChange f g e hfe t)).subschemeι ≫
      pullback.snd g t = I.subschemeι ≫ pullback.snd f t := by
    rw [← Category.assoc, hφ, Category.assoc, closedEmbeddingBaseChange_snd]
  dsimp only [Program.G34Native.IsRelativeHilbertFamily]
  refine and5_congr (morphismConditions_iff_of_iso φ _ _ hp) ?_
  · refine forall_congr' fun K ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
      forall_congr' fun z ↦ ?_
    haveI := closedEmbeddingBaseChange_isClosedImmersion f g e hfe (z ≫ t)
    have hnat := (idealSheafData_closedImmersion_equiv_aux f g e hfe t).choose_spec.2.2
      (z ≫ t) z rfl I
    obtain ⟨ψ, hψ⟩ := subscheme_iso_map (closedEmbeddingBaseChange f g e hfe (z ≫ t))
      (I.comap (pullback.map f (z ≫ t) f t (𝟙 X) z (𝟙 S) (by simp) (by simp)))
      ((I.map (closedEmbeddingBaseChange f g e hfe t)).comap
        (pullback.map g (z ≫ t) g t (𝟙 Y) z (𝟙 S) (by simp) (by simp))) hnat.symm
    have hpz : ψ.hom ≫ ((I.map (closedEmbeddingBaseChange f g e hfe t)).comap
          (pullback.map g (z ≫ t) g t (𝟙 Y) z (𝟙 S) (by simp) (by simp))).subschemeι ≫
          pullback.snd g (z ≫ t) =
        (I.comap (pullback.map f (z ≫ t) f t (𝟙 X) z (𝟙 S) (by simp) (by simp))).subschemeι ≫
          pullback.snd f (z ≫ t) := by
      have h := congrArg (· ≫ pullback.snd g (z ≫ t)) hψ
      simpa only [Category.assoc, closedEmbeddingBaseChange_snd] using h
    have hjz : ψ.hom ≫ ((I.map (closedEmbeddingBaseChange f g e hfe t)).comap
          (pullback.map g (z ≫ t) g t (𝟙 Y) z (𝟙 S) (by simp) (by simp))).subschemeι ≫
          pullback.fst g (z ≫ t) =
        ((I.comap (pullback.map f (z ≫ t) f t (𝟙 X) z (𝟙 S) (by simp) (by simp))).subschemeι ≫
          pullback.fst f (z ≫ t)) ≫ e := by
      have h := congrArg (· ≫ pullback.fst g (z ≫ t)) hψ
      simpa only [Category.assoc, closedEmbeddingBaseChange_fst] using h
    refine exists_congr fun N ↦ forall_congr' fun d ↦ forall_congr' fun _ ↦ ?_
    let L := sectionsEquivOfIso _ _ _ _ e ψ hpz hjz (twistX d) (twistY d) (htwist d).some
    exact and_congr ⟨fun h ↦ Module.Finite.equiv L, fun h ↦ Module.Finite.equiv L.symm⟩
      (by rw [L.finrank_eq])

end HodgeLean.Foundations.Library.Hilbert
