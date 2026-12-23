module

public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4bTangentLocal
public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4bCodim
public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4bPunctured
public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4bCone
public import HodgeLean.Adapters.NormalConeB3
public import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber

@[expose] public section

/-! # Normal-cone specialization helpers
-/

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry

universe u

theorem a3b4b_isIso_fst_of_isPullback {C : Type*} [Category C] {P X Y Z : C} {fst : P ⟶ X}
    {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) [IsIso g] :
    IsIso fst := by
  refine ⟨⟨h.lift (𝟙 X) (f ≫ inv g) (by simp), ?_, by simp⟩⟩
  apply h.hom_ext
  · simp
  · simp [h.w_assoc]

theorem a3b4b_smooth_of_isPullback_iso {P X Y Z : Scheme.{u}} {a : P ⟶ X} {f' : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback a f' f g) [IsIso g] [Smooth f'] : Smooth f := by
  have := a3b4b_isIso_fst_of_isPullback h
  have hf : f = inv a ≫ f' ≫ g := by rw [← h.w, IsIso.inv_hom_id_assoc]
  rw [hf]
  infer_instance

set_option backward.isDefEq.respectTransparency.types false in

instance a3b4b_affineSpace_smooth (k : Type u) [Field k] (r : ℕ) :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin r) k)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  change (algebraMap k (MvPolynomial (Fin r) k)).Smooth
  rw [RingHom.smooth_algebraMap]
  infer_instance

set_option backward.isDefEq.respectTransparency.types false in

theorem a3b4b_tangentProj_smooth {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (CommRingCat.of k)) [Smooth p] (H : (a3b3_tangentDiagramMap p).Coequifibered) :
    Smooth (a3b3_tangentBundleProj p H) := by
  choose U hyU r hb using fun y => a3b4b_exists_free_differentials p y
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (fun y => (U y).1)
    (eq_top_iff.2 fun y _ => TopologicalSpace.Opens.mem_iSup.2 ⟨y, hyU y⟩) fun y => ?_
  obtain ⟨b⟩ := hb y
  obtain ⟨coord, hP⟩ := a3b4b_tangent_isPullback p H (U y) b
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hP.flip inferInstance

theorem a3b4b_line_point_cases (k : Type u) [Field k] (y : a3b2_line k) :
    y ∈ Set.range (a3b2_punctured k) ∨
      ∃ z : Spec (CommRingCat.of k), y = a3b2_point k 0 z := by
  by_cases hX : (Polynomial.X : Polynomial k) ∈ y.asIdeal
  · right
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
    apply PrimeSpectrum.ext
    change y.asIdeal = Ideal.comap (Polynomial.evalRingHom (0 : k)) ⊥
    rw [← RingHom.ker_eq_comap_bot]
    have hmax : (RingHom.ker (Polynomial.evalRingHom (0 : k))).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective _ fun a => ⟨Polynomial.C a, by simp⟩
    refine (hmax.eq_of_le y.isPrime.ne_top ?_).symm
    rw [Polynomial.ker_evalRingHom, map_zero, sub_zero, Ideal.span_singleton_le_iff_mem]
    exact hX
  · left
    have hloc := PrimeSpectrum.localization_away_comap_range (LaurentPolynomial k)
      (Polynomial.X : Polynomial k)
    have hy : y ∈ Set.range (PrimeSpectrum.comap
        (algebraMap (Polynomial k) (LaurentPolynomial k))) := by
      rw [hloc]
      exact hX
    obtain ⟨y', hy'⟩ := hy
    refine ⟨y', ?_⟩
    rw [← hy']
    rfl

theorem a3b4b_point_lineToBase (k : Type u) [Field k] (s : k) :
    a3b2_point k s ≫ a3b2_lineToBase k = 𝟙 (Spec (CommRingCat.of k)) := by
  rw [a3b2_point, a3b2_lineToBase, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  convert Spec.map_id (CommRingCat.of k)
  ext a
  simp

instance a3b4b_lineToBase_smooth (k : Type u) [Field k] : Smooth (a3b2_lineToBase k) := by
  rw [a3b2_lineToBase, HasRingHomProperty.Spec_iff (P := @Smooth)]
  change (algebraMap k (Polynomial k)).Smooth
  rw [RingHom.smooth_algebraMap]
  exact {}

theorem a3b4b_total_smooth
    {k : Type u} [Field k] {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)} [Smooth p]
    [IsSeparated p]
    (D : A3b2Deformation k (pullback p p : Scheme.{u}) (pullback.fst p p ≫ p)
      (a3b3_diagonalIdeal p)) :
    Smooth D.toLine ∧ Smooth (D.toX ≫ pullback.fst p p ≫ p) ∧
      Smooth ((a3b3_normalBundleProj (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p))) ≫
            pullback.fst p p ≫ p) := by

  obtain ⟨eT, heT, -⟩ := a3b3_tangentBundle_normalBundle p
  have := a3b4b_tangentProj_smooth p (a3b3_tangentDiagram_coequifibered p)
  have hN : Smooth ((a3b3_normalBundleProj (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p))) ≫
            pullback.fst p p ≫ p) := by
    rw [← a3b4_tangentProj_comp p eT heT]
    infer_instance

  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  have := a3b2_flat D
  have := a3b2_locallyOfFiniteType D
  have : LocallyOfFiniteType D.toLine := by
    have : LocallyOfFiniteType (D.toLine ≫ a3b2_lineToBase k) := by
      rw [← D.w]
      infer_instance
    exact locallyOfFiniteType_of_comp _ (a3b2_lineToBase k)
  have hL : Smooth D.toLine := by
    refine Smooth.of_smooth_fiberToSpecResidueField D.toLine fun y => ?_
    rcases a3b4b_line_point_cases k y with ⟨y', rfl⟩ | ⟨z, rfl⟩
    ·
      have := a3b2_punctured_isIso D
      have hsnd : Smooth (pullback.snd D.toLine (a3b2_punctured k)) := by
        have : pullback.snd D.toLine (a3b2_punctured k) = a3b2_puncturedComparison D ≫
            pullback.snd (pullback.fst p p ≫ p) (a3b2_puncturedToBase k) :=
          (pullback.lift_snd _ _ _).symm
        rw [this]
        infer_instance
      have : Smooth ((pullback.snd D.toLine (a3b2_punctured k)).fiberToSpecResidueField y') :=
        by
          change Smooth (pullback.snd _ _)
          infer_instance
      exact @a3b4b_smooth_of_isPullback_iso _ _ _ _ _ _ _ _
        (isPullback_fiberToSpecResidueField_of_isPullback (IsPullback.of_hasPullback _ _) y')
        inferInstance this
    ·
      obtain ⟨e, -, heπ, he⟩ := a3b3_coneEmbedding D
      have := a3b3_zeroFibre_normalBundle D e he
      have hsnd : Smooth (pullback.snd D.toLine (a3b2_point k 0)) := by
        have : pullback.snd D.toLine (a3b2_point k 0) =
            e ≫ (a3b3_normalBundleProj (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)
              (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{u})
                (a3b3_diagonalIdeal p))) ≫ pullback.fst p p ≫ p := by
          rw [reassoc_of% heπ, D.w, pullback.condition_assoc, a3b4b_point_lineToBase k,
            Category.comp_id]
        rw [this]
        infer_instance
      have hiso : IsIso ((a3b2_point k 0).residueFieldMap z) := by
        have h1 := Scheme.residueFieldMap_comp (a3b2_point k 0) (a3b2_lineToBase k) z
        have : IsIso (a3b2_point k 0 ≫ a3b2_lineToBase k) := by
          rw [a3b4b_point_lineToBase k]
          infer_instance
        have hsurj : Function.Surjective ((a3b2_point k 0).residueFieldMap z).hom := by
          intro w
          obtain ⟨u, hu⟩ : ∃ u, ((a3b2_point k 0 ≫ a3b2_lineToBase k).residueFieldMap z).hom u =
              w := ⟨(inv ((a3b2_point k 0 ≫ a3b2_lineToBase k).residueFieldMap z)).hom w, by
                rw [← CommRingCat.comp_apply, IsIso.inv_hom_id, CommRingCat.id_apply]⟩
          rw [h1] at hu
          exact ⟨_, hu⟩
        exact (ConcreteCategory.isIso_iff_bijective _).2
          ⟨RingHom.injective _, hsurj⟩
      have : Smooth ((pullback.snd D.toLine (a3b2_point k 0)).fiberToSpecResidueField z) :=
        by
          change Smooth (pullback.snd _ _)
          infer_instance
      exact @a3b4b_smooth_of_isPullback_iso _ _ _ _ _ _ _ _
        (isPullback_fiberToSpecResidueField_of_isPullback (IsPullback.of_hasPullback _ _) z)
        inferInstance this
  refine ⟨hL, ?_, hN⟩
  rw [D.w]
  infer_instance

end HodgeLean.Adapters
