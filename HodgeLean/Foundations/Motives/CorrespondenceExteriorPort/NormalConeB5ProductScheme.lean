module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5Image
public import HodgeLean.Foundations.GeometricIntegralitySchemes

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry

def a3b5_productSubschemeIso {X Y B : Scheme} (p : X ⟶ B) (q : Y ⟶ B)
    (I : X.IdealSheafData) (J : Y.IdealSheafData) :
    (I.comap (pullback.fst p q) ⊔ J.comap (pullback.snd p q)).subscheme ≅
      pullback (I.subschemeι ≫ p) (J.subschemeι ≫ q) := by
  let K := I.comap (pullback.fst p q) ⊔ J.comap (pullback.snd p q)
  let f := K.subschemeMap I (pullback.fst p q)
    (Scheme.IdealSheafData.le_map_iff_comap_le.mpr le_sup_left)
  let g := K.subschemeMap J (pullback.snd p q)
    (Scheme.IdealSheafData.le_map_iff_comap_le.mpr le_sup_right)
  have hf : f ≫ I.subschemeι = K.subschemeι ≫ pullback.fst p q := by simp [f]
  have hg : g ≫ J.subschemeι = K.subschemeι ≫ pullback.snd p q := by simp [g]
  let a : K.subscheme ⟶ pullback (I.subschemeι ≫ p) (J.subschemeι ≫ q) :=
    pullback.lift f g (by
      simp only [← Category.assoc, hf, hg]
      simp only [Category.assoc, pullback.condition])
  let b := pullback.map (I.subschemeι ≫ p) (J.subschemeι ≫ q) p q
    I.subschemeι J.subschemeι (𝟙 B) (by simp) (by simp)
  have hI : I ≤ (b ≫ pullback.fst p q).ker := by
    simpa [b] using Scheme.Hom.le_ker_comp
      (pullback.fst (I.subschemeι ≫ p) (J.subschemeι ≫ q)) I.subschemeι
  have hJ : J ≤ (b ≫ pullback.snd p q).ker := by
    simpa [b] using Scheme.Hom.le_ker_comp
      (pullback.snd (I.subschemeι ≫ p) (J.subschemeι ≫ q)) J.subschemeι
  have hK : K ≤ b.ker := by
    apply sup_le
    · exact Scheme.IdealSheafData.le_map_iff_comap_le.mp
        (by simpa only [Scheme.Hom.ker_comp] using hI)
    · exact Scheme.IdealSheafData.le_map_iff_comap_le.mp
        (by simpa only [Scheme.Hom.ker_comp] using hJ)
  let d := IsClosedImmersion.lift K.subschemeι b (by simpa using hK)
  have hd : d ≫ K.subschemeι = b := IsClosedImmersion.lift_fac _ _ _
  refine ⟨a, d, ?_, ?_⟩
  · apply (cancel_mono K.subschemeι).mp
    simp only [Category.assoc, hd, Category.id_comp]
    apply pullback.hom_ext
    · simp [a, b, Category.assoc, f]
    · simp [a, b, Category.assoc, g]
  · apply pullback.hom_ext
    · apply (cancel_mono I.subschemeι).mp
      simp only [a, Category.assoc, pullback.lift_fst_assoc, Category.id_comp, hf]
      rw [← Category.assoc, hd]
      simp [b]
    · apply (cancel_mono J.subschemeι).mp
      simp only [a, Category.assoc, pullback.lift_snd_assoc, Category.id_comp, hg]
      rw [← Category.assoc, hd]
      simp [b]

theorem a3b5_productSubschemeIso_inv_ι {X Y B : Scheme} (p : X ⟶ B) (q : Y ⟶ B)
    (I : X.IdealSheafData) (J : Y.IdealSheafData) :
    (a3b5_productSubschemeIso p q I J).inv ≫
      (I.comap (pullback.fst p q) ⊔ J.comap (pullback.snd p q)).subschemeι =
    pullback.map (I.subschemeι ≫ p) (J.subschemeι ≫ q) p q
      I.subschemeι J.subschemeι (𝟙 B) (by simp) (by simp) := by
  simp only [a3b5_productSubschemeIso, IsClosedImmersion.lift_fac]

#print axioms a3b5_productSubschemeIso_inv_ι

set_option backward.isDefEq.respectTransparency false in

theorem a3b5_productIdeal_isIntegral {Y : Scheme.{0}}
    (p : Y ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType p] (u v : Y) :
    IsIntegral (a3b3_productIdeal p u v).subscheme := by
  have : IsIntegral (ccm3_primeIdeal Y u).subscheme :=
    inferInstanceAs (IsIntegral (cycleComponent Y u))
  have : IsIntegral (ccm3_primeIdeal Y v).subscheme :=
    inferInstanceAs (IsIntegral (cycleComponent Y v))
  have := HodgeLean.Foundations.isIntegral_pullback_of_isAlgClosed ℂ
    (ccm3_primeIdeal Y u).subscheme (ccm3_primeIdeal Y v).subscheme
    ((ccm3_primeIdeal Y u).subschemeι ≫ p) ((ccm3_primeIdeal Y v).subschemeι ≫ p)
  exact IsIntegral.of_isIso
    (a3b5_productSubschemeIso p p (ccm3_primeIdeal Y u) (ccm3_primeIdeal Y v)).inv

#print axioms a3b5_productIdeal_isIntegral
#print axioms a3b5_productSubschemeIso
end HodgeLean.Adapters
