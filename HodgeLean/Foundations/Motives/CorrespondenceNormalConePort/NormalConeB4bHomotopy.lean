module

public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4bCup
public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4aHomotopy
public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4aHomotopyCentre

@[expose] public section

/-! # Normal-cone specialization helpers
-/

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry AlgebraicTopology.Singular

theorem a3b4b_supportPair_homotopy {T T' : TopCat.{0}} (f₀ f₁ : T ⟶ T') (S : Set T)
    (S' : Set T') (H : ContinuousMap.Homotopy f₀.hom f₁.hom)
    (hH : ∀ t x, H (t, x) ∈ S' → x ∈ S) (h₀ : ∀ x, f₀ x ∈ S' → x ∈ S)
    (h₁ : ∀ x, f₁ x ∈ S' → x ∈ S) (n : ℕ) :
    relativeCohomologyMap ℚ n (a3b4_supportPairMap f₀ S S' h₀) =
      relativeCohomologyMap ℚ n (a3b4_supportPairMap f₁ S S' h₁) := by
  refine a3b4a_relativeCohomologyMap_congr_homotopy
    { fst := H
      snd :=
        { toFun := fun p : unitInterval × ↥(Sᶜ) =>
            (⟨H (p.1, p.2.1), fun h => p.2.2 (hH _ _ h)⟩ : ↥(S'ᶜ))
          continuous_toFun := by fun_prop
          map_zero_left := fun a : ↥(Sᶜ) => Subtype.ext (H.apply_zero a.1)
          map_one_left := fun a : ↥(Sᶜ) => Subtype.ext (H.apply_one a.1) }
      w := by
        ext p
        rfl } n

section Diagonal
variable {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of ℂ)}

theorem a3b4b_toImage_fst :
    (pullback.diagonal p).toImage ≫ (a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p =
      𝟙 Y := by
  change (pullback.diagonal p).toImage ≫ (pullback.diagonal p).imageι ≫ _ = _
  rw [Scheme.Hom.toImage_imageι_assoc, pullback.diagonal_fst]

theorem a3b4b_toImage_comp :
    (pullback.diagonal p).toImage ≫ (a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p ≫ p =
      p := by
  change (pullback.diagonal p).toImage ≫ (pullback.diagonal p).imageι ≫ _ = _
  rw [Scheme.Hom.toImage_imageι_assoc, pullback.diagonal_fst_assoc]

theorem a3b4b_fst_toImage [IsSeparated p] :
    ((pullback.diagonal p).imageι ≫ pullback.fst p p) ≫ (pullback.diagonal p).toImage =
      𝟙 (pullback.diagonal p).image := by
  have hid : (pullback.diagonal p).toImage ≫ (pullback.diagonal p).imageι ≫ pullback.fst p p =
      𝟙 Y := a3b4b_toImage_fst
  rw [IsIso.eq_inv_of_hom_inv_id hid, IsIso.inv_hom_id]

def a3b4b_diagPoint (p : Y ⟶ Spec (CommRingCat.of ℂ)) :
    a3b4_an p ⟶ a3b4_an ((a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p ≫ p) :=
  a3b4_anMap (pullback.diagonal p).toImage a3b4b_toImage_comp

theorem a3b4b_diagPoint_fst (y : a3b4_an p) :
    a3b4_anMap (q' := p) ((a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p)
      (by simp only [Category.assoc]) (a3b4b_diagPoint p y) = y :=
  a3b4b_anMap_retract _ _ _ _ a3b4b_toImage_fst y

theorem a3b4b_eq_diagPoint [IsSeparated p]
    (z : a3b4_an ((a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p ≫ p)) :
    a3b4b_diagPoint p (a3b4_anMap (q' := p) ((a3b3_diagonalIdeal p).subschemeι ≫
      pullback.fst p p) (by simp only [Category.assoc]) z) = z :=
  a3b4b_anMap_retract _ _ _ _ a3b4b_fst_toImage z

variable [LocallyOfFiniteType p] [IsSeparated p]
    (DI : A3b2Deformation ℂ (a3b3_diagonalIdeal p).subscheme
      ((a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p ≫ p)
      ((a3b3_diagonalIdeal p).comap (a3b3_diagonalIdeal p).subschemeι))

def a3b4b_centrePsi :
    a3b4_an (DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p ≫ p) ≃ₜ
      a3b4_an ((a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p ≫ p) × ℂ :=
  (a3b4a_centreFamily_isHomeomorph (a3b3_diagonalIdeal p) DI).homeomorph _

omit [IsSeparated p] in
theorem a3b4b_centrePsi_apply
    (z : a3b4_an (DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p ≫ p)) :
    a3b4b_centrePsi DI z = (a3b4_anMap DI.toX rfl z,
      a3b4a_lineCoord (a3b4_anMap (q' := a3b2_lineToBase ℂ) DI.toLine DI.w.symm z)) := rfl

theorem a3b4b_centrePsi_eq
    (z : a3b4_an (DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p ≫ p))
    (y : a3b4_an p) (t : ℂ)
    (hy : a3b4_anMap (q' := p) (DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p)
      (by simp only [Category.assoc]) z = y)
    (ht : a3b4a_lineCoord (a3b4_anMap (q' := a3b2_lineToBase ℂ) DI.toLine DI.w.symm z) = t) :
    z = (a3b4b_centrePsi DI).symm (a3b4b_diagPoint p y, t) := by
  rw [Homeomorph.eq_symm_apply, a3b4b_centrePsi_apply, ht, ← hy,
    ← a3b4a_anMap_comp DI.toX ((a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p) rfl
      (by simp only [Category.assoc]), a3b4b_eq_diagPoint]

omit [IsSeparated p] in
theorem a3b4b_centrePsi_symm_fst (y : a3b4_an p) (t : ℂ) :
    a3b4_anMap (q' := p) (DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p)
      (by simp only [Category.assoc])
      ((a3b4b_centrePsi DI).symm (a3b4b_diagPoint p y, t)) = y := by
  rw [← a3b4a_anMap_comp DI.toX ((a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p) rfl
    (by simp only [Category.assoc])]
  have h1 : ∀ x, a3b4_anMap DI.toX rfl ((a3b4b_centrePsi DI).symm x) = x.1 := fun x =>
    congrArg Prod.fst ((a3b4b_centrePsi DI).apply_symm_apply x)
  rw [h1, a3b4b_diagPoint_fst]

omit [IsSeparated p] in
theorem a3b4b_centrePsi_symm_line (y : a3b4_an p) (t : ℂ) :
    a3b4a_lineCoord (a3b4_anMap (q' := a3b2_lineToBase ℂ) DI.toLine DI.w.symm
      ((a3b4b_centrePsi DI).symm (a3b4b_diagPoint p y, t))) = t :=
  congrArg Prod.snd ((a3b4b_centrePsi DI).apply_symm_apply (a3b4b_diagPoint p y, t))

def a3b4b_centreSection (t : ℂ) : C(a3b4_an p,
    a3b4_an (DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p ≫ p)) :=
  ⟨fun y => (a3b4b_centrePsi DI).symm (a3b4b_diagPoint p y, t), by fun_prop⟩

theorem a3b4b_centreFamily_homotopy
    (σ₀ σ₁ : C(a3b4_an p,
      a3b4_an (DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p ≫ p)))
    (hσ₀ : ∀ y, a3b4_anMap (q' := p)
      (DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p)
      (by simp only [Category.assoc]) (σ₀ y) = y)
    (htσ₀ : ∀ y, a3b4a_lineCoord
      (a3b4_anMap (q' := a3b2_lineToBase ℂ) DI.toLine DI.w.symm (σ₀ y)) = 0)
    (hσ₁ : ∀ y, a3b4_anMap (q' := p)
      (DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p)
      (by simp only [Category.assoc]) (σ₁ y) = y)
    (htσ₁ : ∀ y, a3b4a_lineCoord
      (a3b4_anMap (q' := a3b2_lineToBase ℂ) DI.toLine DI.w.symm (σ₁ y)) = 1) :
    ∃ H : ContinuousMap.Homotopy σ₀ σ₁, ∀ t y,
      a3b4_anMap (q' := p) (DI.toX ≫ (a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p)
        (by simp only [Category.assoc]) (H (t, y)) = y := by
  refine ⟨{ toFun := fun q => (a3b4b_centrePsi DI).symm (a3b4b_diagPoint p q.2, ((q.1 : ℝ) : ℂ))
            continuous_toFun := by fun_prop
            map_zero_left := fun y => ?_
            map_one_left := fun y => ?_ }, fun t y => ?_⟩
  · simp only [Set.Icc.coe_zero, Complex.ofReal_zero]
    exact (a3b4b_centrePsi_eq DI _ y 0 (hσ₀ y) (htσ₀ y)).symm
  · simp only [Set.Icc.coe_one, Complex.ofReal_one]
    exact (a3b4b_centrePsi_eq DI _ y 1 (hσ₁ y) (htσ₁ y)).symm
  · change a3b4_anMap _ _ ((a3b4b_centrePsi DI).symm (a3b4b_diagPoint p y, _)) = y
    rw [← a3b4a_anMap_comp DI.toX ((a3b3_diagonalIdeal p).subschemeι ≫ pullback.fst p p) rfl
      (by simp only [Category.assoc])]
    have h1 : ∀ x, a3b4_anMap DI.toX rfl ((a3b4b_centrePsi DI).symm x) = x.1 := fun x =>
      congrArg Prod.fst ((a3b4b_centrePsi DI).apply_symm_apply x)
    rw [h1, a3b4b_diagPoint_fst]

end Diagonal

end HodgeLean.Adapters
