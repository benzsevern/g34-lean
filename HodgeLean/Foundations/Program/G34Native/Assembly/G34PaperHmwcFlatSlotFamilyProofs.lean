module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcDefs
import HodgeLean.Foundations.Library.Hilbert.RelativeHilbertUniversalPullback
import HodgeLean.Foundations.Library.Hilbert.GeometricFibreDimensionChecks
import HodgeLean.Foundations.Library.Hilbert.FlatGenericFibreCoheight
import HodgeLean.Foundations.Library.Hilbert.SlotFibreIdeal

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Hilbert HodgeLean.Foundations.Library.Families.WeilModuli
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwc

open G34PaperModuli G34PaperModuliA2W

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "CSpec" => Spec (CommRingCat.of ℂ)

namespace G34PaperHmwcProofs

private theorem geometricSlotComponent_le {M : Over CSpec} {X S : Scheme.{0}}
    (f : X ⟶ M.left) (g : S ⟶ M.left) (n : ℕ) (pol : X ⟶ (degreeProjectiveSpace n).left)
    (hover : f ≫ M.hom = pol ≫ (degreeProjectiveSpace n).hom)
    [IsClosedImmersion (pullback.lift f pol hover)]
    (P : Polynomial ℚ) (hP : P.natDegree = 4) (K : (pullback f g).IdealSheafData)
    (hK : IsRelativeHilbertFamily f g
      (fun d ↦ (Scheme.Modules.pullback pol).obj (projectiveDegreeTwist n d)) P K)
    (s : S) :
    let z : Spec (.of (AlgebraicClosure (S.residueField s))) ⟶ S :=
      residueGeometricPointMap (Over.mk (g ≫ M.hom)) s
    ∀ C : irreducibleComponents (pullback (K.subschemeι ≫ pullback.snd f g) z : Scheme.{0}),
      topologicalKrullDim C.val ≤ (4 : WithBot ℕ∞) := by
  intro z C
  have hne : P ≠ 0 := by
    intro he
    rw [he, Polynomial.natDegree_zero] at hP
    exact (by decide : (0 : ℕ) ≠ 4) hP
  have hdim := GeometricFibreDimensionChecks.relativeHilbert_geometricResidue_component_check
    M f g n pol hover P hne K hK s
  let a := pullbackBaseComparison f g z
  let J := K.comap a
  have ha : IsPullback a (pullback.snd f (z ≫ g)) (pullback.snd f g) z := by
    apply IsPullback.of_right (h₂₂ := g) (v₁₃ := f) (h₁₂ := pullback.fst f g)
    · simpa only [a, pullbackBaseComparison, pullback.map, pullback.lift_fst, Category.comp_id]
        using IsPullback.of_hasPullback f (z ≫ g)
    · simp only [a, pullbackBaseComparison, pullback.map, pullback.lift_snd]
    · exact IsPullback.of_hasPullback f g
  let e := K.comapIso a ≪≫ ((IsPullback.of_hasPullback a K.subschemeι).flip.paste_vert ha).isoPullback
  let h : J.subscheme ≃ₜ (pullback (K.subschemeι ≫ pullback.snd f g) z : Scheme.{0}) :=
    e.hom.homeomorph
  obtain ⟨x, hx⟩ := C.property.1.nonempty
  let D : irreducibleComponents J.subscheme := ⟨h ⁻¹' C.val,
    preimage_mem_irreducibleComponents C.property h.isOpenEmbedding
      ⟨x, hx, h.symm x, h.apply_symm_apply x⟩⟩
  have hD : topologicalKrullDim D.val ≤ (4 : WithBot ℕ∞) := by
    change topologicalKrullDim D.val ≤ ((4 : ℕ) : WithBot ℕ∞)
    rw [← hP]
    exact hdim.2 ⟨D, rfl⟩
  have he : (h.symm ⁻¹' (D.val : Set J.subscheme)) = C.val := by
    ext x
    change h (h.symm x) ∈ C.val ↔ x ∈ C.val
    rw [h.apply_symm_apply]
  have hl := (h.symm.isEmbedding.restrictPreimage D.val).isInducing.topologicalKrullDim_le
  rw [he] at hl
  exact hl.trans hD

private theorem pullbackCongr_fst {X Y Z : Scheme.{0}} (f : X ⟶ Z) {g₁ g₂ : Y ⟶ Z}
    (h : g₁ = g₂) : (pullback.congrHom (rfl : f = f) h).hom ≫ pullback.fst f g₂ =
      pullback.fst f g₁ := by
  rw [pullback.congrHom_hom, pullback.map, pullback.lift_fst, Category.comp_id]

private theorem pullbackCongr_snd {X Y Z : Scheme.{0}} (f : X ⟶ Z) {g₁ g₂ : Y ⟶ Z}
    (h : g₁ = g₂) : (pullback.congrHom (rfl : f = f) h).hom ≫ pullback.snd f g₂ =
      pullback.snd f g₁ := by
  rw [pullback.congrHom_hom, pullback.map, pullback.lift_snd, Category.comp_id]

/-- The pullback of the universal flat closed subscheme along a resolved slot.
Source: G34 v1.5, §6, proof of Lemma 6.1 `lem:locus`,
`weil-qsqrt3-v1.5.tex` lines 357–359 (checked against source). -/
theorem flatHilbertSlotFamily_aux {M : Over CSpec} {A : RelativeAbelianScheme M.left}
    {q : B → ComplexPoint M} {fibreIso : ∀ m : B, (b1_complexFiber A (q m)).total ≅ ((F).univ m).X}
    {H : HilbertModel M A q fibreIso} (R : ResolvedWords H) (i : R.index) (j : Fin (R.length i)) :
    Nonempty (ResolvedSlotFamily R i j) := by
  let S := R.source i
  let f := A.total.hom
  let g := (R.toBase i).left
  let t := pullback.snd f g
  let P := R.poly i j
  let U := H.representative P.val P.property
  let K := U.universal.comap (pullback.map f g f U.space.hom (𝟙 _) (R.slot i j) (𝟙 _)
    (by simp only [Category.id_comp, Category.comp_id]) (by rw [Category.comp_id, R.slotOver i j]))
  have hK := U.isRelativeHilbertFamily_universal_comap
    (Over.homMk (U := Over.mk g) (R.slot i j) (R.slotOver i j))
  letI : Flat (K.subschemeι ≫ t) := hK.1
  have hg : g ≫ M.hom = S.hom := Over.w (R.toBase i)
  letI : Smooth (g ≫ M.hom) := hg.symm ▸ R.smooth i
  letI : QuasiCompact (g ≫ M.hom) := hg.symm ▸ R.quasiCompact i
  letI : IsSeparated (g ≫ M.hom) := hg.symm ▸ R.separated i
  letI : SmoothOfRelativeDimension 8 f := H.fibreDimension
  letI : SmoothOfRelativeDimension 8 t := inferInstanceAs
    (SmoothOfRelativeDimension 8 (pullback.snd f g))
  letI : IsProper t := inferInstanceAs (IsProper (pullback.snd f g))
  letI : Smooth t := inferInstanceAs (Smooth (pullback.snd f g))
  letI : LocallyOfFiniteType (Over.mk (t ≫ g ≫ M.hom)).hom :=
    inferInstanceAs (LocallyOfFiniteType (t ≫ g ≫ M.hom))
  letI : QuasiCompact (Over.mk (t ≫ g ≫ M.hom)).hom :=
    inferInstanceAs (QuasiCompact (t ≫ g ≫ M.hom))
  letI : IsNoetherian (pullback f g) :=
    HodgeLean.Adapters.a2_isNoetherian_of_finiteType (Over.mk (t ≫ g ≫ M.hom))
  letI : LocallyOfFiniteType M.hom := H.finiteType
  letI : QuasiCompact M.hom := H.quasiCompact
  letI : IsSeparated M.hom := H.separated
  letI := H.spaces.projectiveEmbedding
  have hcodim := (FlatGenericFibreCoheight.imageCycle_coheight_of_geometricGenericFibre
    K.subschemeι t 8 4 (fun s _ C ↦ geometricSlotComponent_le f g H.spaces.polarizationDim
      H.spaces.polarization H.spaces.polarizationOverBase P.val P.property K hK s C)).2
  let pointAt (s : S.left ⟶ CSpec) (hs : s = S.hom) (p : R.space i) :
      ComplexPoint (Over.mk s) :=
    Over.homMk (R.point i p).left (by
      change (R.point i p).left ≫ s = 𝟙 _
      rw [hs]
      exact Over.w (R.point i p))
  have hpoint (s : S.left ⟶ CSpec) (hs : s = S.hom) : HEq (pointAt s hs) (R.point i) := by
    subst s
    apply heq_of_eq
    funext p
    exact Over.OverMorphism.ext rfl
  let σ := pointAt (g ≫ M.hom) hg
  have hcontinuous (s : S.left ⟶ CSpec) (hs : s = S.hom) : Continuous (pointAt s hs) := by
    subst s
    rw [eq_of_heq (hpoint S.hom rfl)]
    exact R.continuous_point i
  have hσ (p : R.space i) : (σ p).left ≫ g = (q (R.projection i p)).left :=
    congrArg (fun a : ComplexPoint M ↦ a.left) (R.pointOver i p)
  let inv (p : R.space i) := (Over.forget CSpec).mapIso (fibreIso (R.projection i p)).symm
  let compare (p : R.space i) : pullback f (q (R.projection i p)).left ≅ pullback f ((σ p).left ≫ g) :=
    pullback.congrHom rfl (hσ p).symm
  let pasting (p : R.space i) := pullbackLeftPullbackSndIso f g (σ p).left
  let φ (p : R.space i) := inv p ≪≫ compare p ≪≫ (pasting p).symm
  have hcFst (p : R.space i) : (compare p).hom ≫ pullback.fst f ((σ p).left ≫ g) =
      pullback.fst f (q (R.projection i p)).left := pullbackCongr_fst f (hσ p).symm
  have hcSnd (p : R.space i) : (compare p).hom ≫ pullback.snd f ((σ p).left ≫ g) =
      pullback.snd f (q (R.projection i p)).left := pullbackCongr_snd f (hσ p).symm
  have hfst (p : R.space i) : (φ p).hom ≫ pullback.fst t (σ p).left ≫ pullback.fst f g =
      (inv p).hom ≫ pullback.fst f (q (R.projection i p)).left := by
    change ((inv p).hom ≫ (compare p).hom ≫ (pasting p).inv) ≫
      pullback.fst t (σ p).left ≫ pullback.fst f g = _
    refine (Category.assoc _ _ _).trans (congrArg ((inv p).hom ≫ ·) ?_)
    exact (Category.assoc _ _ _).trans ((congrArg ((compare p).hom ≫ ·)
      (pullbackLeftPullbackSndIso_inv_fst f g (σ p).left)).trans (hcFst p))
  have hsnd (p : R.space i) : (φ p).hom ≫ pullback.snd t (σ p).left =
      ((F).univ (R.projection i p)).X.hom := by
    change ((inv p).hom ≫ (compare p).hom ≫ (pasting p).inv) ≫ pullback.snd t (σ p).left = _
    refine (Category.assoc _ _ _).trans ((congrArg ((inv p).hom ≫ ·) ?_).trans
      (Over.w (fibreIso (R.projection i p)).inv))
    exact (Category.assoc _ _ _).trans ((congrArg ((compare p).hom ≫ ·)
      (pullbackLeftPullbackSndIso_inv_snd_snd f g (σ p).left)).trans (hcSnd p))
  refine ⟨⟨{
    S := S.left
    g := g
    K := K
    flat := hK.1
    codim := hcodim
    σ := σ
    continuous_σ := hcontinuous _ hg
    σ_over := fun p ↦ Over.OverMorphism.ext (hσ p)
    φ := φ
    φ_over := fun p ↦ ?_
    φ_fibreIso := hfst
    ideal := fun p ↦ ?_ }, rfl, HEq.rfl, hpoint _ hg, HEq.rfl⟩⟩
  · have hw : (σ p).left ≫ g ≫ M.hom = 𝟙 _ := Over.w (σ p)
    rw [Category.assoc, pullback.condition_assoc, hw, Category.comp_id, hsnd]
  · let a := Spread.sameFamilyResolvedPoint (R.toBase i) (R.point i p) (R.slot i j)
      (R.pointOver i p) (R.slotOver i j)
    have haOver : a.left ≫ U.space.hom = (q (R.projection i p)).left := Over.w a
    have hlOver : pullback.fst f (q (R.projection i p)).left ≫ f =
        (pullback.snd f (q (R.projection i p)).left ≫ a.left) ≫ U.space.hom := by
      rw [Category.assoc, haOver, pullback.condition]
    let l : pullback f (q (R.projection i p)).left ⟶ pullback f U.space.hom :=
      pullback.lift (pullback.fst f (q (R.projection i p)).left)
        (pullback.snd f _ ≫ a.left) hlOver
    let b := (σ p).left ≫ R.slot i j
    have hab : b ≫ U.space.hom = (σ p).left ≫ g :=
      (Category.assoc (σ p).left (R.slot i j) U.space.hom).trans
        (congrArg ((σ p).left ≫ ·) (R.slotOver i j))
    let slotCompare : pullback f ((σ p).left ≫ g) ≅ pullback f (b ≫ U.space.hom) :=
      pullback.congrHom rfl hab.symm
    let slotPasting := pullbackLeftPullbackSndIso f U.space.hom b
    let e := pasting p ≪≫ slotCompare ≪≫ slotPasting.symm
    have hcomp : (φ p).hom ≫ e.hom = (inv p).hom ≫ (compare p).hom ≫
        slotCompare.hom ≫ slotPasting.inv := by
      change ((inv p).hom ≫ (compare p).hom ≫ (pasting p).inv) ≫
        (pasting p).hom ≫ slotCompare.hom ≫ slotPasting.inv = _
      refine (Category.assoc _ _ _).trans (congrArg ((inv p).hom ≫ ·) ?_)
      exact (Category.assoc _ _ _).trans (congrArg ((compare p).hom ≫ ·)
        ((pasting p).inv_hom_id_assoc (slotCompare.hom ≫ slotPasting.inv)))
    have hsFst : slotCompare.hom ≫ pullback.fst f (b ≫ U.space.hom) =
        pullback.fst f ((σ p).left ≫ g) := pullbackCongr_fst f hab.symm
    have hsSnd : slotCompare.hom ≫ pullback.snd f (b ≫ U.space.hom) =
        pullback.snd f ((σ p).left ≫ g) := pullbackCongr_snd f hab.symm
    let v := pullback.fst (pullback.snd f U.space.hom) b
    have hpull {Y : Scheme.{0}} (w : pullback f U.space.hom ⟶ Y) :
        ((φ p).hom ≫ e.hom ≫ v) ≫ w = (inv p).hom ≫ (compare p).hom ≫
          (slotCompare.hom ≫ slotPasting.inv) ≫ v ≫ w := by
      calc
        _ = ((φ p).hom ≫ e.hom) ≫ v ≫ w :=
          (congrArg (· ≫ w) (Category.assoc (φ p).hom e.hom v).symm).trans (Category.assoc _ _ _)
        _ = _ := (congrArg (· ≫ v ≫ w) hcomp).trans ((Category.assoc _ _ _).trans
          (congrArg ((inv p).hom ≫ ·) (Category.assoc _ _ _)))
    have hrestrict : (φ p).hom ≫ e.hom ≫ v =
        (inv p).hom ≫ l := by
      apply pullback.hom_ext
      · have hv : (slotCompare.hom ≫ slotPasting.inv) ≫ v ≫ pullback.fst f U.space.hom =
            pullback.fst f ((σ p).left ≫ g) := (Category.assoc _ _ _).trans
          ((congrArg (slotCompare.hom ≫ ·)
            (pullbackLeftPullbackSndIso_inv_fst f U.space.hom b)).trans hsFst)
        exact (hpull _).trans ((congrArg ((inv p).hom ≫ (compare p).hom ≫ ·) hv).trans
          ((congrArg ((inv p).hom ≫ ·) (hcFst p)).trans
            ((Category.assoc _ _ _).trans (congrArg ((inv p).hom ≫ ·)
              (pullback.lift_fst _ _ _))).symm))
      · have hv : (slotCompare.hom ≫ slotPasting.inv) ≫ v ≫ pullback.snd f U.space.hom =
            pullback.snd f ((σ p).left ≫ g) ≫ b := (Category.assoc _ _ _).trans
          ((congrArg (slotCompare.hom ≫ ·)
            (pullbackLeftPullbackSndIso_inv_fst_snd f U.space.hom b)).trans
              ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ b) hsSnd)))
        have hb : (compare p).hom ≫ pullback.snd f ((σ p).left ≫ g) ≫ b =
            pullback.snd f (q (R.projection i p)).left ≫ b :=
          (Category.assoc _ _ _).symm.trans (congrArg (· ≫ b) (hcSnd p))
        exact (hpull _).trans ((congrArg ((inv p).hom ≫ (compare p).hom ≫ ·) hv).trans
          ((congrArg ((inv p).hom ≫ ·) hb).trans
            ((Category.assoc _ _ _).trans (congrArg ((inv p).hom ≫ ·)
              (pullback.lift_snd _ _ _))).symm))
    change U.universal.comap ((inv p).hom ≫ l) = K.comap ((φ p).hom ≫ pullback.fst t (σ p).left)
    have he := SlotFibreIdeal.comap_fibre_of_slot f U.space.hom g (R.slot i j)
      (R.slotOver i j) (σ p).left U.universal
    change K.comap (pullback.fst t (σ p).left) =
      (U.universal.comap (pullback.fst (pullback.snd f U.space.hom) b)).comap e.hom at he
    rw [Scheme.IdealSheafData.comap_comp K, he, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, Category.assoc, hrestrict]

end G34PaperHmwcProofs

#print axioms G34PaperHmwcProofs.flatHilbertSlotFamily_aux

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwc
