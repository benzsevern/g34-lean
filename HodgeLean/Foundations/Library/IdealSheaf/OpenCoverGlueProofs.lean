module
-- shake: keep-all

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.RelativeGluing
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! # Proofs for gluing ideal sheaves along an open cover

Existence half: ideal sheaves on the members of an open cover of a scheme that agree on the
pairwise overlaps (pulled back along the two projections of the fibre product) come from one
ideal sheaf on the scheme. The uniqueness half is `idealSheafData_eq_of_comap_openCover` in
`HodgeLean.Foundations.Library.IdealSheaf.OpenCoverGlue`.

Route: the opens of `X` contained in the range of some member of the cover form a locally
directed open cover `goodCover` (ordered by inclusion). On each such open `V` the ideal
`localIdeal V` is the pullback of `J i` for a chosen member `i` containing `V`; by the overlap
premise (`comap_eq_of_comp_eq`) it does not depend on the choice. The closed subschemes of the
`localIdeal V` form a relative gluing datum (Stacks 01LH, Mathlib `RelativeGluingData`), so they
glue to a closed immersion into `X`; its kernel is the glued ideal sheaf.
-/

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeLean.Foundations.Library.IdealSheaf

namespace OpenCoverGlueProofs

variable {X : Scheme.{u}} (𝒰 : X.OpenCover) (J : ∀ i, (𝒰.X i).IdealSheafData)

/-- The overlap premise for an arbitrary commuting pair of maps into two members. -/
theorem comap_eq_of_comp_eq
    (hJ : ∀ i j, (J i).comap (pullback.fst (𝒰.f i) (𝒰.f j)) =
      (J j).comap (pullback.snd (𝒰.f i) (𝒰.f j)))
    {W : Scheme.{u}} {i j : 𝒰.I₀} (a : W ⟶ 𝒰.X i) (b : W ⟶ 𝒰.X j)
    (h : a ≫ 𝒰.f i = b ≫ 𝒰.f j) : (J i).comap a = (J j).comap b := by
  have e₁ : pullback.lift a b h ≫ pullback.fst (𝒰.f i) (𝒰.f j) = a := pullback.lift_fst _ _ _
  have e₂ : pullback.lift a b h ≫ pullback.snd (𝒰.f i) (𝒰.f j) = b := pullback.lift_snd _ _ _
  calc (J i).comap a = (J i).comap (pullback.lift a b h ≫ pullback.fst (𝒰.f i) (𝒰.f j)) := by
        rw [e₁]
    _ = ((J i).comap (pullback.fst (𝒰.f i) (𝒰.f j))).comap (pullback.lift a b h) :=
        Scheme.IdealSheafData.comap_comp _ _ _
    _ = ((J j).comap (pullback.snd (𝒰.f i) (𝒰.f j))).comap (pullback.lift a b h) := by
        rw [hJ i j]
    _ = (J j).comap (pullback.lift a b h ≫ pullback.snd (𝒰.f i) (𝒰.f j)) :=
        (Scheme.IdealSheafData.comap_comp _ _ _).symm
    _ = (J j).comap b := by rw [e₂]

/-- The opens of `X` contained in the range of some member of `𝒰`. -/
abbrev GoodOpens : Type u := {V : X.Opens // ∃ i, V ≤ (𝒰.f i).opensRange}

/-- The open cover of `X` by the opens contained in the range of some member of `𝒰`. -/
abbrev goodCover : X.OpenCover where
  I₀ := GoodOpens 𝒰
  X V := V.1.toScheme
  f V := V.1.ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun _ => inferInstance⟩
    refine ⟨⟨(𝒰.f (𝒰.idx x)).opensRange, 𝒰.idx x, le_rfl⟩, ?_⟩
    change x ∈ Set.range (Scheme.Opens.ι (𝒰.f (𝒰.idx x)).opensRange)
    rw [Scheme.Opens.range_ι]
    exact 𝒰.covers x

instance : Preorder (goodCover 𝒰).I₀ := inferInstanceAs (Preorder (GoodOpens 𝒰))

theorem goodCover_le_iff {V W : (goodCover 𝒰).I₀} :
    V ≤ W ↔ ((goodCover 𝒰).f V).opensRange ≤ ((goodCover 𝒰).f W).opensRange := by
  change V.1 ≤ W.1 ↔ V.1.ι.opensRange ≤ W.1.ι.opensRange
  rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]

theorem goodCover_isBasis :
    TopologicalSpace.Opens.IsBasis (Set.range fun V => ((goodCover 𝒰).f V).opensRange) := by
  rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
  intro U x hx
  let V : GoodOpens 𝒰 := ⟨U ⊓ (𝒰.f (𝒰.idx x)).opensRange, 𝒰.idx x, inf_le_right⟩
  refine ⟨U ⊓ (𝒰.f (𝒰.idx x)).opensRange, ⟨V, Scheme.Opens.opensRange_ι _⟩, ⟨hx, 𝒰.covers x⟩,
    inf_le_left⟩

noncomputable instance : (goodCover 𝒰).LocallyDirected :=
  Scheme.Cover.LocallyDirected.ofIsBasisOpensRange (goodCover_le_iff 𝒰) (goodCover_isBasis 𝒰)

/-- A chosen member of `𝒰` whose range contains the good open `V`. -/
noncomputable def chosenIndex (V : GoodOpens 𝒰) : 𝒰.I₀ := V.2.choose

/-- The inclusion of a good open into the chosen member. -/
noncomputable def localLift (V : GoodOpens 𝒰) : V.1.toScheme ⟶ 𝒰.X (chosenIndex 𝒰 V) :=
  IsOpenImmersion.lift (𝒰.f (chosenIndex 𝒰 V)) V.1.ι (by
    rw [Scheme.Opens.range_ι]
    exact V.2.choose_spec)

theorem localLift_fac (V : GoodOpens 𝒰) : localLift 𝒰 V ≫ 𝒰.f (chosenIndex 𝒰 V) = V.1.ι :=
  IsOpenImmersion.lift_fac _ _ _

/-- The ideal on a good open, pulled back from the chosen member. -/
noncomputable def localIdeal (V : GoodOpens 𝒰) : V.1.toScheme.IdealSheafData :=
  (J (chosenIndex 𝒰 V)).comap (localLift 𝒰 V)

variable {𝒰 J}

theorem localIdeal_comap_eq
    (hJ : ∀ i j, (J i).comap (pullback.fst (𝒰.f i) (𝒰.f j)) =
      (J j).comap (pullback.snd (𝒰.f i) (𝒰.f j)))
    {W : Scheme.{u}} (V V' : GoodOpens 𝒰) (a : W ⟶ V.1.toScheme) (b : W ⟶ V'.1.toScheme)
    (h : a ≫ V.1.ι = b ≫ V'.1.ι) :
    (localIdeal 𝒰 J V).comap a = (localIdeal 𝒰 J V').comap b := by
  unfold localIdeal
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp]
  refine comap_eq_of_comp_eq 𝒰 J hJ _ _ ?_
  rw [Category.assoc, Category.assoc, localLift_fac, localLift_fac, h]

theorem localIdeal_comap_trans
    (hJ : ∀ i j, (J i).comap (pullback.fst (𝒰.f i) (𝒰.f j)) =
      (J j).comap (pullback.snd (𝒰.f i) (𝒰.f j)))
    {V W : (goodCover 𝒰).I₀} (f : V ⟶ W) :
    (localIdeal 𝒰 J W).comap ((goodCover 𝒰).trans f) = localIdeal 𝒰 J V := by
  refine (localIdeal_comap_eq hJ W V _ (𝟙 _) ?_).trans (Scheme.IdealSheafData.comap_id _)
  rw [Category.id_comp]
  exact Scheme.Cover.trans_map _ f

theorem localIdeal_le_map_trans
    (hJ : ∀ i j, (J i).comap (pullback.fst (𝒰.f i) (𝒰.f j)) =
      (J j).comap (pullback.snd (𝒰.f i) (𝒰.f j)))
    {V W : (goodCover 𝒰).I₀} (f : V ⟶ W) :
    localIdeal 𝒰 J W ≤ (localIdeal 𝒰 J V).map ((goodCover 𝒰).trans f) :=
  Scheme.IdealSheafData.le_map_iff_comap_le.mpr (localIdeal_comap_trans hJ f).le

/-- The closed subschemes of the local ideals, as a functor on the good opens. -/
noncomputable def glueFunctor
    (hJ : ∀ i j, (J i).comap (pullback.fst (𝒰.f i) (𝒰.f j)) =
      (J j).comap (pullback.snd (𝒰.f i) (𝒰.f j))) :
    (goodCover 𝒰).I₀ ⥤ Scheme.{u} where
  obj V := (localIdeal 𝒰 J V).subscheme
  map {V W} f := Scheme.IdealSheafData.subschemeMap (localIdeal 𝒰 J V) (localIdeal 𝒰 J W)
    ((goodCover 𝒰).trans f) (localIdeal_le_map_trans hJ f)
  map_id V := by
    rw [← cancel_mono (localIdeal 𝒰 J V).subschemeι,
      Scheme.IdealSheafData.subschemeMap_subschemeι, Scheme.Cover.trans_id, Category.comp_id,
      Category.id_comp]
  map_comp f g := by
    rw [← cancel_mono (localIdeal 𝒰 J _).subschemeι]
    simp only [Category.assoc, Scheme.IdealSheafData.subschemeMap_subschemeι,
      Scheme.IdealSheafData.subschemeMap_subschemeι_assoc]
    exact congrArg ((localIdeal 𝒰 J _).subschemeι ≫ ·) (Scheme.Cover.trans_comp _ f g)

/-- The relative gluing datum of the closed subschemes of the local ideals. -/
noncomputable def glueData
    (hJ : ∀ i j, (J i).comap (pullback.fst (𝒰.f i) (𝒰.f j)) =
      (J j).comap (pullback.snd (𝒰.f i) (𝒰.f j))) :
    (goodCover 𝒰).RelativeGluingData where
  functor := glueFunctor hJ
  natTrans :=
    { app V := (localIdeal 𝒰 J V).subschemeι
      naturality V W f := Scheme.IdealSheafData.subschemeMap_subschemeι (localIdeal 𝒰 J V)
        (localIdeal 𝒰 J W) ((goodCover 𝒰).trans f) (localIdeal_le_map_trans hJ f) }
  equifibered V W f := (isPullback_of_isClosedImmersion (localIdeal 𝒰 J V).subschemeι
    (localIdeal 𝒰 J W).subschemeι ((glueFunctor hJ).map f) ((goodCover 𝒰).trans f)
    (Scheme.IdealSheafData.subschemeMap_subschemeι (localIdeal 𝒰 J V) (localIdeal 𝒰 J W)
      ((goodCover 𝒰).trans f) (localIdeal_le_map_trans hJ f)).symm (by
      rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι]
      exact localIdeal_comap_trans hJ f)).flip

end OpenCoverGlueProofs

open OpenCoverGlueProofs in
theorem idealSheafData_exists_comap_openCover_aux {X : Scheme.{u}} (𝒰 : X.OpenCover)
    (J : ∀ i, (𝒰.X i).IdealSheafData)
    (hJ : ∀ i j, (J i).comap (pullback.fst (𝒰.f i) (𝒰.f j)) =
      (J j).comap (pullback.snd (𝒰.f i) (𝒰.f j))) :
    ∃ I : X.IdealSheafData, ∀ i, I.comap (𝒰.f i) = J i := by
  let d := glueData hJ
  have hsq : ∀ V : (goodCover 𝒰).I₀, IsPullback (localIdeal 𝒰 J V).subschemeι
      _ V.1.ι d.toBase := fun V => d.isPullback_natTrans_ι_toBase V
  haveI : IsClosedImmersion d.toBase := by
    refine @IsZariskiLocalAtTarget.of_openCover _ IsClosedImmersion.isZariskiLocalAtTarget _ _ _
      (goodCover 𝒰) fun V => ?_
    have e : pullback.snd d.toBase ((goodCover 𝒰).f V) =
        (hsq V).flip.isoPullback.inv ≫ (localIdeal 𝒰 J V).subschemeι :=
      ((hsq V).flip.isoPullback_inv_snd).symm
    have hc : IsClosedImmersion (pullback.snd d.toBase ((goodCover 𝒰).f V)) := by
      rw [e]
      infer_instance
    exact hc
  have hK : ∀ V : (goodCover 𝒰).I₀, d.toBase.ker.comap V.1.ι = localIdeal 𝒰 J V := by
    intro V
    rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion d.toBase V.1.ι,
      ← Scheme.Hom.ker_comp_of_isIso (hsq V).isoPullback.hom, (hsq V).isoPullback_hom_fst,
      Scheme.IdealSheafData.ker_subschemeι]
  refine ⟨d.toBase.ker, fun j => ?_⟩
  let Vj : (goodCover 𝒰).I₀ := ⟨(𝒰.f j).opensRange, j, le_rfl⟩
  have hr : Set.range (𝒰.f j) ⊆ Set.range Vj.1.ι := by
    rw [Scheme.Opens.range_ι]
    exact fun x hx => hx
  have he : IsOpenImmersion.lift Vj.1.ι (𝒰.f j) hr ≫ Vj.1.ι = 𝒰.f j :=
    IsOpenImmersion.lift_fac _ _ _
  calc d.toBase.ker.comap (𝒰.f j)
      = d.toBase.ker.comap (IsOpenImmersion.lift Vj.1.ι (𝒰.f j) hr ≫ Vj.1.ι) := by rw [he]
    _ = (d.toBase.ker.comap Vj.1.ι).comap (IsOpenImmersion.lift Vj.1.ι (𝒰.f j) hr) :=
        Scheme.IdealSheafData.comap_comp _ _ _
    _ = (localIdeal 𝒰 J Vj).comap (IsOpenImmersion.lift Vj.1.ι (𝒰.f j) hr) := by rw [hK Vj]
    _ = (J j).comap (𝟙 _) := by
        unfold localIdeal
        rw [← Scheme.IdealSheafData.comap_comp]
        refine comap_eq_of_comp_eq 𝒰 J hJ _ _ ?_
        rw [Category.assoc, localLift_fac, he, Category.id_comp]
    _ = J j := Scheme.IdealSheafData.comap_id _

end HodgeLean.Foundations.Library.IdealSheaf
