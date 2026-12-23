module

public import HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoffDefs
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftLineObstruction
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Descent.GlueOfCocycleFrameIso
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.InvertibleExactness
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_tensor
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_dual
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_isPullback_pullbackMap_fst_comp_of_isPullback_of_isPullback
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! Proof of the S7 input to the Unit 10 matching retwist: the Mumford Čech data.

The body uses three private steps: ideal-cochain pullbacks along a map compatible with the
two reductions and a chart assignment (S7a), finite affine refinements with affine pairwise
intersections inside a downward-closed local condition (S7b), and local frames of an
invertible module on preimages of opens under a closed immersion. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian NeronModelInfra
open Opposite TopologicalSpace

namespace HodgeLean.Foundations.Library.Families.AbelianDeformRetwistInputs

open AbelianDeformGluing (LiftAtlas MarkedSmoothLift)
open AbelianDeformLineTwist (LiftCover)
open AbelianDeformTwistHandoff (markedTwistMumfordThickening)
open AbelianDeformLine (IdealCechPullback idealPresheaf)
open AbelianDeformRosati (MumfordCechData MumfordThickening ReducingEndomorphism onLeftFactor
  onRightFactor)

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)

open Stacks.CategoryTheory.CechComplex (inter inter_eq_iInf interMap) in
/-- S7a. Ideal cochains pull back along a map that is compatible with the two reductions,
once each chart of the target cover is assigned a chart of the source cover. -/
private theorem s7_idealCechPullback {X Y X' Y' : Scheme.{0}} (i : X ⟶ Y) (i' : X' ⟶ Y')
    (φ : Y' ⟶ Y) (ψ : X' ⟶ X) (hsq : i' ≫ φ = ψ ≫ i)
    (K : Y.OrderedAffineCover) (K' : Y'.OrderedAffineCover)
    (c : K'.ι → K.ι) (hc : ∀ a, K'.U a ≤ φ ⁻¹ᵁ K.U (c a)) :
    Nonempty (IdealCechPullback i i' φ K K') := by
  have hT : ∀ {m : ℕ} (s : Fin m → K'.ι), inter K'.U s ≤ φ ⁻¹ᵁ inter K.U (c ∘ s) := by
    intro m s x hx
    have hx' : x ∈ ((⨅ a, K'.U (s a) : Y'.Opens) : Set Y') := by
      rw [← inter_eq_iInf]; exact hx
    rw [Opens.coe_iInf, Set.mem_iInter] at hx'
    show φ x ∈ ((inter K.U (c ∘ s) : Y.Opens) : Set Y)
    rw [inter_eq_iInf, Opens.coe_iInf, Set.mem_iInter]
    exact fun a => hc (s a) (hx' a)
  have hker : ∀ (U : Y.Opens) (V : Y'.Opens) (e : V ≤ φ ⁻¹ᵁ U) (z : Γ(Y, U)),
      (i.app U).hom z = 0 → (i'.app V).hom ((φ.appLE U V e).hom z) = 0 := by
    intro U V e z hz
    have key : ∀ (g : X' ⟶ Y) (_ : g = ψ ≫ i) (e' : i' ⁻¹ᵁ V ≤ g ⁻¹ᵁ U),
        (g.appLE U (i' ⁻¹ᵁ V) e').hom z = 0 := by
      rintro g rfl e'
      rw [Scheme.Hom.comp_appLE, CommRingCat.hom_comp, RingHom.comp_apply, hz, map_zero]
    show (φ.appLE U V e ≫ i'.app V).hom z = 0
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    exact key _ hsq _
  let comp : ∀ (U : Y.Opens) (V : Y'.Opens), V ≤ φ ⁻¹ᵁ U →
      ((idealPresheaf i).obj (op U) ⟶ (idealPresheaf i').obj (op V)) := fun U V e =>
    ModuleCat.ofHom (AddMonoidHom.toIntLinearMap
      { toFun := fun z => ⟨(φ.appLE U V e).hom z.val, hker U V e z.val z.property⟩
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun a b => Subtype.ext (map_add _ a.val b.val) })
  have nat : ∀ (U U₂ : Y.Opens) (V V₂ : Y'.Opens) (e : V ≤ φ ⁻¹ᵁ U) (e₂ : V₂ ≤ φ ⁻¹ᵁ U₂)
      (r : op U ⟶ op U₂) (r' : op V ⟶ op V₂),
      comp U V e ≫ (idealPresheaf i').map r' = (idealPresheaf i).map r ≫ comp U₂ V₂ e₂ := by
    intro U U₂ V V₂ e e₂ r r'
    ext z
    apply Subtype.ext
    change (φ.appLE U V e ≫ Y'.presheaf.map r').hom z.val =
      (Y.presheaf.map r ≫ φ.appLE U₂ V₂ e₂).hom z.val
    rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  let F : ∀ n : ℕ, (AbelianDeformLine.idealCech i K).X n ⟶
      (AbelianDeformLine.idealCech i' K').X n := fun n =>
    Stacks.CategoryTheory.CechComplex.lift K'.U (idealPresheaf i') fun s =>
      Stacks.CategoryTheory.CechComplex.π K.U (idealPresheaf i) n (c ∘ s) ≫ comp _ _ (hT s)
  have hF : ∀ (n : ℕ) (s : Fin (n + 1) → K'.ι),
      F n ≫ Stacks.CategoryTheory.CechComplex.π K'.U (idealPresheaf i') n s =
        Stacks.CategoryTheory.CechComplex.π K.U (idealPresheaf i) n (c ∘ s) ≫
          comp _ _ (hT s) := fun n s =>
    Stacks.CategoryTheory.CechComplex.lift_comp_π _ _ _ _
  refine ⟨{
    chart := c
    mapsTo := hc
    tupleMapsTo := fun n s => hT s
    cochain := { f := F, comm' := ?_ }
    component_apply := ?_ }⟩
  · rintro n _ rfl
    refine Stacks.CategoryTheory.CechComplex.hom_ext K'.U (idealPresheaf i') fun y => ?_
    rw [Category.assoc, Stacks.CategoryTheory.CechComplex.d_comp_π, Category.assoc, hF,
      ← Category.assoc, Stacks.CategoryTheory.CechComplex.d_comp_π, Preadditive.comp_sum,
      Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp]
    congr 1
    rw [← Category.assoc, hF, Category.assoc,
      nat _ _ _ _ _ (hT y) (interMap K.U (c ∘ y) k.succAbove).op, Category.assoc]
    rfl
  · intro n s z
    change ((F n ≫ Stacks.CategoryTheory.CechComplex.π K'.U (idealPresheaf i') n s).hom z).val = _
    rw [hF]
    rfl

/-- S7b. On a quasi-compact scheme separated over an affine base, a downward-closed condition
on opens that holds near every point holds on the members of a finite affine cover with affine
pairwise intersections. -/
private theorem s7_exists_affineRefinement {R : Type} [CommRing R] {Z : Scheme.{0}}
    (h : Z ⟶ Spec (CommRingCat.of R)) [IsSeparated h] [QuasiCompact h]
    (P : Z.Opens → Prop) (hP : ∀ ⦃V W : Z.Opens⦄, V ≤ W → P W → P V)
    (hloc : ∀ z : Z, ∃ V : Z.Opens, z ∈ V ∧ P V) :
    ∃ K : Z.OrderedAffineCover, (∀ a, P (K.U a)) ∧ ∀ a b, IsAffineOpen (K.U a ⊓ K.U b) := by
  have hW : ∀ z : Z, ∃ W : Z.Opens, IsAffineOpen W ∧ z ∈ W ∧ P W := by
    intro z
    obtain ⟨V, hzV, hV⟩ := hloc z
    obtain ⟨W, hW, hzW, hWV⟩ := exists_isAffineOpen_mem_and_subset hzV
    exact ⟨W, hW, hzW, hP hWV hV⟩
  choose W hWaff hzW hWP using hW
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun z => (W z : Set Z))
    (fun z => (W z).isOpen) (fun z _ => Set.mem_iUnion.2 ⟨z, hzW z⟩)
  let e := t.equivFin
  refine ⟨{
    ι := Fin t.card
    U := fun a => W (e.symm a)
    isAffineOpen := fun a => hWaff _
    iSup_eq_top := ?_ }, fun a => hWP _, fun a b => ?_⟩
  · refine top_unique fun z _ => ?_
    obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ z))
    exact Opens.mem_iSup.2 ⟨e ⟨y, hy⟩, by simpa using hzy⟩
  · have hdiag : IsAffineHom (pullback.diagonal h) := inferInstance
    exact isAffineHom_diagonal_iff.1 hdiag ⊤ (isAffineOpen_top _) _ le_top _ le_top
      (hWaff _) (hWaff _)

/-- An invertible module on the source of a closed immersion has a frame on the preimage of
some open neighbourhood of every point of the target. -/
private theorem s7_exists_frame_nbhd {T Z : Scheme.{0}} (p : T ⟶ Z) [IsClosedImmersion p]
    {M : T.Modules} (hM : Scheme.Modules.IsInvertible M) (z : Z) :
    ∃ V : Z.Opens, z ∈ V ∧ ∃ s : Γ(M, p ⁻¹ᵁ V), Scheme.Modules.IsFrameOn s (p ⁻¹ᵁ V) := by
  obtain ⟨U, s, hs, hU⟩ := hM.exists_frame_cover
  by_cases hz : z ∈ Set.range p
  · obtain ⟨q, rfl⟩ := hz
    obtain ⟨x, hx⟩ := Opens.mem_iSup.1 (show q ∈ ⨆ x, U x by rw [hU]; trivial)
    obtain ⟨t, ht, hpt⟩ := p.isClosedEmbedding.isInducing.isOpen_iff.1 (U x).isOpen
    have hV : p ⁻¹ᵁ (⟨t, ht⟩ : Z.Opens) = U x := Opens.ext hpt
    refine ⟨⟨t, ht⟩, ?_, M.presheaf.map (homOfLE hV.le).op (s x), ((hs x).map _).mono hV.le⟩
    show p q ∈ t
    rw [← Set.mem_preimage, hpt]
    exact hx
  · let V : Z.Opens := ⟨(Set.range p)ᶜ, p.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    have hV : p ⁻¹ᵁ V = ⊥ := by
      ext w
      simp [V]
    refine ⟨V, hz, 0, ?_⟩
    intro W hWU hWV
    have hW : W = ⊥ := le_bot_iff.1 (hWV.trans hV.le)
    have : Subsingleton Γ(T, W) :=
      CommRingCat.subsingleton_of_isTerminal (T.sheaf.isTerminalOfEqEmpty hW)
    have : Subsingleton Γ(M, W) := Module.subsingleton Γ(T, W) _
    exact ⟨fun a b _ => Subsingleton.elim a b, fun y => ⟨0, Subsingleton.elim _ _⟩⟩

theorem exists_mumfordCechData_aux
    {R' R : Type} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of R)} {K : X.OrderedAffineCover}
    {A : LiftAtlas π f K}
    (G : RelativeGroupLaw R f) (L₁ : MarkedSmoothLift f π) (hp₁ : IsProper L₁.g)
    (G' : RelativeGroupLaw R' L₁.g)
    (hadd : pullback.map f f L₁.g L₁.g L₁.reduction L₁.reduction
        σ[π] L₁.pullback.w.symm L₁.pullback.w.symm ≫
        Polarisation.addMor L₁.g G' = Polarisation.addMor f G ≫ L₁.reduction)
    (B : LiftCover A L₁)
    (jLift jConj : ReducingEndomorphism (markedTwistMumfordThickening L₁ G G' hadd))
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L) :
    let S := markedTwistMumfordThickening L₁ G G' hadd
    ∃ (Kprod Kref : (pullback L₁.g L₁.g).OrderedAffineCover)
      (_ : MumfordCechData S B.cover Kprod)
      (_ : IdealCechPullback S.productReduction S.productReduction
        (onRightFactor L₁.g jLift.lifted jLift.lifted_over) Kprod Kref)
      (_ : IdealCechPullback S.productReduction S.productReduction
        (onLeftFactor L₁.g jConj.lifted jConj.lifted_over) Kprod Kref)
      (gM : Scheme.Modules.UnitCocycle (fun a => S.productReduction ⁻¹ᵁ Kprod.U a)),
      (∀ a b, IsAffineOpen (Kref.U a ⊓ Kref.U b)) ∧
        Nonempty (Scheme.Modules.glueOfCocycle gM ≅ Polarisation.mumfordBundle f G L) := by
  intro S
  have : IsProper L₁.g := hp₁
  -- The chart data make the reduction a closed immersion, chart by chart.
  have hred : IsClosedImmersion L₁.reduction := by
    refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsClosedImmersion) B.U B.covers
      fun a => ?_
    let := B.openChart a
    have : IsAffine (A.chart a).lift.Y := (A.chart a).affine
    have : IsAffine (K.U a) := K.isAffineOpen a
    have hlift : IsClosedImmersion (A.chart a).lift.reduction := by
      refine IsClosedImmersion.of_surjective_of_isAffine _ ?_
      have hs := (A.idealSections a (K.U a) le_rfl (K.isAffineOpen a)).surj
      have hcomp : ∀ {P Q T : CommRingCat.{0}} (u : P ⟶ Q) (w : Q ≅ T),
          Function.Surjective (u ≫ w.hom).hom → Function.Surjective u.hom := by
        intro P Q T u w h y
        obtain ⟨x, hx⟩ := h (w.hom.hom y)
        exact ⟨x, w.commRingCatIsoToRingEquiv.injective (a₁ := u.hom x) (a₂ := y) hx⟩
      have hs' := hcomp _ (X.restrictFunctorΓ.app (op (K.U a))) hs
      have key : ∀ (g : (K.U a).toScheme ⟶ (A.chart a).lift.Y)
          (_ : g = (A.chart a).lift.reduction) (V : (A.chart a).lift.Y.Opens) (_ : V = ⊤)
          (e : ⊤ ≤ g ⁻¹ᵁ V), Function.Surjective (g.appLE V ⊤ e).hom →
            Function.Surjective (A.chart a).lift.reduction.appTop := by
        rintro g rfl V rfl e h
        change Function.Surjective ((A.chart a).lift.reduction.appLE ⊤
            ((A.chart a).lift.reduction ⁻¹ᵁ ⊤) le_rfl).hom at h
        rw [Scheme.Hom.appLE_eq_app] at h
        exact h
      exact key _ (by rw [Scheme.homOfLE_rfl, Category.id_comp]) _
        (A.chart a).liftOpen_top _ hs'
    have hpb : IsPullback (A.chart a).lift.reduction (K.U a).ι (B.chart a) L₁.reduction :=
      IsOpenImmersion.isPullback _ _ _ _ (B.reduce a).symm
        (by rw [B.range_eq a, B.preimage a, Scheme.Opens.opensRange_ι])
    rw [← B.range_eq a]
    refine (MorphismProperty.arrow_mk_iso_iff @IsClosedImmersion
      (morphismRestrictOpensRange L₁.reduction (B.chart a))).2 ?_
    rw [← hpb.flip.isoPullback_inv_snd]
    infer_instance
  -- The product reduction is the base change of the reduction along the first projection.
  have hpr : IsClosedImmersion S.productReduction := by
    have hP1 := isPullback_pullbackMap_fst_comp_of_isPullback_of_isPullback L₁.g L₁.g σ[π] f f
      L₁.reduction L₁.reduction L₁.pullback L₁.pullback
    have hsq : IsPullback S.productReduction (pullback.fst f f) (pullback.fst L₁.g L₁.g)
        L₁.reduction :=
      IsPullback.of_bot hP1 (pullback.lift_fst _ _ _) L₁.pullback
    exact MorphismProperty.of_isPullback hsq.flip hred
  have hM : Scheme.Modules.IsInvertible (Polarisation.mumfordBundle f G L) :=
    (hL.pullback _).tensor (((hL.dual).1.pullback _).tensor ((hL.dual).1.pullback _))
  have hframe : ∀ ⦃V W : (pullback L₁.g L₁.g).Opens⦄, V ≤ W →
      (∃ s : Γ(Polarisation.mumfordBundle f G L, S.productReduction ⁻¹ᵁ W),
        Scheme.Modules.IsFrameOn s (S.productReduction ⁻¹ᵁ W)) →
      ∃ s : Γ(Polarisation.mumfordBundle f G L, S.productReduction ⁻¹ᵁ V),
        Scheme.Modules.IsFrameOn s (S.productReduction ⁻¹ᵁ V) := by
    rintro V W hVW ⟨s, hs⟩
    have hle : S.productReduction ⁻¹ᵁ V ≤ S.productReduction ⁻¹ᵁ W := fun x hx => hVW hx
    exact ⟨_, (hs.map (homOfLE hle)).mono hle⟩
  have hcovB : ∀ y : L₁.Y, ∃ a, y ∈ B.U a := fun y =>
    Opens.mem_iSup.1 (by rw [B.covers]; trivial)
  -- The cover of the lifted square: charts for the three Mumford maps and a frame.
  let addY := Polarisation.addMor L₁.g G'
  let P₁ : (pullback L₁.g L₁.g).Opens → Prop := fun V =>
    ((∃ a, V ≤ addY ⁻¹ᵁ B.U a) ∧ (∃ a, V ≤ pullback.fst L₁.g L₁.g ⁻¹ᵁ B.U a) ∧
      (∃ a, V ≤ pullback.snd L₁.g L₁.g ⁻¹ᵁ B.U a)) ∧
      ∃ s : Γ(Polarisation.mumfordBundle f G L, S.productReduction ⁻¹ᵁ V),
        Scheme.Modules.IsFrameOn s (S.productReduction ⁻¹ᵁ V)
  have hP₁ : ∀ ⦃V W⦄, V ≤ W → P₁ W → P₁ V := by
    rintro V W hVW ⟨⟨⟨a₀, h₀⟩, ⟨a₁, h₁⟩, ⟨a₂, h₂⟩⟩, hs⟩
    exact ⟨⟨⟨a₀, hVW.trans h₀⟩, ⟨a₁, hVW.trans h₁⟩, ⟨a₂, hVW.trans h₂⟩⟩, hframe hVW hs⟩
  have hloc₁ : ∀ z, ∃ V, z ∈ V ∧ P₁ V := by
    intro z
    obtain ⟨a₀, h₀⟩ := hcovB (addY z)
    obtain ⟨a₁, h₁⟩ := hcovB (pullback.fst L₁.g L₁.g z)
    obtain ⟨a₂, h₂⟩ := hcovB (pullback.snd L₁.g L₁.g z)
    obtain ⟨V₃, h₃, hs₃⟩ := s7_exists_frame_nbhd S.productReduction hM z
    refine ⟨addY ⁻¹ᵁ B.U a₀ ⊓ pullback.fst L₁.g L₁.g ⁻¹ᵁ B.U a₁ ⊓
      pullback.snd L₁.g L₁.g ⁻¹ᵁ B.U a₂ ⊓ V₃, ⟨⟨⟨h₀, h₁⟩, h₂⟩, h₃⟩,
      ⟨⟨a₀, inf_le_left.trans (inf_le_left.trans inf_le_left)⟩,
        ⟨a₁, inf_le_left.trans (inf_le_left.trans inf_le_right)⟩,
        ⟨a₂, inf_le_left.trans inf_le_right⟩⟩, hframe inf_le_right hs₃⟩
  obtain ⟨Kprod, hKP, hKaff⟩ :=
    s7_exists_affineRefinement (pullback.fst L₁.g L₁.g ≫ L₁.g) P₁ hP₁ hloc₁
  choose c₀ hc₀ using fun a => (hKP a).1.1
  choose c₁ hc₁ using fun a => (hKP a).1.2.1
  choose c₂ hc₂ using fun a => (hKP a).1.2.2
  choose s hs using fun a => (hKP a).2
  obtain ⟨Padd⟩ := s7_idealCechPullback L₁.reduction S.productReduction addY
    (Polarisation.addMor f G) hadd B.cover Kprod c₀ hc₀
  obtain ⟨Pfst⟩ := s7_idealCechPullback L₁.reduction S.productReduction
    (pullback.fst L₁.g L₁.g) (pullback.fst f f) (pullback.lift_fst _ _ _) B.cover Kprod c₁ hc₁
  obtain ⟨Psnd⟩ := s7_idealCechPullback L₁.reduction S.productReduction
    (pullback.snd L₁.g L₁.g) (pullback.snd f f) (pullback.lift_snd _ _ _) B.cover Kprod c₂ hc₂
  -- The refinement carrying the pullbacks along the generator and its conjugate.
  let onR := onRightFactor L₁.g jLift.lifted jLift.lifted_over
  let onL := onLeftFactor L₁.g jConj.lifted jConj.lifted_over
  have hjL : L₁.reduction ≫ jLift.lifted = jLift.original ≫ L₁.reduction := jLift.reduces
  have hjC : L₁.reduction ≫ jConj.lifted = jConj.original ≫ L₁.reduction := jConj.reduces
  have hprfst : S.productReduction ≫ pullback.fst L₁.g L₁.g = pullback.fst f f ≫ L₁.reduction :=
    pullback.lift_fst _ _ _
  have hprsnd : S.productReduction ≫ pullback.snd L₁.g L₁.g = pullback.snd f f ≫ L₁.reduction :=
    pullback.lift_snd _ _ _
  have hRf : onR ≫ pullback.fst L₁.g L₁.g = pullback.fst L₁.g L₁.g := pullback.lift_fst _ _ _
  have hRs : onR ≫ pullback.snd L₁.g L₁.g = pullback.snd L₁.g L₁.g ≫ jLift.lifted :=
    pullback.lift_snd _ _ _
  have hRXf : onRightFactor f jLift.original jLift.original_over ≫ pullback.fst f f =
      pullback.fst f f := pullback.lift_fst _ _ _
  have hRXs : onRightFactor f jLift.original jLift.original_over ≫ pullback.snd f f =
      pullback.snd f f ≫ jLift.original := pullback.lift_snd _ _ _
  have hLf : onL ≫ pullback.fst L₁.g L₁.g = pullback.fst L₁.g L₁.g ≫ jConj.lifted :=
    pullback.lift_fst _ _ _
  have hLs : onL ≫ pullback.snd L₁.g L₁.g = pullback.snd L₁.g L₁.g := pullback.lift_snd _ _ _
  have hLXf : onLeftFactor f jConj.original jConj.original_over ≫ pullback.fst f f =
      pullback.fst f f ≫ jConj.original := pullback.lift_fst _ _ _
  have hLXs : onLeftFactor f jConj.original jConj.original_over ≫ pullback.snd f f =
      pullback.snd f f := pullback.lift_snd _ _ _
  have sqR : S.productReduction ≫ onR =
      onRightFactor f jLift.original jLift.original_over ≫ S.productReduction := by
    apply pullback.hom_ext
    · simp only [Category.assoc, hRf, hprfst, reassoc_of% hRXf]
    · simp only [Category.assoc, hRs, reassoc_of% hprsnd, hprsnd, hjL, reassoc_of% hRXs]
  have sqL : S.productReduction ≫ onL =
      onLeftFactor f jConj.original jConj.original_over ≫ S.productReduction := by
    apply pullback.hom_ext
    · simp only [Category.assoc, hLf, reassoc_of% hprfst, hprfst, hjC, reassoc_of% hLXf]
    · simp only [Category.assoc, hLs, hprsnd, reassoc_of% hLXs]
  have hcovK : ∀ y : ↥(pullback L₁.g L₁.g), ∃ a, y ∈ Kprod.U a := fun y =>
    Opens.mem_iSup.1 (by rw [Kprod.iSup_eq_top]; trivial)
  let P₂ : (pullback L₁.g L₁.g).Opens → Prop := fun V =>
    (∃ a, V ≤ onR ⁻¹ᵁ Kprod.U a) ∧ ∃ a, V ≤ onL ⁻¹ᵁ Kprod.U a
  have hP₂ : ∀ ⦃V W⦄, V ≤ W → P₂ W → P₂ V := by
    rintro V W hVW ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨⟨a, hVW.trans ha⟩, ⟨b, hVW.trans hb⟩⟩
  have hloc₂ : ∀ z, ∃ V, z ∈ V ∧ P₂ V := by
    intro z
    obtain ⟨a, ha⟩ := hcovK (onR z)
    obtain ⟨b, hb⟩ := hcovK (onL z)
    exact ⟨onR ⁻¹ᵁ Kprod.U a ⊓ onL ⁻¹ᵁ Kprod.U b, ⟨ha, hb⟩, ⟨a, inf_le_left⟩, ⟨b, inf_le_right⟩⟩
  obtain ⟨Kref, hKR, hKRaff⟩ :=
    s7_exists_affineRefinement (pullback.fst L₁.g L₁.g ≫ L₁.g) P₂ hP₂ hloc₂
  choose d₁ hd₁ using fun a => (hKR a).1
  choose d₂ hd₂ using fun a => (hKR a).2
  obtain ⟨Pj⟩ := s7_idealCechPullback S.productReduction S.productReduction onR
    (onRightFactor f jLift.original jLift.original_over) sqR Kprod Kref d₁ hd₁
  obtain ⟨Pconj⟩ := s7_idealCechPullback S.productReduction S.productReduction onL
    (onLeftFactor f jConj.original jConj.original_over) sqL Kprod Kref d₂ hd₂
  -- The frames give a unit cocycle presenting the Mumford bundle.
  obtain ⟨gM, htrans⟩ := WeilModuliSmallLiftLineObstruction.exists_frameUnitCocycle s hs
  have hU : ⨆ a, S.productReduction ⁻¹ᵁ Kprod.U a = ⊤ :=
    Scheme.Hom.iSup_preimage_eq_top _ Kprod.iSup_eq_top
  obtain ⟨e, -⟩ := Scheme.Modules.exists_iso_glueOfCocycle_app_eq_glueFrame hU gM s hs htrans
  exact ⟨Kprod, Kref, ⟨hKaff, Padd, Pfst, Psnd⟩, Pj, Pconj, gM, hKRaff, ⟨e.symm⟩⟩

#print axioms exists_mumfordCechData_aux

end HodgeLean.Foundations.Library.Families.AbelianDeformRetwistInputs
