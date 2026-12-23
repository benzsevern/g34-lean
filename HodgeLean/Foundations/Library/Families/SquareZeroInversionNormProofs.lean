module

public import HodgeLean.Foundations.Library.Families.StructureCechProductDefs
public import HodgeLean.Foundations.Program.RelativeAbelianSchemeAPIDefs
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Invertible.Invertible
import HodgeLean.Foundations.Library.Families.StructureCechProduct
import all HodgeLean.Foundations.Library.Families.StructureCechProductStepsProofs
import all HodgeLean.Foundations.Library.Families.StructureH1Kunneth
import HodgeLean.Foundations.Library.Families.StructureH1Inversion
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftAxisH1
import HodgeLean.Foundations.Library.Families.SquareZeroOrderedMatchingFrames
import all HodgeLean.Foundations.Library.Families.RelativeAbelianStabilizerSquareZeroProofs
import all HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftLineObstruction
import HodgeLean.Foundations.Program.RelativeAbelianSchemeAPI
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_GeometricallyIrreducible_geometricallyConnected
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_bijective_app_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorSectionNaturality
import Mathlib.Order.Prod.Lex.Basic

/-! # Proof targets for the inversion norm on a square-zero thickening -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped CategoryTheory.MonObj MonoidalCategory
open HodgeLean.Foundations.Program (RelativeAbelianScheme b1_baseChange b1_baseChange_inv_fst)

universe u

namespace HodgeLean.Foundations.Library.Families.SquareZeroInversionNorm

open StructureCechProduct (refinedPullbackOneCochain)
open WeilModuliSmallLiftAxisH1 (structureCechCocycles structureH1Pullback)
open WeilModuliSmallLiftRosatiRigid (IsIdealCoboundary IsIdealCocycle OneCochain)
open WeilModuliSmallLiftLineObstruction
open Scheme.Modules
open WeilModuliSmallLiftRosatiRigid (restrictSection)

private theorem appLE_preserves_reduction_zero {X X₀ : Scheme.{u}} (r : X₀ ⟶ X)
    {g : X ⟶ X} {g₀ : X₀ ⟶ X₀} (commutes : r ≫ g = g₀ ≫ r)
    {U V : X.Opens} (inc : V ≤ g ⁻¹ᵁ U) (z : Γ(X, U))
    (hz : (r.app U).hom z = 0) : (r.app V).hom ((g.appLE U V inc).hom z) = 0 := by
  have inc₀ : r ⁻¹ᵁ V ≤ g₀ ⁻¹ᵁ (r ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, ← commutes, Scheme.Hom.comp_preimage]
    exact r.preimage_mono inc
  have congrApp {f f' : X₀ ⟶ X} (he : f = f')
      (a : r ⁻¹ᵁ V ≤ f ⁻¹ᵁ U) (b : r ⁻¹ᵁ V ≤ f' ⁻¹ᵁ U) :
      f.appLE U (r ⁻¹ᵁ V) a = f'.appLE U (r ⁻¹ᵁ V) b := by
    subst f'
    rfl
  have eq : g.appLE U V inc ≫ r.app V = r.app U ≫ g₀.appLE _ _ inc₀ := by
    calc
      _ = g.appLE U V inc ≫ r.appLE V (r ⁻¹ᵁ V) le_rfl :=
        congrArg (g.appLE U V inc ≫ ·) (r.app_eq_appLE (U := V))
      _ = _ := (Scheme.Hom.appLE_comp_appLE r g U V (r ⁻¹ᵁ V) inc le_rfl).trans
        ((congrApp commutes _ _).trans (Scheme.Hom.comp_appLE g₀ r U (r ⁻¹ᵁ V) inc₀))
  exact (ConcreteCategory.congr_hom eq z).trans
    ((congrArg (g₀.appLE _ _ inc₀).hom hz).trans (map_zero _))

private theorem exists_inversion_over_reduction
    {S S₀ X₀ : Scheme.{u}} (A : RelativeAbelianScheme S)
    {σ : S₀ ⟶ S} [IsClosedImmersion σ] {r : X₀ ⟶ A.total.left} {p₀ : X₀ ⟶ S₀}
    (h : IsPullback r p₀ A.total.hom σ) :
    ∃ inv₀ : X₀ ⟶ X₀, r ≫ ι[A.total].left = inv₀ ≫ r := by
  let X := A.total.left
  let inv := ι[A.total].left
  let Y := pullback A.total.hom σ
  let iso : X₀ ≅ Y := h.isoPullback
  let f : Y ⟶ X := pullback.fst A.total.hom σ
  let j : Y ⟶ Y := ι[(b1_baseChange A σ).total].left
  let inv₀ : X₀ ⟶ X₀ := iso.hom ≫ j ≫ iso.inv
  have hinv : inv₀ ≫ r = r ≫ inv := by
    have hf : iso.hom ≫ f = r := h.isoPullback_hom_fst
    have hi : iso.inv ≫ r = f := (congrArg (iso.inv ≫ ·) hf).symm.trans (Iso.inv_hom_id_assoc iso f)
    have hj : j ≫ f = f ≫ inv := b1_baseChange_inv_fst A σ
    change (iso.hom ≫ j ≫ iso.inv) ≫ r = r ≫ inv
    calc
      _ = iso.hom ≫ j ≫ f := by simp only [Category.assoc, hi]
      _ = (iso.hom ≫ f) ≫ inv := by rw [hj, Category.assoc]
      _ = _ := congrArg (· ≫ inv) hf
  exact ⟨inv₀, hinv.symm⟩

public theorem norm_transition_isIdealCoboundary_aux
    {S S₀ X₀ : Scheme.{u}} [IsAffine S] (A : RelativeAbelianScheme S)
    {σ : S₀ ⟶ S} [IsClosedImmersion σ] {r : X₀ ⟶ A.total.left} {p₀ : X₀ ⟶ S₀}
    (h : IsPullback r p₀ A.total.hom σ) (K L : A.total.left.OrderedAffineCover)
    (original inverted : L.ι → K.ι)
    (horiginal : ∀ a, L.U a ≤ (𝟙 A.total.left) ⁻¹ᵁ K.U (original a))
    (hinverted : ∀ a, L.U a ≤ ι[A.total].left ⁻¹ᵁ K.U (inverted a))
    (z : OneCochain K.U) (hz : IsIdealCocycle r K.U z) :
    IsIdealCoboundary r L.U
      (refinedPullbackOneCochain (𝟙 A.total.left) K L original horiginal z +
        refinedPullbackOneCochain ι[A.total].left K L inverted hinverted z) := by
  let X := A.total.left
  let inv := ι[A.total].left
  obtain ⟨inv₀, hinv⟩ := exists_inversion_over_reduction A h
  haveI : Smooth p₀ := MorphismProperty.of_isPullback (P := @Smooth) h A.smooth
  haveI : IsProper p₀ := MorphismProperty.of_isPullback (P := @IsProper) h A.proper
  haveI : GeometricallyIntegral p₀ :=
    MorphismProperty.of_isPullback (P := @GeometricallyIntegral) h A.geometricallyIntegral
  haveI : GeometricallyConnected p₀ := GeometricallyIrreducible.geometricallyConnected p₀
  have surj : Function.Surjective r.appTop := by
    intro x
    obtain ⟨y, hy⟩ :=
      (bijective_app_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected p₀ ⊤).2 x
    obtain ⟨t, ht⟩ := σ.app_surjective ⊤ (isAffineOpen_top S) y
    have eq : A.total.hom.appTop ≫ r.appTop = σ.appTop ≫ p₀.appTop :=
      congrArg Scheme.Hom.appTop h.w
    refine ⟨A.total.hom.appTop t, (ConcreteCategory.congr_hom eq t).trans ?_⟩
    exact (congrArg p₀.appTop.hom ht).trans hy
  let x : structureCechCocycles K.U := ⟨z, hz.2⟩
  let x₁ : structureCechCocycles L.U :=
    ⟨_, StructureCechProduct.refinedPullback_cocycle (𝟙 X) K L original horiginal x⟩
  let x₂ : structureCechCocycles L.U :=
    ⟨_, StructureCechProduct.refinedPullback_cocycle inv K L inverted hinverted x⟩
  obtain ⟨compare, _, kernel, naturality⟩ := StructureCechProduct.structureCechH1_affineCover_surjective.{u}
  have hn₁ : compare X L x₁ = structureH1Pullback (𝟙 X) (compare X K x) :=
    naturality (𝟙 X) K L original horiginal x x₁.2
  have hn₂ : compare X L x₂ = structureH1Pullback inv (compare X K x) :=
    naturality inv K L inverted hinverted x x₂.2
  have hsign : structureH1Pullback inv (compare X K x) = -compare X K x :=
    StructureH1Kunneth.structureH1_pullback_inv_eq_neg A _
  have hcompare : compare X L (x₁ + x₂) = 0 := by
    rw [map_add, hn₁, hn₂, StructureH1Kunneth.pullback_id, hsign, add_neg_cancel]
  obtain ⟨s, hs⟩ := (kernel X L (x₁ + x₂)).mp hcompare
  refine WeilModuliSmallLiftAxisH1.isIdealCoboundary_of_section_differences
    r surj L.U L.iSup_eq_top _ (fun a b => ?_) s hs
  have h₁ := appLE_preserves_reduction_zero r (g := 𝟙 X) (g₀ := 𝟙 X₀)
    (by rw [Category.comp_id, Category.id_comp]) (inf_le_inf (horiginal a) (horiginal b))
    (z (original a) (original b)) (hz.1 _ _)
  have h₂ := appLE_preserves_reduction_zero r hinv (inf_le_inf (hinverted a) (hinverted b))
    (z (inverted a) (inverted b)) (hz.1 _ _)
  change (r.app (L.U a ⊓ L.U b)).hom (x₁.1 a b + x₂.1 a b) = 0
  rw [map_add]
  exact (congrArg₂ (· + ·) h₁ h₂).trans (zero_add _)

private theorem refinedFrameCoefficient {X : Scheme.{u}} {M : X.Modules} {I J : Type u}
    {U : I → X.Opens} {V : J → X.Opens} (index : J → I) (h : ∀ a, V a ≤ U (index a))
    {m : ∀ i, Γ(M, U i)} (hm : ∀ i, IsFrameOn (m i) (U i)) {c : UnitCocycle U}
    (ht : FrameTransitions m c) {d : UnitCocycle V}
    (hd : FrameTransitions (fun a => restrictModule (h a) (m (index a))) d) (a b : J) :
    d.u a b = restrictSection (inf_le_inf (h a) (h b)) (c.u (index a) (index b)) := by
  let ha : V a ⊓ V b ≤ U (index a) := inf_le_left.trans (h a)
  let hb : V a ⊓ V b ≤ U (index b) := inf_le_right.trans (h b)
  have eq : restrictModule inf_le_right (restrictModule (h b) (m (index b))) =
      d.u a b • restrictModule inf_le_left (restrictModule (h a) (m (index a))) := hd a b
  rw [restrictModule_comp, restrictModule_comp] at eq
  exact (hm (index a) ha ha).1 (eq.symm.trans (ht.restrict (index a) (index b) ha hb))

public theorem nonempty_tensor_inv_pullback_iso_unit_of_trivial_reduction_aux
    {S S₀ X₀ : Scheme.{u}} [IsAffine S] (A : RelativeAbelianScheme S)
    {σ : S₀ ⟶ S} [IsClosedImmersion σ] (hsq : σ.ker ^ 2 = ⊥)
    {r : X₀ ⟶ A.total.left} {p₀ : X₀ ⟶ S₀} (h : IsPullback r p₀ A.total.hom σ)
    (P : A.total.left.Modules) (hP : Scheme.Modules.IsInvertible P)
    (h₀ : Nonempty ((Scheme.Modules.pullback r).obj P ≅ 𝟙_ X₀.Modules)) :
    Nonempty (P ⊗ (Scheme.Modules.pullback ι[A.total].left).obj P ≅ 𝟙_ A.total.left.Modules) := by
  classical
  let X := A.total.left
  let inv := ι[A.total].left
  letI : IsClosedImmersion r := MorphismProperty.of_isPullback (P := @IsClosedImmersion) h.flip inferInstance
  letI : IsProper A.total.hom := A.proper
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace A.total.hom
  letI : IsIso inv := (inferInstance : IsIso ((Over.forget S).map ι[A.total]))
  have hr := RelativeAbelianStabilizerSquareZero.ker_sq_eq_bot_of_isPullback hsq h
  obtain ⟨redIso⟩ := h₀
  let e := redIso ≪≫ (pullbackUnitIso r).symm
  obtain ⟨U, m, _, hU, hAff, hm, _⟩ := exists_affineCover_frames P (𝟙_ X.Modules) hP (isInvertible_unit X)
  let n (x : X) := unitSection (U x)
  have lift (x : X) : ∃ v : Γ(X, U x)ˣ,
      e.hom.app (r ⁻¹ᵁ U x) (pullbackSection r ((v : Γ(X, U x)) • m x)) =
        pullbackSection r (n x) := by
    let target := e.inv.app (r ⁻¹ᵁ U x) (pullbackSection r (n x))
    have htarget : IsFrameOn target (r ⁻¹ᵁ U x) :=
      (isFrameOn_pullbackSection r (isFrameOn_unitSection (U x))).map_iso e.symm
    obtain ⟨v₀, hv₀⟩ := exists_unit_smul_eq (isFrameOn_pullbackSection r (hm x)) htarget
    obtain ⟨v, hv⟩ := affine_units_surjective r hr (U x) (hAff x) v₀
    have hv' : (r.app (U x)).hom (v : Γ(X, U x)) = ↑v₀ := congrArg Units.val hv
    have hsection : pullbackSection r ((v : Γ(X, U x)) • m x) = target := by
      rw [pullbackSection_smul, hv']
      exact hv₀
    refine ⟨v, (congrArg (e.hom.app (r ⁻¹ᵁ U x)) hsection).trans ?_⟩
    change e.hom.app (r ⁻¹ᵁ U x) (e.inv.app (r ⁻¹ᵁ U x) (pullbackSection r (n x))) = _
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, e.inv_hom_id,
      Scheme.Modules.Hom.id_app]
    rfl
  choose v hv using lift
  obtain ⟨K, chart, hchart, hmK, _, hmatch⟩ :=
    SquareZeroOrderedMatchingFrames.exists_orderedAffineCover_refining_matchingFrames r hU
      (fun x => isFrameOn_unit_smul (hm x) (v x)) (fun x => isFrameOn_unitSection (U x)) e hv
  let p (a : K.ι) := restrictModule (hchart a) ((v (chart a) : Γ(X, U (chart a))) • m (chart a))
  obtain ⟨c, hc⟩ := exists_frameUnitCocycle p hmK
  have ht : FrameTransitions p c := hc
  have hunit {I : Type u} (W : I → X.Opens) :
      FrameTransitions (fun a => unitSection (W a)) (UnitCocycle.trivial W) := by
    intro a b
    simp only [UnitCocycle.trivial, map_unitSection, one_smul]
  have hred : ∀ a b, (r.app (K.U a ⊓ K.U b)).hom (c.u a b) = 1 := by
    intro a b
    have hmatch' (j : K.ι) : e.hom.app (r ⁻¹ᵁ K.U j) (pullbackSection r (p j)) =
        pullbackSection r (unitSection (K.U j)) := by
      have hj := hmatch j
      change _ = pullbackSection r ((𝟙_ X.Modules).presheaf.map (homOfLE (hchart j)).op
        (unitSection (U (chart j)))) at hj
      rw [map_unitSection] at hj
      exact hj
    exact (app_eq_of_matchingFrames r (fun j => isFrameOn_unitSection (K.U j))
      ht (hunit K.U) e hmatch' a b).trans (map_one _)
  let z : OneCochain K.U := fun a b => c.u a b - 1
  have hz : IsIdealCocycle r K.U z := isIdealCocycle_sub_one r hr c hred
  let L : X.OrderedAffineCover :=
    { «ι» := K.ι ×ₗ K.ι
      U := fun a => K.U (ofLex a).1 ⊓ inv ⁻¹ᵁ K.U (ofLex a).2
      isAffineOpen := fun a => StructureCechProduct.isAffineOpen_relative_inf A.total.hom
        (K.isAffineOpen (ofLex a).1) ((K.isAffineOpen (ofLex a).2).preimage inv)
      iSup_eq_top := by
        apply top_unique
        intro x _
        have hcover (y : X) : y ∈ iSup K.U := K.iSup_eq_top.symm ▸ (show y ∈ (⊤ : X.Opens) from trivial)
        obtain ⟨a, ha⟩ := Opens.mem_iSup.mp (hcover x)
        obtain ⟨b, hb⟩ := Opens.mem_iSup.mp (hcover (inv.base x))
        exact Opens.mem_iSup.mpr ⟨toLex (a, b), ha, hb⟩ }
  let original (a : L.ι) := (ofLex a).1
  let inverted (a : L.ι) := (ofLex a).2
  let ho (a : L.ι) : L.U a ≤ K.U (original a) := inf_le_left
  let hi (a : L.ι) : L.U a ≤ inv ⁻¹ᵁ K.U (inverted a) := inf_le_right
  let p' (a : L.ι) := restrictModule (ho a) (p (original a))
  let q (a : K.ι) := pullbackSection inv (p a)
  let q' (a : L.ι) := restrictModule (hi a) (q (inverted a))
  have hp' (a : L.ι) : IsFrameOn (p' a) (L.U a) :=
    ((hmK (original a)).map (homOfLE (ho a))).mono (ho a)
  have hq (a : K.ι) : IsFrameOn (q a) (inv ⁻¹ᵁ K.U a) := isFrameOn_pullbackSection inv (hmK a)
  have hq' (a : L.ι) : IsFrameOn (q' a) (L.U a) :=
    ((hq (inverted a)).map (homOfLE (hi a))).mono (hi a)
  obtain ⟨c₁, hc₁⟩ := exists_frameUnitCocycle p' hp'
  obtain ⟨c₂, hc₂⟩ := exists_frameUnitCocycle q' hq'
  have ht₁ : FrameTransitions p' c₁ := hc₁
  have ht₂ : FrameTransitions q' c₂ := hc₂
  let z₁ := refinedPullbackOneCochain (𝟙 X) K L original ho z
  let z₂ := refinedPullbackOneCochain inv K L inverted hi z
  have eq₁ (a b : L.ι) : c₁.u a b - 1 = z₁ a b := by
    rw [refinedFrameCoefficient original ho hmK ht ht₁]
    change _ = restrictSection (inf_le_inf (ho a) (ho b)) (c.u (original a) (original b) - 1)
    rw [map_sub, map_one]
  have eq₂ (a b : L.ι) : c₂.u a b - 1 = z₂ a b := by
    rw [refinedFrameCoefficient inverted hi hq (pullback_frameTransitions inv ht) ht₂]
    dsimp only [z₂, z, refinedPullbackOneCochain]
    rw [map_sub, map_one]
    rfl
  have hδ := norm_transition_isIdealCoboundary_aux A h K L original inverted ho hi z hz
  obtain ⟨inv₀, hinv⟩ := exists_inversion_over_reduction A h
  let d := c₁.mul c₂
  have hzero₁ (a b : L.ι) : (r.app (L.U a ⊓ L.U b)).hom (c₁.u a b - 1) = 0 := by
    rw [eq₁]
    exact appLE_preserves_reduction_zero r (g := 𝟙 X) (g₀ := 𝟙 X₀)
      (by rw [Category.comp_id, Category.id_comp]) (inf_le_inf (ho a) (ho b)) _ (hz.1 _ _)
  have hzero₂ (a b : L.ι) : (r.app (L.U a ⊓ L.U b)).hom (c₂.u a b - 1) = 0 := by
    rw [eq₂]
    exact appLE_preserves_reduction_zero r hinv (inf_le_inf (hi a) (hi b)) _ (hz.1 _ _)
  have hd₁ (a b : L.ι) : d.u a b - 1 = z₁ a b + z₂ a b := by
    rw [← eq₁, ← eq₂]
    have hproduct := ker_app_mul_eq_zero r hr (L.U a ⊓ L.U b) (hzero₁ a b) (hzero₂ a b)
    change c₁.u a b * c₂.u a b - 1 = _
    linear_combination hproduct
  have hd₂ (a b : L.ι) : (r.app (L.U a ⊓ L.U b)).hom (d.u a b) = 1 := by
    have h₁ := hzero₁ a b
    have h₂ := hzero₂ a b
    rw [map_sub, map_one, sub_eq_zero] at h₁ h₂
    change (r.app (L.U a ⊓ L.U b)).hom (c₁.u a b * c₂.u a b) = 1
    rw [map_mul, h₁, h₂, mul_one]
  have hd : IsIdealCoboundary r L.U (fun a b => d.u a b - 1) := by
    rw [funext₂ hd₁]
    exact hδ
  obtain ⟨units, _, hunits⟩ := (isIdealCoboundary_sub_one_iff r hr d hd₂).mp hd
  have hnorm : FrameTransitions (fun a => tensorSections (p' a) (q' a)) d := by
    intro a b
    change _ = (c₁.u a b * c₂.u a b) • _
    simp only [map_homOfLE_tensorSections, ht₁ a b, ht₂ a b,
      tensorSections_smul_left, tensorSections_smul_right, ← mul_smul,
      mul_comm (c₂.u a b) (c₁.u a b)]
  obtain ⟨iso, _⟩ := exists_iso_of_frameUnits L.iSup_eq_top
    (fun a => (hp' a).tensorSections_monoidalV2 (hq' a)) (fun a => isFrameOn_unitSection (L.U a))
    hnorm (hunit L.U) (fun _ _ => mul_one _) units hunits
  exact ⟨iso⟩

#print axioms norm_transition_isIdealCoboundary_aux
#print axioms nonempty_tensor_inv_pullback_iso_unit_of_trivial_reduction_aux

end HodgeLean.Foundations.Library.Families.SquareZeroInversionNorm
