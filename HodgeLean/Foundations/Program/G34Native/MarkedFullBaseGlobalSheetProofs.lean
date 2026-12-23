module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheetDefs

import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheetDefs
import HodgeLean.Foundations.Library.Hurwitz.PathSubgroupCoverProofs
import HodgeLean.Foundations.Library.Hurwitz.CoveringLiftCriterion

public section

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheet

open MarkedFullBaseChart (position)
open MarkedFullBaseDescent (Configuration infinitySection)
open MarkedFullBaseCentredChart

namespace MarkedFullBaseGlobalSheetDefs

local notation "branches" c => (fun j : Fin 20 ↦ (position c j : OnePoint ℂ))
local notation "plumbingExponent" => markedRootPlumbingExponent
local notation "slitParameter(" c ", " hc ")" =>
  (Subtype.mk (fun j ↦ (markedRootPlumbingRadius : ℂ) * (Subtype.val (c : boundary_punctured 17)) j)
    (marked_root_plumbing_radius_mem plumbingExponent c hc) :
      marked_smoothing_domain (markedRootPlumbingChart plumbingExponent))

/-- The path transport used by the centre selector outside the positive locus.
Source: `transportCentrePresentation`. -/
def centrePathPresentation {c : boundary_punctured 17}
    (p : Path referenceParameter c) : OrderedBranchPresentation (branches c) :=
  transportCentrePresentation p

/-- On the positive locus, the centre uses the shared slit presentation.
Source: `centrePresentation` and `markedPlumbingBasePresentation`. -/
theorem centrePresentation_positive_aux
    (c : boundary_punctured 17) (hc : ∀ j, 0 < (c.val j).re) :
    centrePresentation c = markedPlumbingBasePresentation plumbingExponent (slitParameter(c, hc)) :=
  centrePresentation_eq_of_pos c hc

/-- Outside the positive locus, the centre uses the selected path transport.
Source: `centrePresentation` and `centrePresentationAwayFromReference`. -/
theorem centrePresentation_nonpositive_aux
    (c : boundary_punctured 17) (hc : ¬ ∀ j, 0 < (c.val j).re) :
    letI := boundary_punctured_pathConnectedSpace 17
    centrePresentation c =
      centrePathPresentation (PathConnectedSpace.somePath referenceParameter c) := by
  have hne : referenceParameter ≠ c := by
    intro h
    subst c
    exact hc marked_root_plumbing_reference_pos
  unfold centrePresentation
  rw [dite_eq_right hne]
  unfold centrePresentationAwayFromReference centrePathPresentation
  exact dite_eq_right hc

/-- Along a positive path, the retained basepoint follows the shared slit chart
rebased at the boundary reference.
Source: `markedPlumbingBasePresentation` and `OrderedBranchPresentation.move`. -/
theorem centrePresentation_y_along_positive_path_aux
    {c : boundary_punctured 17} (p : Path referenceParameter c)
    (hp : ∀ u j, 0 < ((p u).val j).re) (u : unitInterval) :
    let T := markedPlumbingBaseChart plumbingExponent
    let r := slitParameter(referenceParameter, marked_root_plumbing_reference_pos)
    let t := slitParameter(p u, hp u)
    (centrePresentation (p u)).y =
      T.move t ((T.move r).symm (centrePresentation referenceParameter).y) := by
  dsimp only
  rw [centrePresentation_positive_aux (p u) (hp u),
    centrePresentation_positive_aux referenceParameter marked_root_plumbing_reference_pos]
  change _ = (markedPlumbingBaseChart plumbingExponent).move _
    (((markedPlumbingBaseChart plumbingExponent).move _).symm
      ((markedPlumbingBaseChart plumbingExponent).move _ (markedPlumbingReferencePresentation plumbingExponent).y))
  rw [Homeomorph.symm_apply_apply]
  rfl

#print axioms centrePresentation_positive_aux
#print axioms centrePresentation_nonpositive_aux
#print axioms centrePresentation_y_along_positive_path_aux

end MarkedFullBaseGlobalSheetDefs

theorem powered_positions_separated_aux
    (c : boundary_punctured 17) :
    0 < radius c ∧ ∀ i j, i ≠ j → 3 * radius c ≤ dist (position c i) (position c j) := by
  have hpos (ij : Fin 20 × Fin 20) : 0 < pairDistance c ij := by
    by_cases h : ij.1 = ij.2
    · rw [pairDistance_eq_ite, if_pos h]
      exact zero_lt_one
    · rw [pairDistance_eq_ite, if_neg h]
      apply dist_pos.mpr
      intro heq
      exact h (position_injective c (congrArg (fun z : ℂ ↦ (z : OnePoint ℂ)) heq))
  have hmin : 0 < Finset.univ.inf' Finset.univ_nonempty (pairDistance c) :=
    (Finset.lt_inf'_iff _).2 (fun ij _ ↦ hpos ij)
  refine ⟨?_, ?_⟩
  · rw [radius_eq_inf_pairDistance]
    exact div_pos hmin (by norm_num)
  · intro i j hij
    have hle := Finset.inf'_le (pairDistance c) (Finset.mem_univ (i, j))
    rw [pairDistance_eq_ite, if_neg hij] at hle
    rw [radius_eq_inf_pairDistance]
    linarith only [hle]

open Set Path.Homotopic.Quotient

private theorem product_covering {A E X : Type*} [TopologicalSpace A] [TopologicalSpace E]
    [TopologicalSpace X] {f : E → X} (hf : IsCoveringMap f) :
    IsCoveringMap (Prod.map (id : A → A) f) := by
  intro x
  obtain ⟨hD, U, hx, hU, hpre, e, he⟩ := hf x.2
  let W : Set (A × X) := (univ : Set A) ×ˢ U
  have eq : (Prod.map (id : A → A) f) ⁻¹' W = (univ : Set A) ×ˢ (f ⁻¹' U) := rfl
  let d := (Homeomorph.setCongr eq).trans <|
    (Homeomorph.Set.prod (univ : Set A) (f ⁻¹' U)).trans <|
    ((Homeomorph.refl (univ : Set A)).prodCongr e).trans <|
    (Homeomorph.prodAssoc _ _ _).symm.trans <|
    (Homeomorph.Set.prod (univ : Set A) U).symm.prodCongr
      (Homeomorph.refl (f ⁻¹' {x.2}))
  exact (show IsEvenlyCovered (Prod.map (id : A → A) f) x (f ⁻¹' {x.2}) from
    ⟨hD, W, ⟨mem_univ _, hx⟩, isOpen_univ.prod hU, eq ▸ isOpen_univ.prod hpre,
      d, fun y ↦ Prod.ext rfl (he ⟨y.val.2, y.property.2⟩)⟩).to_isEvenlyCovered_preimage

private theorem component_covering
    (c : boundary_punctured 17) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j))
    (b : CentredParameters c R) : IsCoveringMap (componentChartProjection c hR hsep b) := by
  obtain ⟨e, he⟩ := isHomeomorph_iff_exists_homeomorph.mp (centredChart_isHomeomorph c hR hsep)
  let param (x : CentredConfiguration c R) : CentredParameters c R := ⟨x.val.val.1, x.property⟩
  have hparam (x : CentredParameters c R × CentreComplement c) : param (e x) = x.1 :=
    congrArg param (congrFun he x)
  let S : Set (CentredConfiguration c R) := {x | param x ∈ pathComponent b}
  let d : (pathComponent b ×ˢ (univ : Set (CentreComplement c))) ≃ₜ S :=
    e.subtype (fun x ↦ by
      change (x.1 ∈ pathComponent b ∧ True) ↔ param (e x) ∈ pathComponent b
      simp only [hparam, and_true])
  let unroll (x : S) : windowComponent c b := ⟨x.val.val, x.val.property, x.property⟩
  let roll (x : windowComponent c b) : CentredConfiguration c R := ⟨x.val, x.property.choose⟩
  have hval : Continuous (Subtype.val : windowComponent c b → Configuration) :=
    continuous_subtype_val
  have hroll : Continuous roll := hval.subtype_mk _
  let flatten : S ≃ₜ windowComponent c b :=
    { toFun := unroll
      invFun := fun x ↦ ⟨roll x, x.property.choose_spec⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      continuous_toFun := (continuous_subtype_val.comp
        (continuous_subtype_val : Continuous (Subtype.val : S → CentredConfiguration c R))).subtype_mk _
      continuous_invFun := hroll.subtype_mk _ }
  let e' : (pathComponent b × CentreComplement c) ≃ₜ windowComponent c b :=
    (Homeomorph.prodCongr (Homeomorph.refl (pathComponent b))
        (Homeomorph.Set.univ (CentreComplement c)).symm).trans <|
    (Homeomorph.Set.prod (pathComponent b) univ).symm.trans <| d.trans flatten
  let f : (centreCover c).puncturedBase ≃ₜ CentreComplement c :=
    Homeomorph.setCongr (by change (Set.range (centreCover c).branch)ᶜ = _
                            rw [centre_branch c] <;> rfl)
  let p := Prod.map (id : pathComponent b → pathComponent b) (centreCover c).puncturedMap
  have hp : IsCoveringMap p :=
    product_covering (centreCover c).puncturedMap_isQuotientCoveringMap.isCoveringMap
  let g := (Homeomorph.refl (pathComponent b)).prodCongr f
  have eq : e' ∘ g ∘ p = componentChartProjection c hR hsep b := by
    funext z
    apply Subtype.ext
    change (e (z.1.val, f ((centreCover c).puncturedMap z.2))).val =
      (chartProjection c hR hsep (z.1.val, z.2)).val
    rw [show e (z.1.val, f ((centreCover c).puncturedMap z.2)) =
      centredChart c hR hsep (z.1.val, f ((centreCover c).puncturedMap z.2)) from congrFun he _] <;> rfl
  rw [← eq]
  exact (hp.homeomorph_comp g).homeomorph_comp e'

private theorem range_restricted_iff {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {f : E → X} (hf : IsCoveringMap f) {U : Set X}
    (w : f ⁻¹' U) (l : FundamentalGroup U (U.restrictPreimage f w)) :
    l ∈ (FundamentalGroup.map
      (⟨U.restrictPreimage f, (hf.restrictPreimage U).continuous⟩ :
        C(f ⁻¹' U, U)) w).range ↔
      (hf.monodromy (l.toPath.map ⟨Subtype.val, continuous_subtype_val⟩) ⟨w.val, rfl⟩).val =
        w.val := by
  suffices ∀ γ : Path.Homotopic.Quotient (U.restrictPreimage f w) (U.restrictPreimage f w),
      FundamentalGroup.fromPath γ ∈ (FundamentalGroup.map
        (⟨U.restrictPreimage f, (hf.restrictPreimage U).continuous⟩ :
          C(f ⁻¹' U, U)) w).range ↔
        (hf.monodromy (γ.map ⟨Subtype.val, continuous_subtype_val⟩)
          ⟨w.val, rfl⟩).val = w.val from this l.toPath
  rintro ⟨γ⟩
  -- Expose the loop as a path to compare its lift with the lift in the ambient space.
  let q : C(f ⁻¹' U, U) := ⟨U.restrictPreimage f, (hf.restrictPreimage U).continuous⟩
  let i : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let j : C(f ⁻¹' U, E) := ⟨Subtype.val, continuous_subtype_val⟩
  change FundamentalGroup.fromPath (mk γ) ∈ (FundamentalGroup.map q w).range ↔
    (hf.monodromy (mk (γ.map i.continuous)) ⟨w.val, rfl⟩).val = w.val
  constructor
  · rintro ⟨k, hk⟩
    have he : k.toPath.map q = mk γ := congrArg FundamentalGroup.toPath hk
    have hmap (u : Path.Homotopic.Quotient w w) :
        (u.map j).map ⟨f, hf.continuous⟩ = (u.map q).map i := by
      obtain ⟨u⟩ := u
      change mk ((u.map j.continuous).map hf.continuous) =
        mk ((u.map q.continuous).map i.continuous)
      congr 1
    have hi : (k.toPath.map q).map i = (mk γ).map i :=
      congrArg (fun u : Path.Homotopic.Quotient (q w) (q w) ↦ u.map i) he
    have hm : (k.toPath.map j).map ⟨f, hf.continuous⟩ = mk (γ.map i.continuous) :=
      (hmap k.toPath).trans (hi.trans (mk_map γ i).symm)
    let v : f ⁻¹' {f w.val} := ⟨w.val, rfl⟩
    have hfix := hf.monodromy_eq_of_map_eq
      (γ := mk (γ.map i.continuous)) (ex := v) (ey := v) (k.toPath.map j)
      (hm.trans (cast_rfl_rfl _).symm)
    exact congrArg Subtype.val hfix
  · intro h
    let δ : Path (f w.val) (f w.val) := γ.map i.continuous
    let Γ : C(unitInterval, E) := hf.liftPath δ w.val δ.source
    have hΓ (t : unitInterval) : f (Γ t) = (γ t).val :=
      congrFun (hf.liftPath_lifts δ w.val δ.source) t
    have h₀ : Γ 0 = w.val := hf.liftPath_zero δ w.val δ.source
    have h₁ : Γ 1 = w.val := h
    have hmem (t : unitInterval) : Γ t ∈ f ⁻¹' U := by
      change f (Γ t) ∈ U
      rw [hΓ t]
      exact (γ t).property
    let g (t : unitInterval) : f ⁻¹' U := ⟨Γ t, hmem t⟩
    have hg : Continuous g := Γ.continuous.subtype_mk hmem
    let η : Path w w :=
      ⟨⟨g, hg⟩, Subtype.ext h₀, Subtype.ext h₁⟩
    refine ⟨FundamentalGroup.fromPath (mk η), ?_⟩
    apply CategoryTheory.End.ext
    change mk (η.map q.continuous) = mk γ
    apply congrArg mk
    apply Path.ext
    funext t
    exact Subtype.ext (hΓ t)

theorem centred_sheet_restriction_aux
    (c : boundary_punctured 17) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j))
    (b : CentredParameters c R)
    [PathConnectedSpace (ComponentChartTotal c b)]
    [LocallyPathConnectedSpace (ComponentChartTotal c b)]
    [PathConnectedSpace (RestrictedTotal c b)] [LocallyPathConnectedSpace (RestrictedTotal c b)]
    (hcover : IsCoveringMap projection)
    (z : ComponentChartTotal c b)
    (a : Path.Homotopic.Quotient referenceConfiguration (componentChartProjection c hR hsep b z).val)
    (hloops : ∀ l : FundamentalGroup (windowComponent c b) (componentChartProjection c hR hsep b z),
      l ∈ (FundamentalGroup.map (componentChartProjection c hR hsep b) z).range ↔
        FundamentalGroup.fromPath
          ((a.trans (l.toPath.map ⟨Subtype.val, continuous_subtype_val⟩)).trans a.symm) ∈
            sheetSubgroup) :
    ∃ e : (ComponentChartTotal c b) ≃ₜ RestrictedTotal c b,
      (e z).val = PathSubgroupCover.sheet sheetSubgroup a ∧
      ∀ w, restrictedProjection c b (e w) = componentChartProjection c hR hsep b w := by
  let p := componentChartProjection c hR hsep b
  let hq := hcover.restrictPreimage (windowComponent c b)
  let q : C(RestrictedTotal c b, windowComponent c b) :=
    ⟨restrictedProjection c b, hq.continuous⟩
  let w : RestrictedTotal c b := ⟨PathSubgroupCover.sheet sheetSubgroup a, (p z).property⟩
  have hw : q w = p z := rfl
  have hr (l : FundamentalGroup (windowComponent c b) (p z)) :
      l ∈ (FundamentalGroup.map p z).range ↔
        l ∈ (FundamentalGroup.map q w).range := by
    let γ := l.toPath.map (⟨Subtype.val, continuous_subtype_val⟩ :
      C(windowComponent c b, Configuration))
    let t := PathSubgroupCover.sheet sheetSubgroup a
    have hmon := PathSubgroupCover.monodromy_sheet sheetSubgroup hcover a γ
    have hfix : (hcover.monodromy γ ⟨t, rfl⟩).val = t ↔
        PathSubgroupCover.sheet sheetSubgroup (a.trans γ) = t :=
      iff_of_eq (congrArg (fun s : Total ↦ s = t) hmon)
    have hmem := (PathSubgroupCover.sheet_eq_iff sheetSubgroup a γ).symm
    exact (hloops l).trans (hmem.trans (eq_comm.trans
      (hfix.symm.trans (range_restricted_iff hcover w l).symm)))
  have map_eq {E : Type} [TopologicalSpace E]
      (f : C(E, windowComponent c b)) (x : E) :
      FundamentalGroup.mapOfEq f (rfl : f x = f x) = FundamentalGroup.map f x := by
    apply MonoidHom.ext
    intro l
    rw [FundamentalGroup.mapOfEq_apply, cast_rfl_rfl] <;> rfl
  have hforward : (FundamentalGroup.map p z).range ≤
      (FundamentalGroup.mapOfEq q (show q w = q w from rfl)).range := by
    rw [map_eq]
    exact fun l hl ↦ (hr l).mp hl
  have hback : (FundamentalGroup.map q w).range ≤
      (FundamentalGroup.mapOfEq p (show p z = p z from rfl)).range := by
    rw [map_eq]
    exact fun l hl ↦ (hr l).mpr hl
  obtain ⟨e, he, hs, _⟩ := covering_conjugacy_of_range_le p q
    (component_covering c hR hsep b) hq (Homeomorph.refl _) z w hw hforward hback
  exact ⟨e, congrArg Subtype.val he, hs⟩

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheet
