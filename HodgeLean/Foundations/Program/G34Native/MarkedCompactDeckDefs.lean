module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactTotalDefs
public import HodgeLean.Foundations.Library.Hurwitz.PathSubgroupCoverTransport
import all HodgeLean.Foundations.Library.Hurwitz.PathSubgroupCoverTransportProofs

public section

noncomputable section

open Filter Set Topology HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

open MarkedMovingDiscFill

local notation "Sheet" => MarkedFullBaseGlobalSheet.Total
local notation "proj" => MarkedFullBaseGlobalSheet.projection
local notation "Loop" => FundamentalGroup MarkedFullBaseDescent.Configuration
  MarkedFullBaseGlobalSheet.referenceConfiguration
local notation "Disc" => PowerDisc.Disc
local notation "Punctured" => PowerDisc.Punctured

/-- The global sheet map prefixes the path representing a sheet by the incoming loop.
Source: the explicit prefix in `change_path_deck_homeomorph`. -/
def globalDeck (g : Loop) : Sheet ≃ₜ Sheet :=
  let H := MarkedFullBaseGlobalSheet.sheetSubgroup
  letI : H.Normal := by
    change MarkedFullBaseGlobalSheet.sheetSubgroup.Normal
    rw [MarkedFullBaseGlobalSheet.sheetSubgroup_eq_normalClosure]
    infer_instance
  { toFun := PathSubgroupCover.prefixSheet H g.toPath
    invFun := PathSubgroupCover.prefixSheet H g.toPath.symm
    left_inv := PathSubgroupCover.prefix_cancel H g.toPath
    right_inv := by
      intro s
      have h := PathSubgroupCover.prefix_cancel H g.toPath.symm s
      have hh : g.toPath.symm.symm = g.toPath := by
        induction g.toPath using Path.Homotopic.Quotient.ind with
        | mk p => exact congrArg Path.Homotopic.Quotient.mk (Path.symm_symm p)
      rwa [hh] at h
    continuous_toFun := PathSubgroupCover.continuous_prefix H g.toPath
    continuous_invFun := PathSubgroupCover.continuous_prefix H g.toPath.symm }

-- Checks the requested prefix on a global path sheet.
example (g : Loop) (x : MarkedFullBaseDescent.Configuration)
    (p : Path.Homotopic.Quotient MarkedFullBaseGlobalSheet.referenceConfiguration x) :
    globalDeck g (PathSubgroupCover.sheet MarkedFullBaseGlobalSheet.sheetSubgroup p) =
      PathSubgroupCover.sheet MarkedFullBaseGlobalSheet.sheetSubgroup (g.toPath.trans p) := rfl

private theorem globalDeck_over (g : Loop) (x : Sheet) :
    proj (globalDeck g x) = proj x := by
  induction x using Quot.ind with
  | mk p => rfl

private abbrev DiscPullback (a : Patch) := DiscSheets a.centre
  (MarkedFullBaseGlobalSheet.powered_positions_separated a.centre).1
  (MarkedFullBaseGlobalSheet.powered_positions_separated a.centre).2 a.parameter a.label

private def pullbackDeck (g : Loop) (a : Patch) : DiscPullback a ≃ₜ DiscPullback a :=
  ((Homeomorph.refl _).prodCongr (globalDeck g)).subtype (fun x ↦ by
    let h := MarkedFullBaseGlobalSheet.powered_positions_separated a.centre
    let q := movingDiscChart a.centre h.1 h.2 a.parameter a.label x.1
    change (proj x.2 = q) ↔ (proj (globalDeck g x.2) = q)
    simp only [globalDeck_over])

private def componentDeck {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) : pathComponent x ≃ₜ pathComponent (e x) :=
  e.subtype (fun y ↦ ⟨fun h ↦ h.map e.continuous, fun h ↦ by
    change Joined x y
    have hi : Joined (e.symm (e x)) (e.symm (e y)) :=
      Joined.map (show Joined (e x) (e y) from h) e.symm.continuous
    simpa only [Homeomorph.symm_apply_apply] using hi⟩)

private def flipDisc : Disc ≃ₜ Disc :=
  PowerDisc.deck (k := 2) (by decide) ⟨-1, by simp [mem_rootsOfUnity]⟩

private def flipPunctured : Punctured ≃ₜ Punctured where
  toFun z := ⟨-z.val, neg_ne_zero.mpr z.property.1, by simpa only [norm_neg] using z.property.2⟩
  invFun z := ⟨-z.val, neg_ne_zero.mpr z.property.1, by simpa only [norm_neg] using z.property.2⟩
  left_inv z := Subtype.ext (neg_neg z.val)
  right_inv z := Subtype.ext (neg_neg z.val)
  continuous_toFun := continuous_subtype_val.neg.subtype_mk _
  continuous_invFun := continuous_subtype_val.neg.subtype_mk _

private theorem flipPower {P : Type*} [TopologicalSpace P] (z : P × Punctured) :
    PowerDisc.puncturedProjection P (k := 2) (by decide) (z.1, flipPunctured z.2) =
      PowerDisc.puncturedProjection P (k := 2) (by decide) z := by
  refine Prod.ext ?_ ?_
  · rfl
  · apply Subtype.ext
    change (-z.2.val) ^ 2 = z.2.val ^ 2
    ring

private def flippedModel {P : Type*} [TopologicalSpace P] :
    P × Punctured ≃ₜ P × Punctured := (Homeomorph.refl P).prodCongr flipPunctured

/-- Transport the patch through the global deck map, anchoring its target chart
at the image of the opposite square-root sheet.
Source: `Patch.based`, `Patch.over_base`, and the degree-two power-disc rotation. -/
def deckPatch (g : Loop) (a : Patch) : Patch := by
  let y := a.comparison (flippedModel (discModelPoint a.sheet))
  let e := pullbackDeck g a
  let comparison := (flippedModel.trans a.comparison).trans
    ((componentDeck e a.sheet).trans
      (Homeomorph.setCongr (pathComponent_congr ((componentDeck e a.sheet y).property)).symm))
  refine ⟨a.centre, a.parameter, a.label, e y.val, comparison, ?_, ?_⟩
  · have hcoord : (e y.val).val.1 = a.sheet.val.1 := by
      change discSheetProjection a.sheet y = a.sheet.val.1
      exact (a.over_base _).trans ((flipPower _).trans (discModelPoint_projects a.sheet).symm)
    have hpoint : discModelPoint (e y.val) = discModelPoint a.sheet :=
      congrArg (fun z : pathComponent a.parameter × Punctured ↦
        (z.1, (PowerDisc.squareRoot z.2).val)) hcoord
    rw [hpoint]
    rfl
  · intro z
    change discSheetProjection a.sheet (a.comparison (flippedModel z)) = _
    exact (a.over_base _).trans (flipPower z)

-- Checks that the transported patch retains the label of its branch.
example (g : Loop) (a : Patch) : (deckPatch g a).label = a.label := rfl

private theorem seam_deckPatch (g : Loop) (a : Patch)
    (z : pathComponent a.parameter × Punctured) :
    seam (deckPatch g a) (z.1, flipPunctured z.2) = globalDeck g (seam a z) := by
  have hz : (z.1, flipPunctured (flipPunctured z.2)) = z :=
    Prod.ext rfl (flipPunctured.left_inv z.2)
  change globalDeck g (seam a (z.1, flipPunctured (flipPunctured z.2))) = _
  rw [hz]

private theorem flip_filter :
    Filter.map flipPunctured (Filter.comap Subtype.val (𝓝 (0 : ℂ))) =
      Filter.comap Subtype.val (𝓝 (0 : ℂ)) := by
  let e : ℂ ≃ₜ ℂ := Homeomorph.neg ℂ
  have he : Filter.comap e (𝓝 (0 : ℂ)) = 𝓝 (0 : ℂ) := by
    rw [e.comap_nhds_eq]
    exact congrArg nhds (neg_zero : -(0 : ℂ) = 0)
  calc
    _ = Filter.map flipPunctured
        (Filter.comap flipPunctured (Filter.comap Subtype.val (𝓝 (0 : ℂ)))) := by
      rw [Filter.comap_comap]
      change Filter.map flipPunctured _ =
        Filter.map flipPunctured (Filter.comap (e ∘ Subtype.val) (𝓝 (0 : ℂ)))
      rw [← Filter.comap_comap, he]
    _ = _ := Filter.map_comap_of_surjective flipPunctured.surjective _

private theorem germ_deckPatch (g : Loop) (a : Patch) (b : pathComponent a.parameter) :
    verticalGerm (deckPatch g a) b = Filter.map (globalDeck g) (verticalGerm a b) := by
  unfold verticalGerm
  let L : Filter Punctured := Filter.comap Subtype.val (𝓝 (0 : ℂ))
  calc
    Filter.map (fun z ↦ seam (deckPatch g a) (b, z)) L =
        Filter.map (fun z ↦ seam (deckPatch g a) (b, z)) (Filter.map flipPunctured L) :=
      congrArg _ flip_filter.symm
    _ = Filter.map (globalDeck g) (Filter.map (fun z ↦ seam a (b, z)) L) := by
      rw [Filter.map_map, Filter.map_map]
      exact congrArg (fun f : Punctured → Sheet ↦ Filter.map f L)
        (funext fun z ↦ seam_deckPatch g a (b, z))

private abbrev Piece := Sheet ⊕ (Σ a : Patch, pathComponent a.parameter × Disc)

private def deckPiece (g : Loop) : Piece → Piece
  | .inl x => .inl (globalDeck g x)
  | .inr ⟨a, b, z⟩ => .inr ⟨deckPatch g a, b, flipDisc z⟩

private theorem deckPiece_label (g : Loop) (x : Piece) :
    pointLabel (deckPiece g x) =
      (pointLabel x).map (globalDeck g) (fun (b, j, L) ↦ (b, j, Filter.map (globalDeck g) L)) := by
  rcases x with x | ⟨a, b, z⟩
  · rfl
  have hz : (flipDisc z).val = -z.val := neg_one_mul z.val
  by_cases h : z.val = 0
  · have h' : (flipDisc z).val = 0 := by rw [hz, h, neg_zero]
    simp only [deckPiece, pointLabel, dif_pos h, dif_pos h', Sum.map_inr]
    exact congrArg (fun L ↦ Sum.inr (b.val.val, a.label, L)) (germ_deckPatch g a b)
  · have h' : (flipDisc z).val ≠ 0 := hz ▸ neg_ne_zero.mpr h
    simp only [deckPiece, pointLabel, dif_neg h, dif_neg h', Sum.map_inl]
    have hcoord : (⟨(flipDisc z).val, h', (flipDisc z).property⟩ : Punctured) =
        flipPunctured ⟨z.val, h, z.property⟩ := Subtype.ext hz
    rw [hcoord]
    exact congrArg Sum.inl (seam_deckPatch g a (b, ⟨z.val, h, z.property⟩))

/-- Extend the prefix map by the degree-two rotation in the transported filled chart.
Source: the seam-and-germ relation of `MarkedCompactTotal.pointLabel`. -/
def compactDeck (g : Loop) : Total → Total :=
  Quotient.lift (fun x ↦ attach (deckPiece g x)) (fun x y h ↦
    Quotient.sound (show pointLabel (deckPiece g x) = pointLabel (deckPiece g y) by
      rw [deckPiece_label, deckPiece_label, show pointLabel x = pointLabel y from h]))

-- Checks the actual filled coordinate changes sign, at half radius.
example (g : Loop) (a : Patch) (b : pathComponent a.parameter) :
    compactDeck g (patchMap a (b, ⟨1 / 2, by norm_num [norm_div, Complex.norm_two]⟩)) =
      patchMap (deckPatch g a) (b, ⟨-1 / 2, by norm_num [norm_div, Complex.norm_two]⟩) := by
  change patchMap (deckPatch g a) (b, flipDisc ⟨1 / 2, _⟩) = _
  congr 2
  apply Subtype.ext
  change (-1 : ℂ) * (1 / 2) = -1 / 2
  norm_num

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal
