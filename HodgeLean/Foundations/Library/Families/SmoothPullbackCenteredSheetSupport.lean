module

public import HodgeLean.Foundations.Library.Families.SmoothPullbackChartInput
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! # Restriction and translation of a pullback sheet -/

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory Set Topology

namespace HodgeLean.Foundations.Library.Families.SmoothPullbackCenteredSheetSupport

open SmoothPullbackAtlas (AnalyticPullback)

private def translateFibres {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
    [AddGroup F] [IsTopologicalAddGroup F] (a : B → F) (ha : Continuous a) :
    B × F ≃ₜ B × F where
  toFun z := (z.1, z.2 - a z.1)
  invFun z := (z.1, z.2 + a z.1)
  left_inv z := Prod.ext rfl (sub_add_cancel z.2 (a z.1))
  right_inv z := Prod.ext rfl (add_sub_cancel_right z.2 (a z.1))
  continuous_toFun := continuous_fst.prodMk (continuous_snd.sub (ha.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.add (ha.comp continuous_fst))

/-- Restrict a sheet to the base points whose section values lie in its source, then subtract
the sheet coordinates of the section on that window. -/
theorem exists_centeredPullbackSheet_of_sheet
    {B F : Type} [TopologicalSpace B] [TopologicalSpace F] [AddGroup F]
    [IsTopologicalAddGroup F] {X M : Over (Spec ↧ℂ)} (p : X ⟶ M)
    (q : B → ComplexPoint M) (s : B → ComplexPoint X) (hs : Continuous s)
    (hsp : ∀ b, Point.map p (s b) = q b) (b₀ : B)
    (D : Set (ComplexPoint X)) (c : ComplexPoint X → F)
    (e : OpenPartialHomeomorph (AnalyticPullback p q) (B × F))
    (h₀ : (⟨(b₀, s b₀), hsp b₀⟩ : AnalyticPullback p q) ∈ e.source)
    (he : ∀ y ∈ e.source, y.1.2 ∈ D ∧ e y = (y.1.1, c y.1.2)) :
    ∃ (U : TopologicalSpace.Opens B) (_ : b₀ ∈ U)
      (d : OpenPartialHomeomorph (AnalyticPullback p (fun b : U ↦ q b)) (U × F)),
      (∀ b : U, (⟨(b, s b), hsp b⟩ : AnalyticPullback p (fun t : U ↦ q t)) ∈ d.source) ∧
      ∀ y ∈ d.source, y.1.2 ∈ D ∧ d y = (y.1.1, c y.1.2 - c (s y.1.1)) := by
  let lift (b : B) : AnalyticPullback p q := ⟨(b, s b), hsp b⟩
  have hlift : Continuous lift := (continuous_id.prodMk hs).subtype_mk _
  let U : TopologicalSpace.Opens B := ⟨lift ⁻¹' e.source, e.open_source.preimage hlift⟩
  have hb₀ : b₀ ∈ U := h₀
  let P := AnalyticPullback p (fun b : U ↦ q b)
  let includePullback (y : P) : AnalyticPullback p q := ⟨(y.1.1, y.1.2), y.2⟩
  let includeProduct : U × F → B × F := Prod.map Subtype.val id
  have hU : IsOpenEmbedding (Subtype.val : U → B) := U.2.isOpenEmbedding_subtypeVal
  have hPullback : IsOpenEmbedding includePullback := by
    have hProd : IsEmbedding (fun y : P ↦ ((y.1.1 : B), y.1.2)) :=
      (hU.prodMap IsOpenEmbedding.id).isEmbedding.comp IsEmbedding.subtypeVal
    refine ⟨hProd.codRestrict {z : B × ComplexPoint X | Point.map p z.2 = q z.1}
      (fun y ↦ y.2), ?_⟩
    have hRange : range includePullback = {y | y.1.1 ∈ U} := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        exact z.1.1.2
      · intro hy
        exact ⟨⟨(⟨y.1.1, hy⟩, y.1.2), y.2⟩, rfl⟩
    rw [hRange]
    exact U.2.preimage (continuous_fst.comp continuous_subtype_val)
  letI : Nonempty P := ⟨⟨(⟨b₀, hb₀⟩, s b₀), hsp b₀⟩⟩
  letI : Nonempty (U × F) := ⟨(⟨b₀, hb₀⟩, 0)⟩
  let left := hPullback.toOpenPartialHomeomorph includePullback
  let right := (hU.prodMap (IsOpenEmbedding.id (X := F))).toOpenPartialHomeomorph includeProduct
  let restricted := (left.trans e).trans right.symm
  have hRight (y : P) (hy : includePullback y ∈ e.source) : e (left y) ∈ right.target := by
    change e (includePullback y) ∈ right.target
    rw [show right.target = range includeProduct from
      IsOpenEmbedding.toOpenPartialHomeomorph_target _ _]
    exact ⟨(y.1.1, c y.1.2), (he _ hy).2.symm⟩
  have hSource (y : P) : y ∈ restricted.source ↔ includePullback y ∈ e.source := by
    simp only [restricted, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_apply,
      mem_inter_iff, mem_preimage, OpenPartialHomeomorph.symm_source]
    exact ⟨fun h ↦ h.1.2, fun hy ↦ ⟨⟨mem_univ _, hy⟩, hRight y hy⟩⟩
  have hRestricted (y : P) (hy : includePullback y ∈ e.source) :
      restricted y = (y.1.1, c y.1.2) := by
    let z : U × F := (y.1.1, c y.1.2)
    have heq : e (includePullback y) = right z := (he _ hy).2
    have hz : z ∈ right.source := mem_univ _
    change right.symm (e (includePullback y)) = _
    rw [heq]
    exact right.left_inv hz
  let shift (b : U) : F := (e (lift b)).2
  have hShift : Continuous shift := continuous_snd.comp
    (e.continuousOn.comp_continuous (hlift.comp continuous_subtype_val) fun b ↦ b.2)
  let d := restricted.transHomeomorph (translateFibres shift hShift)
  refine ⟨U, hb₀, d, fun b ↦ (hSource _).2 b.2, ?_⟩
  intro y hy
  have hy' := (hSource y).1 hy
  have hSection (b : U) : shift b = c (s b) := congrArg Prod.snd (he (lift b) b.2).2
  refine ⟨(he _ hy').1, ?_⟩
  change ((restricted y).1, (restricted y).2 - shift (restricted y).1) = _
  rw [hRestricted y hy', hSection]

#print axioms exists_centeredPullbackSheet_of_sheet

end HodgeLean.Foundations.Library.Families.SmoothPullbackCenteredSheetSupport
