module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Families.CompactChartContinuation
import all HodgeLean.Foundations.Library.Families.CompactChartContinuationProofs
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-! Integral chart transport of a continuously moving singular cycle. -/

noncomputable section

open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.MarkedE4TransportMotion

variable {B X Y : Type} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
  {π : X → B}

private def slice (M : C(unitInterval × Y, X)) (t : unitInterval)
    (b : B) (h : ∀ y, π (M (t, y)) = b) :
    TopCat.of Y ⟶ TopCat.of {x : X // π x = b} :=
  TopCat.ofHom ⟨fun y ↦ ⟨M (t, y), h y⟩,
    (M.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk h⟩

private theorem chart_slice {U : Set B} {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
    (chart : CompactFamilyChart π U Z) {b c : U} (p : Path b c)
    (M : C(unitInterval × Y, X)) (h : ∀ t y, π (M (t, y)) = (p t).val)
    (z : b6m_H1 Y) :
    chart.geometricH1Transport b c (homologyMap ℤ 1 (slice M 0 b.val
      (fun y ↦ (h 0 y).trans (congrArg Subtype.val p.source))) z) =
    homologyMap ℤ 1 (slice M 1 c.val
      (fun y ↦ (h 1 y).trans (congrArg Subtype.val p.target))) z := by
  let f := slice M 0 b.val (fun y ↦ (h 0 y).trans (congrArg Subtype.val p.source))
  let g := slice M 1 c.val (fun y ↦ (h 1 y).trans (congrArg Subtype.val p.target))
  let Bc : C({x : X // π x = b.val}, Z) :=
    ⟨chart.fibreCoordinate b, (chart.fibreCoordinate b).continuous⟩
  let Cc : C({x : X // π x = c.val}, Z) :=
    ⟨chart.fibreCoordinate c, (chart.fibreCoordinate c).continuous⟩
  let H : ContinuousMap.Homotopy ((f ≫ TopCat.ofHom Bc).hom)
      ((g ≫ TopCat.ofHom Cc).hom) :=
    { toFun := fun v ↦ (chart.trivialization ⟨M v, (h v.1 v.2).symm ▸ (p v.1).property⟩).2
      continuous_toFun := continuous_snd.comp (chart.trivialization.continuous.comp
        (M.continuous.subtype_mk _))
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun _ ↦ rfl }
  have eqH : homologyMap ℤ 1 (f ≫ TopCat.ofHom Bc) =
      homologyMap ℤ 1 (g ≫ TopCat.ofHom Cc) :=
    congrArg ModuleCat.Hom.hom
      (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor H (ModuleCat.of ℤ ℤ) 1)
  rw [homologyMap_comp, homologyMap_comp] at eqH
  change (b6m_H1Equiv (chart.fibreCoordinate c)).symm
      (b6m_H1Equiv (chart.fibreCoordinate b) (homologyMap ℤ 1 f z)) = homologyMap ℤ 1 g z
  apply (b6m_H1Equiv (chart.fibreCoordinate c)).injective
  rw [LinearEquiv.apply_symm_apply]
  exact LinearMap.congr_fun eqH z

private theorem graph_slice {b c : B} {p : Path b c}
    {e : ChartPathTransportBetween (π := π) b c} (he : ChartPathTransportGraph p e)
    (M : C(unitInterval × Y, X)) (h : ∀ t y, π (M (t, y)) = p t) (z : b6m_H1 Y) :
    e (homologyMap ℤ 1 (slice M 0 b (fun y ↦ (h 0 y).trans p.source)) z) =
    homologyMap ℤ 1 (slice M 1 c (fun y ↦ (h 1 y).trans p.target)) z := by
  induction he generalizing M with
  | refl b =>
      let H : ContinuousMap.Homotopy
          (slice M 0 b (fun y ↦ (h 0 y).trans (Path.refl b).source)).hom
          (slice M 1 b (fun y ↦ (h 1 y).trans (Path.refl b).target)).hom :=
        { toFun := fun v ↦ ⟨M v, h v.1 v.2⟩
          continuous_toFun := M.continuous.subtype_mk _
          map_zero_left := fun _ ↦ rfl
          map_one_left := fun _ ↦ rfl }
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor H
          (ModuleCat.of ℤ ℤ) 1)) z
  | chart chart segment => exact chart_slice chart segment M h z
  | @trans b c d p q e f _ _ ihp ihq =>
      let L : C(unitInterval, unitInterval) :=
        ⟨firstHalf, (continuous_subtype_val.div_const 2).subtype_mk _⟩
      let R : C(unitInterval, unitInterval) :=
        ⟨secondHalf, ((continuous_subtype_val.add continuous_const).div_const 2).subtype_mk _⟩
      let ML := M.comp (L.prodMap (ContinuousMap.id Y))
      let MR := M.comp (R.prodMap (ContinuousMap.id Y))
      have hML (t : unitInterval) (y : Y) : π (ML (t, y)) = p t :=
        (h (L t) y).trans (trans_firstHalf p q t)
      have hMR (t : unitInterval) (y : Y) : π (MR (t, y)) = q t :=
        (h (R t) y).trans (trans_secondHalf p q t)
      have hL : L 0 = 0 := by
        apply Subtype.ext
        change (0 : ℝ) / 2 = 0
        exact zero_div _
      have hR : R 1 = 1 := by
        apply Subtype.ext
        change ((1 : ℝ) + 1) / 2 = 1
        norm_num
      have hmid : L 1 = R 0 := by
        apply Subtype.ext
        change (1 : ℝ) / 2 = (0 + 1) / 2
        rw [zero_add]
      have hstart : slice ML 0 b (fun y ↦ (hML 0 y).trans p.source) =
          slice M 0 b (fun y ↦ (h 0 y).trans (p.trans q).source) :=
        TopCat.ext (fun y ↦ Subtype.ext (congrArg (fun t ↦ M (t, y)) hL))
      have hmeet : slice ML 1 c (fun y ↦ (hML 1 y).trans p.target) =
          slice MR 0 c (fun y ↦ (hMR 0 y).trans q.source) :=
        TopCat.ext (fun y ↦ Subtype.ext (congrArg (fun t ↦ M (t, y)) hmid))
      have hend : slice MR 1 d (fun y ↦ (hMR 1 y).trans q.target) =
          slice M 1 d (fun y ↦ (h 1 y).trans (p.trans q).target) :=
        TopCat.ext (fun y ↦ Subtype.ext (congrArg (fun t ↦ M (t, y)) hR))
      have left := ihp ML hML
      have right := ihq MR hMR
      rw [hstart, hmeet] at left
      rw [hend] at right
      exact (congrArg f left).trans right

set_option maxHeartbeats 400000 in
/-- A continuous motion of compact fibres over the representative path induces the
same integral homology map as any chart walk in its relative homotopy class.
Source: Hatcher, Algebraic Topology (2002), §§1.2 and 2.1, and homotopy invariance of singular homology. -/
public theorem fibreMove_eq_of_motion (products : HasOpenProducts π)
    {b c : B} (p : Path b c) (w : CompactChartWalk π b c)
    (hw : pathClass w = Path.Homotopic.Quotient.mk p)
    (u : Y ≃ₜ {x : X // π x = b}) (v : Y ≃ₜ {x : X // π x = c})
    (M : C(unitInterval × Y, X)) (h : ∀ t y, π (M (t, y)) = p t)
    (h₀ : ∀ y, M (0, y) = (u y).val) (h₁ : ∀ y, M (1, y) = (v y).val) :
    (b6m_H1Equiv u).trans (b6m_H1Equiv (fibreMove w)) = b6m_H1Equiv v := by
  obtain ⟨T⟩ := openChartPathTransport_exists_aux products
  obtain ⟨q, hq, hTq⟩ := chartPathTransport_walk T w
  obtain ⟨e, he⟩ := chartPathTransportGraph_exists_aux products p
  have hgraph {b' c' : B} {r : Path b' c'} {m : ChartPathTransportBetween (π := π) b' c'}
      (hm : ChartPathTransportGraph r m) : T.transport r = m := by
    induction hm with
    | refl => exact T.refl _
    | chart chart segment => exact T.chart chart segment
    | trans _ _ ih₁ ih₂ => rw [T.trans, ih₁, ih₂]
  have hpath := openChartPathTransport_homotopic_aux products T q p (hq.trans hw)
  rw [hTq, hgraph he, ← fibreMove_H1_eq_chartWalkH1Transport] at hpath
  have hu : slice M 0 b (fun y ↦ (h 0 y).trans p.source) = TopCat.ofHom ⟨u, u.continuous⟩ :=
    TopCat.ext (fun y ↦ Subtype.ext (h₀ y))
  have hv : slice M 1 c (fun y ↦ (h 1 y).trans p.target) = TopCat.ofHom ⟨v, v.continuous⟩ :=
    TopCat.ext (fun y ↦ Subtype.ext (h₁ y))
  apply LinearEquiv.ext
  intro z
  have hz := graph_slice he M h z
  rw [hu, hv] at hz
  exact (congrArg (fun f : _ ≃ₗ[ℤ] _ ↦ f (b6m_H1Equiv u z)) hpath).trans hz

#print axioms fibreMove_eq_of_motion

end HodgeLean.Foundations.Program.G34Native.MarkedE4TransportMotion
