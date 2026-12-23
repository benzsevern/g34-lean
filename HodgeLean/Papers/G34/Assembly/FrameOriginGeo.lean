module

public import HodgeLean.Papers.G34.Assembly.FrameOriginGeoProofs
public import HodgeLean.Papers.G34.Assembly.ActualFrameGeo

@[expose] public section

/-!
# Frame origin at any slit pin and at the geometric pin (Leray chain S, unit G5e)

Unit U5a (`g34_s2_frame_origin_eq_limit`) was stated at the old slit pin of `Assembly.ActualPins`
and its joint appendix cells, with unipotence read from unit U1 at that pin. This file states:

- `frame_origin_eq_limit_of_nilpotent P c p hT`: the text of `g34_s2_frame_origin_eq_limit` at an
  arbitrary slit pin `P : G34SlitComparisonPin` (with `SlitD := rootData P.data`) and an arbitrary
  cells pin `p : G34PhiAppendixCellPin P c`, where the unipotence of the local monodromies
  `T_P(j)` is the binder `hT` (in place of U1);
- `frame_origin_eq_limit_geo`: its instance at the geometric pins of units G3 and G5a
  (`slitComparisonPinGeo`, `curvePeriodMarksGeo`, `jointAppendixCellsGeo`) with unit G5c's
  `slit_monodromy_isNilpotent_geo` as `hT`.

The body is the body of U5a with the pins and `hT` made parameters (`FrameOriginGeoProofs`);
`selected_limit_rank_copy` is already stated over any pin. No statement or proof here names the
old pin. `FrameOriginGeoChecks` instantiates the generic statement at the old pin with U1 and
recovers the text of U5a.

Scope: implication from `hT` for any pin, and its instance at the geometric pin. Not claimed: S2
at the geometric pin (unit G5f) or any later unit. Assembly instrument: assumes the listed
premises.
-/

noncomputable section

open Filter Topology
open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.G34Native
open scoped UpperHalfPlane TensorProduct

namespace HodgeLean.Papers.G34.G34FrameOriginGeo

set_option hygiene false in
local notation "SlitD" => MarkedPhiPoweredTransportSplit.rootData P.data
set_option hygiene false in
set_option quotPrecheck false in
local notation "zRef" => (fun _ : Fin 17 ↦ (SlitD).reference)
set_option hygiene false in
local notation "bRef" => (boundary_cover 17 zRef)
local notation "root" => hp_embed QuadraticAlgebra.omega

local notation "SlitG" =>
  MarkedPhiPoweredTransportSplit.rootData G34ActualPinsGeo.slitComparisonPinGeo.data
set_option quotPrecheck false in
local notation "zRefG" => (fun _ : Fin 17 ↦ (SlitG).reference)
local notation "bRefG" => (boundary_cover 17 zRefG)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **Frame origin at any slit pin with unipotent monodromy** (U5a at `P`, `p`): if every local
monodromy `T_P(j)` of the slit variation of `P` is unipotent, and `τ` has analytic coordinates on
the open `W ∋ 0`, is independent at `0`, and spans the untwisted `F¹` plane meet the
`root`-eigenspace at every covered point of `W`, then the span of `τ · 0` is the limit pullback of
the cells pin `p` carried by its left embedding (that is, `limitPlane ⊓ E`). Source: Schmid,
Variation of Hodge Structure: The Singularities of the Period Mapping, Invent. Math. 22 (1973),
(4.12), p. 233 (citation not checked against the text), through `e1_limitHodge_tendsto_weightOne`;
G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.2, Lemma 8.3; text and body of `g34_s2_frame_origin_eq_limit`
with `hT` in place of U1; `G34PlaneCompletionActual.selected_limit_rank_copy`,
`G34FlatPositiveMark.leftEmbed_range`. -/
theorem frame_origin_eq_limit_of_nilpotent (P : G34SlitComparisonPin)
    (c : G34CurvePeriodMarkPin P) (p : G34PhiAppendixCellPin P c)
    (hT : ∀ j : Fin 17,
      IsNilpotent ((boundary_monodromy (SlitD).variation (fun _ ↦ (SlitD).reference) j).toLinearMap
        - 1))
    (W : Set (Fin 17 → ℂ)) (hW : IsOpen W) (h0 : (0 : Fin 17 → ℂ) ∈ W)
    (τ : Fin 4 → (Fin 17 → ℂ) → (SlitD).variation.L.cFiber bRef)
    (hτ : ∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord _ (τ i u)) W)
    (hli : LinearIndependent ℂ (fun i ↦ τ i 0))
    (hspan : ∀ z, (boundary_cover 17 z).val ∈ W →
      Submodule.span ℂ (Set.range fun i ↦ τ i (boundary_cover 17 z).val) =
        boundary_untwisted (SlitD).variation zRef z 1 ⊓
          Module.End.eigenspace (marked_diagonal_operator SlitD) root) :
    Submodule.span ℂ (Set.range fun i ↦ τ i 0) =
      p.limitPullback.map p.leftEmbed :=
  frame_origin_eq_limit_of_nilpotent_aux P c p hT W hW h0 τ hτ hli hspan

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **Frame origin at the geometric pins** (U5a at `slitComparisonPinGeo`, `jointAppendixCellsGeo`):
`frame_origin_eq_limit_of_nilpotent` with unit G5c's unipotence. Source: G34 v1.5
(`weil-qsqrt3-v1.5.tex`), §8.2, Lemma 8.3, and §8.1, Lemma 8.2 with Appendix A (unipotence, unit
G5c); Schmid, Invent. Math. 22 (1973), (4.12) (citation not checked against the text);
`frame_origin_eq_limit_of_nilpotent`, `G34ActualFrameGeo.slit_monodromy_isNilpotent_geo`. -/
theorem frame_origin_eq_limit_geo
    (W : Set (Fin 17 → ℂ)) (hW : IsOpen W) (h0 : (0 : Fin 17 → ℂ) ∈ W)
    (τ : Fin 4 → (Fin 17 → ℂ) → (SlitG).variation.L.cFiber bRefG)
    (hτ : ∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord _ (τ i u)) W)
    (hli : LinearIndependent ℂ (fun i ↦ τ i 0))
    (hspan : ∀ z, (boundary_cover 17 z).val ∈ W →
      Submodule.span ℂ (Set.range fun i ↦ τ i (boundary_cover 17 z).val) =
        boundary_untwisted (SlitG).variation zRefG z 1 ⊓
          Module.End.eigenspace (marked_diagonal_operator SlitG) root) :
    Submodule.span ℂ (Set.range fun i ↦ τ i 0) =
      G34ActualPinsGeoCells.jointAppendixCellsGeo.limitPullback.map
        G34ActualPinsGeoCells.jointAppendixCellsGeo.leftEmbed :=
  frame_origin_eq_limit_of_nilpotent G34ActualPinsGeo.slitComparisonPinGeo
    G34ActualPinsGeoCells.curvePeriodMarksGeo G34ActualPinsGeoCells.jointAppendixCellsGeo
    G34ActualFrameGeo.slit_monodromy_isNilpotent_geo W hW h0 τ hτ hli hspan

#print axioms frame_origin_eq_limit_of_nilpotent
#print axioms frame_origin_eq_limit_geo

end HodgeLean.Papers.G34.G34FrameOriginGeo
