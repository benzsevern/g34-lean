module

public import HodgeLean.Papers.G34.Assembly.ActualSlitFramesAnyPinProofs

@[expose] public section

/-!
# Schmid and eigen frames at any slit pin with unipotent monodromy (Leray chain S, unit G5d)

The degeneration units U3 and U4 were stated at the old slit pin of `Assembly.ActualPins`
(`g34_actual_slit_schmid_frames`, `g34_actual_slit_eigen_inputs`, `g34_actual_slit_eigen_frames`),
with unipotence read from unit U1 at that pin. This file states the same three texts at an
arbitrary slit pin `P : G34SlitComparisonPin`, with `SlitD := rootData P.data`:

- `slit_schmid_frames_of_nilpotent P hT`: the text of `g34_actual_slit_schmid_frames`, where the
  unipotence of the local monodromies `T_P(j)` is the binder `hT` (in place of U1);
- `slit_eigen_inputs P`: the text of `g34_actual_slit_eigen_inputs`; it reads only the field
  `P.flat_quadratic_action`;
- `slit_eigen_frames_of_nilpotent P hT`: the text of `g34_actual_slit_eigen_frames`.

The bodies are the bodies at the old pin with `P` and `hT` made parameters
(`ActualSlitFramesAnyPinProofs`). None of them names the old pin. `ActualSlitFramesAnyPinChecks`
instantiates all three at the old pin with U1 and recovers the original statements.

Scope: implication from `hT` for any pin. Not claimed: `hT` at the geometric pin
`slitComparisonPinGeo` (unit G5c), the instances there (G5d step 3, after G5c), the frame origin
(G5e) or S2 at the new pin (G5f). Assembly instrument: assumes the listed
premises.
-/

noncomputable section

open Filter Topology
open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.G34Native
open scoped UpperHalfPlane TensorProduct

namespace HodgeLean.Papers.G34.G34ActualSlitFramesAnyPin

set_option hygiene false in
local notation "SlitD" => MarkedPhiPoweredTransportSplit.rootData P.data
set_option hygiene false in
set_option quotPrecheck false in
local notation "zRef" => (fun _ : Fin 17 ↦ (SlitD).reference)
set_option hygiene false in
local notation "bRef" => (boundary_cover 17 zRef)
local notation "root" => hp_embed QuadraticAlgebra.omega

/-- **Schmid frames at any slit pin with unipotent monodromy** (U3 at `P`): if every local monodromy
`T_P(j)` of the slit variation of `P` is unipotent, then near the origin of the closed polydisc the
extended untwisted Hodge plane `F¹` has eight analytic, pointwise independent frames, spanning
`boundary_untwisted (SlitD).variation zRef z 1` at every punctured point of the neighbourhood.
Source: Schmid, Variation of Hodge Structure: The Singularities of the Period Mapping, Invent. Math.
22 (1973), (4.12), p. 233 (citation not checked against the text), through
`schmid_polydisc_extension_aux`; G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.2, the extension paragraph
after Lemma 8.2; text and body of `g34_actual_slit_schmid_frames` with `hT` in place of U1. -/
theorem slit_schmid_frames_of_nilpotent (P : G34SlitComparisonPin)
    (hT : ∀ j : Fin 17,
      IsNilpotent ((boundary_monodromy (SlitD).variation (fun _ ↦ (SlitD).reference) j).toLinearMap
        - 1)) :
    ∃ U : TopologicalSpace.Opens (Fin 17 → ℂ), (0 : Fin 17 → ℂ) ∈ U ∧
      (∀ u ∈ U, ∀ j, ‖u j‖ < 1) ∧
      ∃ σ : Fin 8 → (Fin 17 → ℂ) →
          (SlitD).variation.L.cFiber (boundary_cover 17 fun _ ↦ (SlitD).reference),
        (∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord _ (σ i u)) U) ∧
        (∀ u ∈ U, LinearIndependent ℂ (fun i ↦ σ i u)) ∧
        (∀ z, (boundary_cover 17 z).val ∈ U →
          Submodule.span ℂ (Set.range fun i ↦ σ i (boundary_cover 17 z).val) =
            boundary_untwisted (SlitD).variation (fun _ ↦ (SlitD).reference) z 1) :=
  slit_schmid_frames_of_nilpotent_aux P hT

/-- **Eigen inputs at any slit pin**: the flat rational action of `P.flat_quadratic_action` is flat,
matches the Prym action on the positive slit, complexifies at the reference fibre to
`marked_diagonal_operator SlitD`, stabilises `F¹` at every punctured point, and satisfies the split
quadratic with roots `root = i√3` and `-root`. Source: G34 v1.5, §3, Lemma 3.3 (`J² = -3`) and the
proof of Lemma 3.5 (`lem:constancy`), citation not checked against the text; text and body of
`g34_actual_slit_eigen_inputs` at `P`. -/
theorem slit_eigen_inputs (P : G34SlitComparisonPin) :
    ∃ A : ∀ b, Module.End ℚ ((SlitD).variation.L.fiber b),
      (∀ {b d} (γ : Path.Homotopic.Quotient b d) (x : (SlitD).variation.L.fiber b),
        (SlitD).variation.L.transport γ (A b x) = A d ((SlitD).variation.L.transport γ x)) ∧
      (∀ b (hb : ∀ j, 0 < (b.val j).re) x,
        (SlitD).compare b hb (A b x) =
          (markedPrintedGeometricPrymFamily.toPrymFamily.fiber
            (markedRootPlumbingSelector markedRootPlumbingExponent
              ⟨_, (SlitD).chart_mem b hb⟩)).W.J ((SlitD).compare b hb x)) ∧
      (A bRef).baseChange ℂ = marked_diagonal_operator SlitD ∧
      (∀ b, ∀ x ∈ (SlitD).variation.F 1 b, (A b).baseChange ℂ x ∈ (SlitD).variation.F 1 b) ∧
      ∀ x : (SlitD).variation.L.cFiber bRef,
        (A bRef).baseChange ℂ ((A bRef).baseChange ℂ x - (-root) • x) =
          root • ((A bRef).baseChange ℂ x - (-root) • x) :=
  slit_eigen_inputs_aux P

/-- **Eigen frames at any slit pin with unipotent monodromy** (U4 at `P`): under `hT`, U3's eight
frames at `P` carry, near the origin, four analytic, pointwise independent frames of their meet with
the `root`-eigenspace of the reference diagonal operator; they span
`boundary_untwisted (SlitD).variation zRef z 1 ⊓ E` at every punctured point. Source: Schmid,
Invent. Math. 22 (1973), (4.12) (citation not checked against the text); G34 v1.5, §8.2, Lemma 8.3
(`lem:hodgetate`) and the Weil-type Hodge numbers `(4,4)`; text and body of
`g34_actual_slit_eigen_frames` at `P`, through `slit_schmid_frames_of_nilpotent` and
`slit_eigen_inputs`. -/
theorem slit_eigen_frames_of_nilpotent (P : G34SlitComparisonPin)
    (hT : ∀ j : Fin 17,
      IsNilpotent ((boundary_monodromy (SlitD).variation (fun _ ↦ (SlitD).reference) j).toLinearMap
        - 1)) :
    ∃ W : Set (Fin 17 → ℂ), IsOpen W ∧ (0 : Fin 17 → ℂ) ∈ W ∧ (∀ u ∈ W, ∀ j, ‖u j‖ < 1) ∧
      ∃ σ : Fin 8 → (Fin 17 → ℂ) → (SlitD).variation.L.cFiber bRef,
        (∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord _ (σ i u)) W) ∧
        (∀ u ∈ W, LinearIndependent ℂ (fun i ↦ σ i u)) ∧
        (∀ z, (boundary_cover 17 z).val ∈ W →
          Submodule.span ℂ (Set.range fun i ↦ σ i (boundary_cover 17 z).val) =
            boundary_untwisted (SlitD).variation zRef z 1) ∧
      ∃ τ : Fin 4 → (Fin 17 → ℂ) → (SlitD).variation.L.cFiber bRef,
        (∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord _ (τ i u)) W) ∧
        (∀ u ∈ W, LinearIndependent ℂ (fun i ↦ τ i u) ∧
          Submodule.span ℂ (Set.range fun i ↦ τ i u) =
            Submodule.span ℂ (Set.range fun i ↦ σ i u) ⊓
              Module.End.eigenspace (marked_diagonal_operator SlitD) root) ∧
        ∀ z, (boundary_cover 17 z).val ∈ W →
          Submodule.span ℂ (Set.range fun i ↦ τ i (boundary_cover 17 z).val) =
            boundary_untwisted (SlitD).variation zRef z 1 ⊓
              Module.End.eigenspace (marked_diagonal_operator SlitD) root :=
  slit_eigen_frames_of_nilpotent_aux P hT

/-- Reading the wrapper: under `hT`, the neighbourhood of `slit_schmid_frames_of_nilpotent`
contains the origin. -/
example (P : G34SlitComparisonPin)
    (hT : ∀ j : Fin 17,
      IsNilpotent ((boundary_monodromy (SlitD).variation (fun _ ↦ (SlitD).reference) j).toLinearMap
        - 1)) :
    ∃ U : TopologicalSpace.Opens (Fin 17 → ℂ), (0 : Fin 17 → ℂ) ∈ U := by
  obtain ⟨U, h0, -⟩ := slit_schmid_frames_of_nilpotent P hT
  exact ⟨U, h0⟩

/-- Reading the wrapper: the action of `slit_eigen_inputs` complexifies at the reference fibre to
the diagonal operator. -/
example (P : G34SlitComparisonPin) :
    ∃ A : ∀ b, Module.End ℚ ((SlitD).variation.L.fiber b),
      (A bRef).baseChange ℂ = marked_diagonal_operator SlitD := by
  obtain ⟨A, -, -, hA, -⟩ := slit_eigen_inputs P
  exact ⟨A, hA⟩

/-- Reading the wrapper: the eigen frames of `slit_eigen_frames_of_nilpotent` are independent at
the origin. -/
example (P : G34SlitComparisonPin)
    (hT : ∀ j : Fin 17,
      IsNilpotent ((boundary_monodromy (SlitD).variation (fun _ ↦ (SlitD).reference) j).toLinearMap
        - 1)) :
    ∃ τ : Fin 4 → (Fin 17 → ℂ) → (SlitD).variation.L.cFiber bRef,
      LinearIndependent ℂ (fun i ↦ τ i 0) := by
  obtain ⟨W, -, h0W, -, σ, -, -, -, τ, -, hτW, -⟩ := slit_eigen_frames_of_nilpotent P hT
  exact ⟨τ, (hτW 0 h0W).1⟩

#print axioms slit_schmid_frames_of_nilpotent
#print axioms slit_eigen_inputs
#print axioms slit_eigen_frames_of_nilpotent

end HodgeLean.Papers.G34.G34ActualSlitFramesAnyPin
