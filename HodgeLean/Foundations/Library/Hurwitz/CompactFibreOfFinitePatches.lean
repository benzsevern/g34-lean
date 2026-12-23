module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hurwitz.CompactFibreOfFinitePatchesDefs
import HodgeLean.Foundations.Library.Hurwitz.CompactFibreOfFinitePatchesProofs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
Compactness from a compact regular region and finitely many compact chart images.
The G34 specialization uses closed half-disc images in the attached fibre.
These implications have
-/

public section

open Set Topology HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Library.Hurwitz

/-- A compact regular region and finitely many compact patches covering its complement
make the ambient space compact.
Source: Mathlib's `Set.Finite.isCompact_biUnion`, `IsCompact.union` and `isCompact_univ_iff`. -/
theorem compactSpace_of_finite_compact_patches {X : Type*} [TopologicalSpace X]
    (regular : Set X) (patches : Set (Set X))
    (hregular : IsCompact regular) (hfinite : patches.Finite)
    (hpatch : ∀ K ∈ patches, IsCompact K)
    (hcover : ∀ x ∉ regular, ∃ K ∈ patches, x ∈ K) :
    CompactSpace X :=
  compactSpace_of_finite_compact_patches_aux regular patches hregular hfinite hpatch hcover

-- The two patches overlap at 1. The regular point 3 lies outside both.
example :
    letI : TopologicalSpace (Fin 4) := ⊥
    let regular : Set (Fin 4) := {3}
    let first : Set (Fin 4) := {0, 1}
    let second : Set (Fin 4) := {1, 2}
    let patches : Set (Set (Fin 4)) := {first, second}
    (∀ x ∉ regular, ∃ K ∈ patches, x ∈ K) ∧ CompactSpace (Fin 4) := by
  dsimp only
  constructor
  · intro x hx
    fin_cases x
    · exact ⟨{0, 1}, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨{0, 1}, Or.inl rfl, Or.inr rfl⟩
    · exact ⟨{1, 2}, Or.inr rfl, Or.inr rfl⟩
    · exact (hx rfl).elim
  · infer_instance

end HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal.CompactFibreOfFinitePatches

open MarkedFullBaseGlobalSheet (referenceParameter)
open MarkedFullBaseChart (position)

/-- A finite family of canonical closed half-disc images and a compact regular region
give the compact target for the printed graph argument. Coverage is tested on quotient
points, including centres initially represented by patches with a different base parameter.
Source: `attachedFibreDisc`, compactness of closed balls in ℂ, and finite compact unions. -/
theorem compactFibre_compactSpace_of_canonical_patches (b : boundary_punctured 17)
    (hregular : IsCompact (regularRegion b))
    (hfinite : (canonicalPatches b).Finite)
    (hcover : ∀ y ∉ regularRegion b, ∃ K ∈ canonicalPatches b, y ∈ K) :
    CompactSpace (CompactFibre b) :=
  compactFibre_compactSpace_of_canonical_patches_aux b hregular hfinite hcover

-- Compute both reference base cases before using any fibre compactness theorem.
example :
    (OnePoint.infty : OnePoint ℂ) ∉ (⋃ j, branchWindow referenceParameter j) ∧
    (position referenceParameter 0 : OnePoint ℂ) ∈ ⋃ j, branchWindow referenceParameter j := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    obtain ⟨z, _, hz⟩ := hj
    exact OnePoint.coe_ne_infty z hz
  · exact mem_iUnion.mpr ⟨0, ⟨_, Metric.mem_ball_self (div_pos
      (MarkedFullBaseGlobalSheet.powered_positions_separated referenceParameter).1
      (by norm_num)), rfl⟩⟩

-- The nonzero boundary of the half-disc maps to the quarter-radius boundary.
example : ((1 / 2 : ℚ) ^ 2 = 1 / 4) ∧
    ((3 / 4 : ℚ) ^ 2 > 1 / 4) ∧ IsCompact (Metric.closedBall (0 : ℂ) (1 / 2)) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  exact isCompact_closedBall _ _

-- The general statement can also install the instance on the consumer's fibre.
example (b : boundary_punctured 17)
    (hregular : IsCompact (regularRegion b))
    (hfinite : (canonicalPatches b).Finite)
    (hpatch : ∀ K ∈ canonicalPatches b, IsCompact K)
    (hcover : ∀ y ∉ regularRegion b, ∃ K ∈ canonicalPatches b, y ∈ K) :
    CompactSpace (CompactFibre b) :=
  HodgeLean.Foundations.Library.Hurwitz.compactSpace_of_finite_compact_patches
    (regularRegion b) (canonicalPatches b) hregular hfinite hpatch hcover

-- Supplies the exact CompactSpace instance for the binder `b` of
-- `printed_compact_fibre_continuous_of_graph_aux`.
example (b : boundary_punctured 17)
    (hregular : IsCompact (regularRegion b))
    (hfinite : (canonicalPatches b).Finite)
    (hcover : ∀ y ∉ regularRegion b, ∃ K ∈ canonicalPatches b, y ∈ K) :
    IsCompact (Set.univ : Set (CompactFibre b)) := by
  letI := compactFibre_compactSpace_of_canonical_patches b hregular hfinite hcover
  exact isCompact_univ

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal.CompactFibreOfFinitePatches
