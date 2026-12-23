module

public import HodgeLean.Foundations.Library.Families.RelativeDegreeOneFramesDefs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cProjectionDefs
import HodgeLean.Adapters.DegreeOneLattice
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cFrameProjection
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cLocusLattice

/-! # The U4c relative projection from the transported frame theorem
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open HodgeLean.Adapters HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs
open HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.Library.Families.RelativeDegreeOneFrames
open scoped TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4cRelativeProjection

open G34PaperModuliU4cLocus G34PaperModuliU4cFrameProjection G34PaperModuliU4cProjection

local notation "B" => wtr_Domain 4
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)

private theorem transported_plane_rank {M X : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme M.left)
    (σ : ComplexPoint M) (hP : IsProjective (b1_complexFiber A σ).total.hom)
    (φ : ComplexPoint X ≃ₜ ComplexPoint (b1_complexFiber A σ).total)
    {n : ℕ} (c : (ℂ ⊗[ℚ] HQ X 1) ≃ₗ[ℂ] (Fin n → ℂ)) :
    n = Module.finrank ℂ (transportedDegreeOneHodgePlane A σ hP φ) +
      Module.finrank ℂ (transportedDegreeOneHodgePlane A σ hP φ) := by
  let Y := (b1_complexFiber A σ).total
  let : IsProjective Y.hom := hP
  let : IsIntegral Y.left := b1_baseChange_isIntegral_of_field A σ.left
  let e : (ℂ ⊗[ℚ] HQ Y 1) ≃ₗ[ℂ] (ℂ ⊗[ℚ] HQ X 1) :=
    (G34PaperModuliU4cLocusLattice.pullbackHomeomorph φ).baseChange ℚ ℂ _ _
  have hplane : transportedDegreeOneHodgePlane A σ hP φ =
      (complexHolomorphicH1 Y).map e.toLinearMap := rfl
  have hr := (e.trans c).finrank_eq
  rw [Module.finrank_fin_fun, Module.finrank_baseChange,
    Module.finrank_eq_card_basis (abelianH1Basis Y), Fintype.card_fin] at hr
  rw [hplane, LinearEquiv.finrank_map_eq, (spec_complexH1_dimension Y).1, ← hr, two_mul]

set_option maxHeartbeats 400000 in
/-- The relative frame theorem gives the projections in the exact G34 marking.
Source: Griffiths, *Periods of Integrals on Algebraic Manifolds II* (1968), §1(a), Thm. 1.1
(checked against source), and `localProjections_of_holomorphicFamily`. -/
theorem relativeHodgePlane_hasLocalProjections_of_frames
    (frames : relTorus_degreeOne_hasLocalFrames_target) :
    relativeHodgePlane_hasLocalProjections_target := by
  intro M _ _ _ A q hq baseIso φ _ hΦ hP n c
  let X : Over (Spec ↧ℂ) := (boundary_g34_universalFamily.univ origin).X
  let e := (Point.isoMapHomeomorph baseIso).symm
  let ψ : ∀ b : B, ComplexPoint X ≃ₜ ComplexPoint (b1_complexFiber A (q b)).total :=
    fun b ↦ e.trans (φ b)
  obtain ⟨Φ, hΦ⟩ := hΦ
  let Ψ := ((Homeomorph.refl B).prodCongr e).trans Φ
  have hΨ (b : B) (y : ComplexPoint X) :
      (Ψ (b, y)).1 = (b, relTorus_fibreIncl M A (q b) (ψ b y)) := hΦ b (e y)
  let : Module.Finite ℚ (HQ X 1) := Module.Finite.of_basis (abelianH1Basis X)
  have hframes := frames M A q hq X ψ ⟨Ψ, hΨ⟩ hP
  exact localProjections_of_holomorphicFamily c
    (fun b ↦ transportedDegreeOneHodgePlane A (q b) (hP b) (ψ b))
    (fun b ↦ transported_plane_rank A (q b) (hP b) (ψ b) c) hframes

#print axioms relativeHodgePlane_hasLocalProjections_of_frames

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4cRelativeProjection
