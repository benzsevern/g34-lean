module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cLocusDefs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cLocusReduction

/-! # Local projection inputs for the U4c-2 coincidence argument
The inputs concern the actual Hodge planes in the two markings.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Adapters HodgeLean.Foundations.Program HodgeLean.Foundations.Analytic
open scoped TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4cProjection

open G34PaperModuliU4cLocus G34PaperModuliU4cLocusReduction

local notation "G34BaseModel" => (Fin (4 ^ 2) → ℂ)
local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)

/-- The fixed G34 planes have local holomorphic projections in the
`TopBetti.ingredients.compare` marking.
Source: G34 v1.5 §2.1 (checked against source), and the balanced graph frame
`weil_period_frame_holomorphicOn`. -/
def fixedHodgePlane_hasLocalProjections_target : Prop :=
  ∀ {n : ℕ} (c : (ℂ ⊗[ℚ] HQ ((F).univ origin).X 1) ≃ₗ[ℂ] (Fin n → ℂ)),
    HasLocalProjections (E := G34BaseModel) (fun m : B ↦ (fixedHodgePlane m).map c.toLinearMap)

/-- The relative fibre planes have local holomorphic projections in the
cohomology trivialization induced by the given total-space homeomorphism.
Source: Griffiths, *Periods of Integrals on Algebraic Manifolds II* (1968), §1(a), Thm. 1.1
and §1(b), Thm. 1.27(i) (checked against source). -/
def relativeHodgePlane_hasLocalProjections_target : Prop :=
  ∀ (M : Over (Spec (CommRingCat.of ℂ))) [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [IsSeparated M.hom]
    (relativeA : RelativeAbelianScheme M.left) (q : B → ComplexPoint M),
    an_IsHom (an_manifoldSpace G34BaseModel B) (f4_analytification M) q →
    ∀ (baseIso : (b1_complexFiber relativeA (q origin)).total ≅ ((F).univ origin).X)
      (φ : ∀ m, ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
        ComplexPoint (b1_complexFiber relativeA (q m)).total),
      φ origin = Homeomorph.refl _ →
      (∃ Φ : B × ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
          {x : B × ComplexPoint (Over.mk (relativeA.total.hom ≫ M.hom)) //
            Point.map (G34PDBridge.totalProj M relativeA) x.2 = q x.1},
        ∀ m y, (Φ (m, y)).1 = (m, G34PDBridge.fibreIncl M relativeA (q m) (φ m y))) →
      ∀ (hP : ∀ m, IsProjective (b1_complexFiber relativeA (q m)).total.hom)
        {n : ℕ} (c : (ℂ ⊗[ℚ] HQ ((F).univ origin).X 1) ≃ₗ[ℂ] (Fin n → ℂ)),
        HasLocalProjections (E := G34BaseModel)
          (fun m : B ↦ (relativeHodgePlane M relativeA q baseIso φ m (hP m)).map c.toLinearMap)

#print axioms fixedHodgePlane_hasLocalProjections_target
#print axioms relativeHodgePlane_hasLocalProjections_target

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4cProjection
