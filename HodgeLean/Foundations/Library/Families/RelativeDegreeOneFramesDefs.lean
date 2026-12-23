module

public import HodgeLean.Adapters.DegreeOneLatticeDefs
public import HodgeLean.Foundations.Analytic.Analytification
public import HodgeLean.Foundations.CupProductOfNatural
public import HodgeLean.Foundations.Library.Families.RelativeTorusTrivializationDefs
public import HodgeLean.Foundations.Program.RelativeAbelianSchemeAPI
public import HodgeLean.Foundations.Program.VariationHodgeDefs

/-! # The relative degree-one Hodge filtration in a product marking
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Manifold
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.Program
open scoped ContDiff TensorProduct

namespace HodgeLean.Foundations.Library.Families.RelativeDegreeOneFrames

/-- The holomorphic degree-one plane of the actual fibre, pulled back to the reference space.
Source: Griffiths, *Periods of Integrals on Algebraic Manifolds II* (1968), §1(a), Thm. 1.1
(checked against source), and the lattice description `complexHolomorphicH1`. -/
def transportedDegreeOneHodgePlane {M X : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme M.left)
    (σ : ComplexPoint M) (hP : IsProjective (b1_complexFiber A σ).total.hom)
    (φ : ComplexPoint X ≃ₜ ComplexPoint (b1_complexFiber A σ).total) :
    Submodule ℂ (ℂ ⊗[ℚ] HQ X 1) :=
  have : IsProjective (b1_complexFiber A σ).total.hom := hP
  have : IsIntegral (b1_complexFiber A σ).total.left := b1_baseChange_isIntegral_of_field A σ.left
  (complexHolomorphicH1 (b1_complexFiber A σ).total).map
    ((CupProductOfNatural.sheafPullbackLinear (TopCat.ofHom ⟨φ, φ.continuous⟩) 1).baseChange ℂ)

example {M X : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme M.left)
    (σ : ComplexPoint M) (hP : IsProjective (b1_complexFiber A σ).total.hom)
    (φ : ComplexPoint X ≃ₜ ComplexPoint (b1_complexFiber A σ).total) :
    (0 : ℂ ⊗[ℚ] HQ X 1) ∈ transportedDegreeOneHodgePlane A σ hP φ :=
  Submodule.zero_mem _

/-- The weight-one variation statement in the marking induced by a continuous product
trivialization of the holomorphic pullback.
Source: Griffiths, *Periods of Integrals on Algebraic Manifolds II* (1968), §1(a), Thm. 1.1
(checked against source). -/
def relTorus_degreeOne_hasLocalFrames_target : Prop :=
  ∀ {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace B] [ChartedSpace E B] [T2Space B] [SecondCountableTopology B]
    [IsManifold 𝓘(ℂ, E) ω B]
    (M : Over (Spec ↧ℂ)) [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [IsSeparated M.hom]
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M),
    an_IsHom (an_manifoldSpace E B) (f4_analytification M) q →
    ∀ (X : Over (Spec ↧ℂ)) [Module.Finite ℚ (HQ X 1)]
      (φ : ∀ b, ComplexPoint X ≃ₜ ComplexPoint (b1_complexFiber A (q b)).total),
      (∃ Φ : B × ComplexPoint X ≃ₜ
          {x : B × ComplexPoint (Over.mk (A.total.hom ≫ M.hom)) //
            Point.map (relTorus_totalProj M A) x.2 = q x.1},
        ∀ b y, (Φ (b, y)).1 = (b, relTorus_fibreIncl M A (q b) (φ b y))) →
      ∀ (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom),
        d1_IsHolomorphicFamilyOn E (fun b ↦ transportedDegreeOneHodgePlane A (q b) (hP b) (φ b))
          Set.univ

#print axioms transportedDegreeOneHodgePlane
#print axioms relTorus_degreeOne_hasLocalFrames_target

end HodgeLean.Foundations.Library.Families.RelativeDegreeOneFrames
