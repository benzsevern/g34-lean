module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4acDefs
public import HodgeLean.Foundations.AnalyticSubset
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cHodgePlanes

/-! # A2-W U4c-2: the locus of a single marked pullback

Fix an identification of the source fibre at the origin. A rational endomorphism of
the first cohomology of the reference fibre then records the pullback of its marked
classes at any point. The analytic input is closed analyticity of the realization
locus for each fixed endomorphism, obtained from the plane coincidence and pointwise realization.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Adapters HodgeLean.Foundations.Program HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.Library.Hilbert.FlatFamilyFibreClassProps (homeoHom)
open scoped TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4cLocus

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)

/-- Pullback of degree-one marked classes at `m` to the origin in the fixed identification `baseIso`.
The markings at `m` and the origin identify the domains of all these rational linear maps.
Source: `TopBetti.ingredients_periods` and `CupProductOfNatural.sheafPullbackLinear`. -/
def transportedMarking (M : Over (Spec (CommRingCat.of ℂ)))
    (relativeA : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (baseIso : (b1_complexFiber relativeA (q origin)).total ≅ ((F).univ origin).X)
    (φ : ∀ m, ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
      ComplexPoint (b1_complexFiber relativeA (q m)).total)
    (m : B) (fibreIso : (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X) :
    (HQ ((F).univ origin).X 1) →ₗ[ℚ] (HQ ((F).univ origin).X 1) :=
  (CupProductOfNatural.sheafPullbackLinear
      (homeoHom (((Point.isoMapHomeomorph baseIso).symm.trans (φ m)).trans
        (Point.isoMapHomeomorph fibreIso))) 1).comp
    (((TopBetti.ingredients.compare origin).symm.trans (TopBetti.ingredients.compare m)).toLinearMap)

/-- The set of points admitting a fibre isomorphism with the specified transported marking. -/
def reMarkingLocus (M : Over (Spec (CommRingCat.of ℂ)))
    (relativeA : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (baseIso : (b1_complexFiber relativeA (q origin)).total ≅ ((F).univ origin).X)
    (φ : ∀ m, ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
      ComplexPoint (b1_complexFiber relativeA (q m)).total)
    (a : (HQ ((F).univ origin).X 1) →ₗ[ℚ] (HQ ((F).univ origin).X 1)) : Set B :=
  {m | ∃ fibreIso : (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X,
    transportedMarking M relativeA q baseIso φ m fibreIso = a}

/-- The integral lattice in the rational first cohomology of the G34 origin.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1 (checked against source);
`abelianPeriodEquiv`. -/
def IsIntegralMarkingClass (v : (HQ ((F).univ origin).X 1)) : Prop :=
  ∀ l : abelianPeriodLattice ((F).univ origin).X,
    ∃ z : ℤ, abelianPeriodEquiv ((F).univ origin).X v l = (z : ℚ)

/-- Holomorphic Hodge planes in the normalized transport, in the form used by U4c-2:
after applying an invertible fixed map, their coincidence with the fixed G34 planes is
closed analytic. Locally at a coincidence point this is equality of two holomorphic
Grassmannian graph charts.
Source: Griffiths, *Periods of Integrals on Algebraic Manifolds II*, Amer. J. Math. 90 (1968), §1(a),
Thm. 1.1 and §1(b), Thm. 1.27(i) (checked against source). -/
def transportedHodgePlaneCoincidence_isClosedAnalytic_target : Prop :=
  ∀ (M : Over (Spec (CommRingCat.of ℂ))) [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [IsSeparated M.hom]
    (relativeA : RelativeAbelianScheme M.left) (q : B → ComplexPoint M),
    an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B) (f4_analytification M) q →
    ∀ (baseIso : (b1_complexFiber relativeA (q origin)).total ≅ ((F).univ origin).X)
      (φ : ∀ m, ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
        ComplexPoint (b1_complexFiber relativeA (q m)).total),
      φ origin = Homeomorph.refl _ →
      (∃ Φ : B × ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
          {x : B × ComplexPoint (Over.mk (relativeA.total.hom ≫ M.hom)) //
            Point.map (G34PDBridge.totalProj M relativeA) x.2 = q x.1},
        ∀ m y, (Φ (m, y)).1 = (m, G34PDBridge.fibreIncl M relativeA (q m) (φ m y))) →
      ∀ (hP : ∀ m, IsProjective (b1_complexFiber relativeA (q m)).total.hom)
        (a : (HQ ((F).univ origin).X 1) →ₗ[ℚ] (HQ ((F).univ origin).X 1)), Function.Bijective a →
        IsClosedAnalytic (Fin (4 ^ 2) → ℂ)
          {m | (fixedHodgePlane m).map (a.baseChange ℂ) = relativeHodgePlane M relativeA q baseIso φ m (hP m)}

/-- Pointwise realization of lattice and Hodge isomorphisms over `ℂ` in the normalized
transport. The fixed integral lattice is compared through `baseIso` on the source and
the fixed G34 lattice marking on the target. A scheme isomorphism has this action exactly
when the rational pullback is invertible, preserves the integral lattice in both directions,
and identifies the holomorphic planes.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Prop. 1.2.1 and
App. A, Cor. A.4 (checked against source); `Realization.algebraize_integral`. -/
def transportedLatticeHodgeIso_iff_target : Prop :=
  ∀ (M : Over (Spec (CommRingCat.of ℂ))) (relativeA : RelativeAbelianScheme M.left)
    (q : B → ComplexPoint M)
    (baseIso : (b1_complexFiber relativeA (q origin)).total ≅ ((F).univ origin).X)
    (φ : ∀ m, ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
      ComplexPoint (b1_complexFiber relativeA (q m)).total),
    φ origin = Homeomorph.refl _ →
    (∃ Φ : B × ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
        {x : B × ComplexPoint (Over.mk (relativeA.total.hom ≫ M.hom)) //
          Point.map (G34PDBridge.totalProj M relativeA) x.2 = q x.1},
      ∀ m y, (Φ (m, y)).1 = (m, G34PDBridge.fibreIncl M relativeA (q m) (φ m y))) →
    ∀ (m : B) (hP : IsProjective (b1_complexFiber relativeA (q m)).total.hom)
      (a : (HQ ((F).univ origin).X 1) →ₗ[ℚ] (HQ ((F).univ origin).X 1)),
      m ∈ reMarkingLocus M relativeA q baseIso φ a ↔
        Function.Bijective a ∧ (∀ v, IsIntegralMarkingClass v ↔ IsIntegralMarkingClass (a v)) ∧
          (fixedHodgePlane m).map (a.baseChange ℂ) = relativeHodgePlane M relativeA q baseIso φ m hP

#print axioms transportedMarking
#print axioms reMarkingLocus
#print axioms IsIntegralMarkingClass
#print axioms transportedHodgePlaneCoincidence_isClosedAnalytic_target
#print axioms transportedLatticeHodgeIso_iff_target

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4cLocus
