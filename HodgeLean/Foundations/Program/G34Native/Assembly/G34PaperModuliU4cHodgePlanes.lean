module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliA2W
public import HodgeLean.Foundations.CupProductOfNatural
public import HodgeLean.Adapters.DegreeOneLatticeDefs
public import HodgeLean.Foundations.Program.RelativeAbelianSchemeAPI

/-! # The Hodge planes in the U4c lattice markings

Both the normalization condition and its geometric supplier use these planes.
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

/-- The Hodge plane of the relative fibre, pulled back through the normalized transport
and the fixed origin identification.
Source: Griffiths, *Periods of Integrals on Algebraic Manifolds II* (1968), §1(a), Thm. 1.1 (checked against source);
`complexHolomorphicH1` and `CupProductOfNatural.sheafPullbackLinear`. -/
def relativeHodgePlane (M : Over (Spec (CommRingCat.of ℂ)))
    (relativeA : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (baseIso : (b1_complexFiber relativeA (q origin)).total ≅ ((F).univ origin).X)
    (φ : ∀ m, ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
      ComplexPoint (b1_complexFiber relativeA (q m)).total)
    (m : B) (hP : IsProjective (b1_complexFiber relativeA (q m)).total.hom) :
    Submodule ℂ (ℂ ⊗[ℚ] (HQ ((F).univ origin).X 1)) :=
  have := hP
  have : IsIntegral (b1_complexFiber relativeA (q m)).total.left :=
    b1_baseChange_isIntegral_of_field relativeA (q m).left
  (complexHolomorphicH1 (b1_complexFiber relativeA (q m)).total).map
    ((CupProductOfNatural.sheafPullbackLinear
      (homeoHom ((Point.isoMapHomeomorph baseIso).symm.trans (φ m))) 1).baseChange ℂ)

/-- The Hodge plane of the G34 fibre in the fixed lattice marking, read on the origin cohomology.
Source: G34 v1.5 §2.1 subsec:moduli (checked against source); `TopBetti.ingredients_periods`;
Birkenhake–Lange (2004), Thm. 1.4.1 (checked against source). -/
def fixedHodgePlane (m : B) : Submodule ℂ (ℂ ⊗[ℚ] (HQ ((F).univ origin).X 1)) :=
  (complexHolomorphicH1 ((F).univ m).X).map
    ((((TopBetti.ingredients.compare m).symm.trans
      (TopBetti.ingredients.compare origin)).toLinearMap).baseChange ℂ)

#print axioms relativeHodgePlane
#print axioms fixedHodgePlane

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4cLocus
