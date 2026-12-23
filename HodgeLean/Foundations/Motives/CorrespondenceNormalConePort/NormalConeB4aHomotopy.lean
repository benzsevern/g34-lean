module

public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.RelativeHomotopyInvariance
public import HodgeConjecture.Lemmas.Algebra.Homology.LinearDual

@[expose] public section

/-! # Normal-cone specialization helpers
-/

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory AlgebraicTopology.Singular

theorem a3b4a_relativeCohomologyMap_congr_homotopy
    {X Y : TopPair.{0}} {f g : X ⟶ Y} (H : TopPair.Homotopy f g) (n : ℕ) :
    relativeCohomologyMap ℚ n f = relativeCohomologyMap ℚ n g := by
  unfold relativeCohomologyMap relativeCochainComplexMap
  rw [(HomologicalComplex.linearDualHomotopy
    (TopPair.Homotopy.relativeChainHomotopy (R := ℚ) H)).homologyMap_eq n]

end HodgeLean.Adapters
