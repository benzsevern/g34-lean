module

public import HodgeLean.Foundations.Program.G32Native.EulerModel.NormalKernelGlobalEuler

@[expose] public section

/-! # Signed Euler on the retained projective component

The comparison input is the supported self-restriction output of U12.
The coordinate hyperplane and the projective identification remain fixed.
-/

noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open HodgeLean.Adapters HodgeLean.RealDefs
open HodgeLean.Foundations.Program.G32Native.EulerModel

namespace HodgeLean.Foundations.Program.G32Native

/-- Specialize the global normalized kernel calculation to the supplied immersion.
The comparison retains the actual global Thom class, with no scalar factor. -/
theorem canonicalSignedEuler
    {Q W₀ : Over (Spec ↧ℂ)}
    [IsIntegral Q.left] [Smooth Q.hom] [IsProjective Q.hom]
    (k : ℕ) (hk : 0 < k)
    (eQ : Q ≅ Over.mk (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ)))
    [IsIntegral (s2c_subscheme Q
      ((s2e_s2b_intersectionIdeal k (Finset.univ.erase 0)).comap eQ.hom.left)).left]
    (ι : Q ⟶ W₀)
    (c : s2e_supportedClass W₀ (s2e_componentCycle ι ℚ) k)
    (hcomparison : s2e_normalEuler ι k c =
      s2e_classToAbsolute Q (s2e_componentCycle (s2c_subschemeι Q
        ((s2e_s2b_intersectionIdeal k (Finset.univ.erase 0)).comap eQ.hom.left)) ℚ) k
        (relativeCohomologyMap ℚ (2 * k) (normalComponentPointPairIso k eQ).inv
          (relativeCohomologyMap ℚ (2 * k) (projectiveNormalSectionPairMap k)
            (normalKernelGlobalThomClass k))))
    [IsIntegral (s2c_subscheme Q ((s2e_hyperplaneIdeal k).comap eQ.hom.left)).left]
    (cH : s2e_supportedClass Q (s2e_componentCycle
      (s2c_subschemeι Q ((s2e_hyperplaneIdeal k).comap eQ.hom.left)) ℚ) 1)
    (hcH : a3b4_IsCycleClass Q.hom _ 1 cH) :
    s2e_normalEuler ι k c = (-1 : ℚ) ^ k •
      s2e_hyperplanePower (TopCat.of (ComplexPoint Q))
        (s2e_classToAbsolute Q (s2e_componentCycle
          (s2c_subschemeι Q ((s2e_hyperplaneIdeal k).comap eQ.hom.left)) ℚ) 1 cH) k := by
  rw [hcomparison]
  exact normalKernelGlobalThomClass_hyperplane_sign Q k hk eQ cH hcH

#print axioms canonicalSignedEuler

end HodgeLean.Foundations.Program.G32Native
