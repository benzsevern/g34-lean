module

public import HodgeLean.Foundations.Program.G32Native.CanonicalSignedEuler
public import HodgeLean.Foundations.Program.G32Native.EulerModel.CoordinateClasses
public import HodgeLean.Foundations.Program.G32Native.CanonicalAbelGeometry

@[expose] public section

/-! # Part-free signed Euler row on the zero-pair component

The Part-free form of G32's `canonicalSignedEuler_selected`: the G32 wrapper read only the
dimension `P.k` of its part, so here the dimension `k` and `0 < k` are taken directly. The
supported self-restriction comparison stays an explicit hypothesis.
-/

noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open HodgeLean.Adapters HodgeLean.RealDefs
open HodgeLean.Foundations.Program.G32Native
open HodgeLean.Foundations.Program.G32Native.EulerModel

namespace HodgeLean.Foundations.Program.SupplierTower

/-- **Signed normal Euler row from the comparison (Part-free).** For a component `ι : Q → W₀` with
`Q ≅ P^k`, `0 < k`, and a supported class `c` whose normal Euler class agrees with the transported
global Thom class of the model normal bundle, the hyperplane section of `Q` is integral with a cycle
class `cH`, and the normal Euler class of `c` is `(-1)^k h^k`. Source: Schoen, Compositio Math. 65
(1988), §2, Lemma 2.6 (citation not checked against the text); G32 v1.0.1 step 13
(`canonicalSignedEuler_selected`,
`fa98d59498^:HodgeLean/Foundations/Program/G32Native/CanonicalSignedEuler.lean:53`). -/
theorem supplierTowerZero_signed_of_comparison
    (k : ℕ) (hk : 0 < k)
    {Q W₀ : Over (Spec ↧ℂ)}
    [IsIntegral W₀.left] [IsProjective W₀.hom]
    [IsIntegral Q.left] [Smooth Q.hom] [IsProjective Q.hom]
    (eQ : Q ≅ Over.mk (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ)))
    (ι : Q ⟶ W₀)
    (c : s2e_supportedClass W₀ (s2e_componentCycle ι ℚ) k)
    (_hc : a3b4_IsCycleClass W₀.hom (s2e_componentCycle ι ℚ) k c)
    (hcomparison : ∀ (hpt : IsIntegral (s2c_subscheme Q
      ((s2e_s2b_intersectionIdeal k (Finset.univ.erase 0)).comap eQ.hom.left)).left),
      letI := hpt
      s2e_normalEuler ι k c =
      s2e_classToAbsolute Q (s2e_componentCycle (s2c_subschemeι Q
        ((s2e_s2b_intersectionIdeal k (Finset.univ.erase 0)).comap eQ.hom.left)) ℚ) k
        (relativeCohomologyMap ℚ (2 * k) (normalComponentPointPairIso k eQ).inv
          (relativeCohomologyMap ℚ (2 * k) (projectiveNormalSectionPairMap k)
            (normalKernelGlobalThomClass k)))) :
    ∃ hH : IsIntegral (s2c_subscheme Q ((s2e_hyperplaneIdeal k).comap eQ.hom.left)).left,
      letI := hH
      ∃ cH : s2e_supportedClass Q
        (s2e_componentCycle (s2c_subschemeι Q ((s2e_hyperplaneIdeal k).comap eQ.hom.left)) ℚ) 1,
        a3b4_IsCycleClass Q.hom
          (s2e_componentCycle (s2c_subschemeι Q ((s2e_hyperplaneIdeal k).comap eQ.hom.left)) ℚ)
          1 cH ∧
        s2e_normalEuler ι k c = (-1 : ℚ) ^ k •
          s2e_hyperplanePower (TopCat.of (ComplexPoint Q))
            (s2e_classToAbsolute Q (s2e_componentCycle (s2c_subschemeι Q
              ((s2e_hyperplaneIdeal k).comap eQ.hom.left)) ℚ) 1 cH) k := by
  have hcoord := coordinate_intersection_class Q k eQ (Finset.univ.erase 0) (by simp)
  obtain ⟨hpt, _, _, _⟩ := hcoord
  letI := hpt
  have hhyp := hyperplane_class Q k hk eQ
  obtain ⟨hH, cH, hcH⟩ := hhyp
  letI := hH
  exact ⟨hH, cH, hcH, canonicalSignedEuler k hk eQ ι c (hcomparison hpt) cH hcH⟩

#print axioms supplierTowerZero_signed_of_comparison

/- Contract check: the row applies at the component of any canonical Abel geometry
(`G32Native.CanonicalAbelGeometry`, the target type of the zero-geometry conversion). -/
example (G : CanonicalAbelGeometry) [IsIntegral G.W.left] [IsProjective G.W.hom]
    [IsIntegral G.Q.left] [IsProjective G.Q.hom]
    (hk : 0 < G.k)
    (c : s2e_supportedClass G.W (s2e_componentCycle G.ι ℚ) G.k)
    (hc : a3b4_IsCycleClass G.W.hom (s2e_componentCycle G.ι ℚ) G.k c)
    (hcomparison : ∀ (hpt : IsIntegral (s2c_subscheme G.Q
      ((s2e_s2b_intersectionIdeal G.k (Finset.univ.erase 0)).comap G.eQ.hom.left)).left),
      letI := hpt
      s2e_normalEuler G.ι G.k c =
      s2e_classToAbsolute G.Q (s2e_componentCycle (s2c_subschemeι G.Q
        ((s2e_s2b_intersectionIdeal G.k (Finset.univ.erase 0)).comap G.eQ.hom.left)) ℚ) G.k
        (relativeCohomologyMap ℚ (2 * G.k) (normalComponentPointPairIso G.k G.eQ).inv
          (relativeCohomologyMap ℚ (2 * G.k) (projectiveNormalSectionPairMap G.k)
            (normalKernelGlobalThomClass G.k)))) :
    ∃ hH : IsIntegral (s2c_subscheme G.Q ((s2e_hyperplaneIdeal G.k).comap G.eQ.hom.left)).left,
      letI := hH
      ∃ cH : s2e_supportedClass G.Q (s2e_componentCycle
          (s2c_subschemeι G.Q ((s2e_hyperplaneIdeal G.k).comap G.eQ.hom.left)) ℚ) 1,
        a3b4_IsCycleClass G.Q.hom (s2e_componentCycle
          (s2c_subschemeι G.Q ((s2e_hyperplaneIdeal G.k).comap G.eQ.hom.left)) ℚ) 1 cH ∧
        s2e_normalEuler G.ι G.k c = (-1 : ℚ) ^ G.k •
          s2e_hyperplanePower (TopCat.of (ComplexPoint G.Q))
            (s2e_classToAbsolute G.Q (s2e_componentCycle (s2c_subschemeι G.Q
              ((s2e_hyperplaneIdeal G.k).comap G.eQ.hom.left)) ℚ) 1 cH) G.k := by
  haveI : Smooth G.Q.hom := SmoothOfRelativeDimension.smooth G.k G.Q.hom
  exact supplierTowerZero_signed_of_comparison G.k hk G.eQ G.ι c hc hcomparison

end HodgeLean.Foundations.Program.SupplierTower
