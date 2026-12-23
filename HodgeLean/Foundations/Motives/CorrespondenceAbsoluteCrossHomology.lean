module

public import HodgeLean.Foundations.Motives.CorrespondenceAbsoluteCrossChain
public import HodgeLean.Foundations.Port.AlgebraicTopology.Singular.Cap.Relative

@[expose] public section

/-! # Actual absolute cross products on the original homology groups
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Actual cross chains form a morphism of the original positive-degree
singular homology short complexes.
Source: Hatcher, Algebraic Topology, §3.2, cross products. -/
def absoluteCrossShortComplexPositive (X Y : TopCat.{0}) (d q : ℕ)
    (hd : Even d) (hpos : 0 < d) (c : (rationalChains X).X d)
    (hc : ((rationalChains X).d d (d - 1)).hom c = 0) :
    (rationalChains Y).sc (q + 1) ⟶
      (rationalChains (TopCat.of (X × Y))).sc (d + (q + 1)) :=
  let K := rationalChains Y
  let L := rationalChains (TopCat.of (X × Y))
  let f : K.sc' ((q + 1) + 1) (q + 1) q ⟶
      L.sc' (d + ((q + 1) + 1)) (d + (q + 1)) (d + q) :=
    { τ₁ := ModuleCat.ofHom (absoluteCrossChainFixedLeft X Y d ((q + 1) + 1) c)
      τ₂ := ModuleCat.ofHom (absoluteCrossChainFixedLeft X Y d (q + 1) c)
      τ₃ := ModuleCat.ofHom (absoluteCrossChainFixedLeft X Y d q c)
      comm₁₂ := ModuleCat.hom_ext (absoluteCrossChainFixedLeft_boundary X Y d (q + 1) hd hpos c hc)
      comm₂₃ := ModuleCat.hom_ext (absoluteCrossChainFixedLeft_boundary X Y d q hd hpos c hc) }
  (K.isoSc' ((q + 1) + 1) (q + 1) q
      (by rw [ChainComplex.prev]) (ChainComplex.next_nat_succ q)).hom ≫ f ≫
    (L.isoSc' (d + ((q + 1) + 1)) (d + (q + 1)) (d + q)
      (by rw [ChainComplex.prev]; omega)
      (by rw [show d + (q + 1) = (d + q) + 1 by omega,
        ChainComplex.next_nat_succ])).inv

/-- The actual absolute homology comparison retains its original middle cross map.
Source: Hatcher, Algebraic Topology, §3.2, cross products. -/
theorem absoluteCrossShortComplexPositive_τ₂ (X Y : TopCat.{0}) (d q : ℕ)
    (hd : Even d) (hpos : 0 < d) (c : (rationalChains X).X d)
    (hc : ((rationalChains X).d d (d - 1)).hom c = 0) :
    (absoluteCrossShortComplexPositive X Y d q hd hpos c hc).τ₂ =
      ModuleCat.ofHom (absoluteCrossChainFixedLeft X Y d (q + 1) c) := by
  simp [absoluteCrossShortComplexPositive] <;> cat_disch

/-- Cross an original positive-degree singular homology class with an actual
positive even-degree cycle.
Source: Hatcher, Algebraic Topology, §3.2, cross products. -/
def absoluteCrossHomologyPositive (X Y : TopCat.{0}) (d q : ℕ)
    (hd : Even d) (hpos : 0 < d) (c : (rationalChains X).X d)
    (hc : ((rationalChains X).d d (d - 1)).hom c = 0) :
    Homology ℚ Y (q + 1) →ₗ[ℚ] Homology ℚ (TopCat.of (X × Y)) (d + (q + 1)) :=
  (ShortComplex.homologyMap (absoluteCrossShortComplexPositive X Y d q hd hpos c hc)).hom

end HodgeLean.Foundations.Motives
