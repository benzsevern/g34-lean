module

public import HodgeLean.Foundations.Motives.CorrespondenceFiniteFlatCanonicalContribution
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

@[expose] public section

/-! # Actual finite fibre stalk lengths at closed target points
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The literal inverse-image subscheme of a closed point under a finite map
is Artinian, retaining its unreduced scheme structure.
Source: Hartshorne, Algebraic Geometry, II.3; Mathlib, Scheme.Hom.isDiscrete_preimage_singleton. -/
theorem finite_inverseIdeal_isArtinian {X Y : Scheme} [IsNoetherian X]
    [IsNoetherian Y] (f : X ⟶ Y) [IsFinite f] (y : Y) (hy : IsClosed {y}) :
    IsArtinianScheme (ccm3_inverseIdeal f y).subscheme := by
  let J := ccm3_inverseIdeal f y
  have hs : (J.support : Set X) = f ⁻¹' {y} := by
    dsimp only [J]
    rw [ccm3_inverseIdeal, Scheme.IdealSheafData.support_comap]
    change f ⁻¹' (ccm3_primeIdeal Y y).support = _
    rw [ccm3_primeIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    change f ⁻¹' closure ({y} : Set Y) = _
    rw [hy.closure_eq]
  have hd : _root_.IsDiscrete (Set.range J.subschemeι) := by
    rw [J.range_subschemeι, hs]
    exact f.isDiscrete_preimage_singleton y
  have hp := hd.preimage J.subschemeι.continuous.continuousOn
    J.subschemeι.isClosedEmbedding.injective
  have he : J.subschemeι ⁻¹' Set.range J.subschemeι = Set.univ := by
    ext z
    simp only [Set.mem_preimage, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨z, rfl⟩
  rw [he, isDiscrete_univ_iff] at hp
  letI : DiscreteTopology J.subscheme := hp
  apply IsArtinianScheme.iff_isNoetherian_and_discreteTopology.mpr
  exact ⟨inferInstance, inferInstance⟩

/-- Every original fibre stalk length of a finite map at a closed target
point is finite, without a component-genericity premise.
Source: Hartshorne, Algebraic Geometry, II.3; Atiyah--Macdonald, Theorem 8.5. -/
theorem finite_inverseIdeal_genericLength_lt_top {X Y : Scheme} [IsNoetherian X]
    [IsNoetherian Y] (f : X ⟶ Y) [IsFinite f] (y : Y) (hy : IsClosed {y})
    (v : (ccm3_inverseIdeal f y).subscheme) :
    ccm3_genericLength f y v < ⊤ := by
  letI := finite_inverseIdeal_isArtinian f y hy
  have hv : Order.coheight v = 0 := by
    apply Order.coheight_eq_zero.mpr
    intro z hz
    have he : z = v := specializes_iff_eq.mp hz
    subst z
    exact le_rfl
  letI : Ring.KrullDimLE 0 ((ccm3_inverseIdeal f y).subscheme.presheaf.stalk v) :=
    krullDimLE_of_coheight_le hv.le
  letI : IsArtinianRing ((ccm3_inverseIdeal f y).subscheme.presheaf.stalk v) :=
    IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  unfold ccm3_genericLength
  exact lt_top_iff_ne_top.mpr Module.length_ne_top

#print axioms finite_inverseIdeal_genericLength_lt_top
#print axioms finite_inverseIdeal_isArtinian
end HodgeLean.Foundations.Motives
