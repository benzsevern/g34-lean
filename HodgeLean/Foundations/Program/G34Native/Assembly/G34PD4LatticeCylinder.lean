module

public import HodgeLean.Foundations.CupProductOfNatural
public import HodgeLean.Foundations.Program.G34Native.Assembly.TopBettiProofs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PDBridgeDefs

/-! # PD4, second statement: the degree-`2 · 4` marking along a degree-one compatible map

`g34_latticeCylinder_hmark` proves `G34PDBridge.G34PD4LatticeCylinderMark`
(`Assembly/G34PDBridgeDefs.lean`), the binder `hPD4` of the P-d bridge
`G34PDBridge.g34_hCycleLocallyConstant_of_pd`: a continuous map `f : X_{m'}(ℂ) ⟶ X_m(ℂ)` that is
compatible in degree one with the fixed dual local system along `γ` is compatible with `mark8`
along `γ`.

Route: `mark8` followed by `topBettiCohomologyMark` is the inverse cup–wedge map followed by the
eighth exterior power of the inverse degree-one comparison (`mark8_cohomologyMark`, a cast
computation); constant-sheaf pullback commutes with the cup–wedge map
(`CupProductOfNatural.sheafPullback_cupWedgeMap`); and transport along `topBettiL` is the eighth
exterior power of transport of the fixed dual system (`TopBetti.topBetti_transport_all`). The
lattice homeomorphisms `Θ m` are not needed for this statement: it is stated for every degree-one
compatible `f`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Adapters HodgeLean.Foundations.Singular
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native.G34PD4LatticeCylinder

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "FixedDual" =>
  b2b_dualLocalSystem (b2_constLocalSystem B (weil_period_Lattice (Fin 4 ⊕ Fin 4)))

/-- A degree cast along `k = 4` read through a composite `C ≫ E ≫ g` and then `g⁻¹` is
`C ≫ E`. The two casts may use different proofs.
Source: `Eq.mpr` on a proof of `k = 4` with `k` a variable (`subst`); `HQ.castEquiv`. -/
theorem castDegree_symm_apply (X : Over (Spec ↧ℂ)) {U W Z : Type*}
    [AddCommGroup U] [Module ℚ U] [AddCommGroup W] [Module ℚ W] [AddCommGroup Z] [Module ℚ Z]
    {k : ℕ} (h : k = 4) (h' : 2 * 4 = 2 * k) (C : HQ X (2 * 4) ≃ₗ[ℚ] U) (E : U ≃ₗ[ℚ] W)
    (g : W ≃ₗ[ℚ] Z) (v : HQ X (2 * 4)) :
    g.symm (((HQ.castEquiv X h').trans
        (Eq.mpr (id (congrArg (fun a ↦ HQ X (2 * a) ≃ₗ[ℚ] Z) h)) (C.trans (E.trans g)))) v) =
      E (C v) := by
  subst h
  show g.symm (g (E (C (HQ.castEquiv X h' v)))) = E (C v)
  rw [LinearEquiv.symm_apply_apply]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
/-- `mark8` followed by `topBettiCohomologyMark` is the inverse cup–wedge map of the constructed
cup product followed by the eighth exterior power of the inverse chosen degree-one comparison.
Source: the definitions `mark8`, `topBettiMark`, `weilCupWedgeMarking`,
`topBettiCohomologyMark`; `castDegree_symm_apply`. -/
theorem mark8_cohomologyMark (m : B) (v : HQ ((F).univ m).X (2 * 4)) :
    topBettiCohomologyMark m (G34PDBridge.mark8 m v) =
      exteriorPowerEquiv (TopBetti.ingredients.compare m).symm (2 * 4)
        (((torusCohomology_cupProductOf ((F).univ m).X).cupWedgeEquiv (2 * 4)).symm v) := by
  unfold G34PDBridge.mark8 topBettiMark topBettiCohomologyMark weilCupWedgeMarking
  exact castDegree_symm_apply ((F).univ m).X (G34PDBridge.weilDegree_eq m) _ _ _
    (TopBetti.ingredients.e m) v

set_option maxHeartbeats 400000 in
/-- The exterior-power step: if `f` is compatible in degree one with the fixed dual local system
along `γ`, the eighth exterior powers of the two composites agree on every element.
Source: Mathlib `exteriorPower.map_comp`; the degree-one hypothesis. -/
theorem exteriorPower_transport_compare {m m' : B} (γ : Path.Homotopic.Quotient m m')
    (f : TopCat.of (ComplexPoint ((F).univ m').X) ⟶ TopCat.of (ComplexPoint ((F).univ m).X))
    (hf : ∀ x, topBettiDegreeOneMark m' (CupProductOfNatural.sheafPullbackLinear f 1 x) =
      (FixedDual).transport γ (topBettiDegreeOneMark m x))
    (w : ⋀[ℚ]^(2 * 4) (HQ ((F).univ m).X 1)) :
    exteriorPower.map (2 * 4) ((FixedDual).transport γ).toLinearMap
        (exteriorPower.map (2 * 4) (topBettiDegreeOneMark m).toLinearMap w) =
      exteriorPower.map (2 * 4) (topBettiDegreeOneMark m').toLinearMap
        (exteriorPower.map (2 * 4) (CupProductOfNatural.sheafPullbackLinear f 1) w) := by
  have hmap : exteriorPower.map (2 * 4) ((FixedDual).transport γ).toLinearMap ∘ₗ
      exteriorPower.map (2 * 4) (topBettiDegreeOneMark m).toLinearMap =
    exteriorPower.map (2 * 4) (topBettiDegreeOneMark m').toLinearMap ∘ₗ
      exteriorPower.map (2 * 4) (CupProductOfNatural.sheafPullbackLinear f 1) := by
    rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]
    congr 1
    refine LinearMap.ext fun x => ?_
    exact (hf x).symm
  exact LinearMap.congr_fun hmap w

set_option maxHeartbeats 400000 in
/-- Constant-sheaf pullback commutes with the cup–wedge isomorphisms of the G34 fibres.
Source: `CupProductOfNatural.sheafPullback_cupWedgeMap`,
`TorusCohomology.cupWedgeEquiv_apply`. -/
theorem sheafPullback_cupWedgeEquiv {m m' : B}
    (f : TopCat.of (ComplexPoint ((F).univ m').X) ⟶ TopCat.of (ComplexPoint ((F).univ m).X))
    (w : ⋀[ℚ]^(2 * 4) (HQ ((F).univ m).X 1)) :
    CupProductOfNatural.sheafPullbackLinear f (2 * 4)
        ((torusCohomology_cupProductOf ((F).univ m).X).cupWedgeEquiv (2 * 4) w) =
      (torusCohomology_cupProductOf ((F).univ m').X).cupWedgeEquiv (2 * 4)
        (exteriorPower.map (2 * 4) (CupProductOfNatural.sheafPullbackLinear f 1) w) := by
  rw [TorusCohomology.cupWedgeEquiv_apply, TorusCohomology.cupWedgeEquiv_apply]
  exact LinearMap.congr_fun (CupProductOfNatural.sheafPullback_cupWedgeMap f (2 * 4)) w

set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
/-- `topBettiCohomologyMark` after transport of `mark8 m v` along `topBettiL`.
Source: `TopBetti.topBetti_transport_all`, `mark8_cohomologyMark`. -/
theorem cohomologyMark_transport_mark8 {m m' : B} (γ : Path.Homotopic.Quotient m m')
    (v : HQ ((F).univ m).X (2 * 4)) :
    topBettiCohomologyMark m' (topBettiL.transport γ (G34PDBridge.mark8 m v)) =
      exteriorPower.map (2 * 4) ((FixedDual).transport γ).toLinearMap
        (exteriorPower.map (2 * 4) (topBettiDegreeOneMark m).toLinearMap
          (((torusCohomology_cupProductOf ((F).univ m).X).cupWedgeEquiv (2 * 4)).symm v)) := by
  have ht := LinearEquiv.congr_fun (TopBetti.topBetti_transport_all γ) (G34PDBridge.mark8 m v)
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply] at ht
  rw [ht, mark8_cohomologyMark]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
/-- The marking identity with the linear form of constant-sheaf pullback.
Source: `cohomologyMark_transport_mark8`, `mark8_cohomologyMark`,
`sheafPullback_cupWedgeEquiv`, `exteriorPower_transport_compare`. -/
theorem transport_mark8_of_degreeOne {m m' : B} (γ : Path.Homotopic.Quotient m m')
    (f : TopCat.of (ComplexPoint ((F).univ m').X) ⟶ TopCat.of (ComplexPoint ((F).univ m).X))
    (hf : ∀ x, topBettiDegreeOneMark m' (CupProductOfNatural.sheafPullbackLinear f 1 x) =
      (FixedDual).transport γ (topBettiDegreeOneMark m x))
    (v : HQ ((F).univ m).X (2 * 4)) :
    topBettiL.transport γ (G34PDBridge.mark8 m v) =
      G34PDBridge.mark8 m' (CupProductOfNatural.sheafPullbackLinear f (2 * 4) v) := by
  have h1 := cohomologyMark_transport_mark8 γ v
  have h2 := mark8_cohomologyMark m' (CupProductOfNatural.sheafPullbackLinear f (2 * 4) v)
  have h3 : CupProductOfNatural.sheafPullbackLinear f (2 * 4) v =
      (torusCohomology_cupProductOf ((F).univ m').X).cupWedgeEquiv (2 * 4)
        (exteriorPower.map (2 * 4) (CupProductOfNatural.sheafPullbackLinear f 1)
          (((torusCohomology_cupProductOf ((F).univ m).X).cupWedgeEquiv (2 * 4)).symm v)) := by
    rw [← sheafPullback_cupWedgeEquiv, LinearEquiv.apply_symm_apply]
  have h4 := exteriorPower_transport_compare γ f hf
    (((torusCohomology_cupProductOf ((F).univ m).X).cupWedgeEquiv (2 * 4)).symm v)
  have h5 : topBettiCohomologyMark m'
        (G34PDBridge.mark8 m' (CupProductOfNatural.sheafPullbackLinear f (2 * 4) v)) =
      exteriorPowerEquiv (TopBetti.ingredients.compare m').symm (2 * 4)
        (exteriorPower.map (2 * 4) (CupProductOfNatural.sheafPullbackLinear f 1)
          (((torusCohomology_cupProductOf ((F).univ m).X).cupWedgeEquiv (2 * 4)).symm v)) := by
    rw [h2, h3, LinearEquiv.symm_apply_apply]
  exact (topBettiCohomologyMark m').injective (h1.trans (h4.trans h5.symm))

set_option maxHeartbeats 400000 in
/-- **PD4, second statement (`g34_latticeCylinder_hmark`).** A continuous map
`f : X_{m'}(ℂ) ⟶ X_m(ℂ)` compatible in degree one with the fixed dual local system along `γ` is
compatible with the degree-`2 · 4` marking `mark8` along `γ`. Source: Hatcher, *Algebraic Topology*
(2002), §3.2, naturality of the cup product (citation not checked against the text);
`CupProductOfNatural.sheafPullback_cupWedgeMap`, `TopBetti.topBetti_transport_all`,
`mark8_cohomologyMark`. -/
theorem g34_latticeCylinder_hmark : G34PDBridge.G34PD4LatticeCylinderMark :=
  fun γ f hf v => transport_mark8_of_degreeOne γ f hf v

end HodgeLean.Foundations.Program.G34Native.G34PD4LatticeCylinder

#print axioms HodgeLean.Foundations.Program.G34Native.G34PD4LatticeCylinder.mark8_cohomologyMark
#print axioms HodgeLean.Foundations.Program.G34Native.G34PD4LatticeCylinder.transport_mark8_of_degreeOne
#print axioms HodgeLean.Foundations.Program.G34Native.G34PD4LatticeCylinder.g34_latticeCylinder_hmark
