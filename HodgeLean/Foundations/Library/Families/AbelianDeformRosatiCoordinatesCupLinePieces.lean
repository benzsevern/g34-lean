module

public import HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoffDefs
import all HodgeLean.Foundations.Library.Families.AbelianDeformRosatiCoordinatesStepsProofs
import HodgeLean.Foundations.Library.BaseChange.AffineCoverPullback
import HodgeLean.Foundations.Library.Families.AbelianDeformAffineCoordinatesProofs
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomology
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyCechSupport
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyCoordinates
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyKunnethSteps
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyVanishingDefs
import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Coherent
import HodgeLean.Foundations.Library.Families.AbelianDeformIdealCechNaturalitySteps
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_isClosedImmersion_and_surjective_and_isProper_of_isPullback_of_surjective
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_isPullback_pullbackMap_fst_comp_of_isPullback_of_isPullback
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

/-! Strengthened pieces of piece 17b for its line normalization (producer N1 of unit 17).
The private steps `mixedComponent_reducedAddition`, `rosatiCoordinates_coproduct_piece` and
`rosatiCechCoordinates_markedTwist_idealFields_step` of
`AbelianDeformRosatiCoordinatesStepsProofs.lean` (reached here through `import all`, so that
module and the pinned 17b statement are unchanged) drop the cup clause of
`AbelianDeformCohomology.abelian_H2_eq_exteriorSquare_H1`. The copies below keep it: the
identification `eH2` of the exterior square with degree two sends `x ∧ y` to the cup of the
Künneth data's base cup, and with piece 17a's representative property of `Θl` and
`CechCup.represents` the line coordinate `Θl.trans (eH2.symm ⊗ id)` sends the class of an
ideal 2-cycle with components `l_s · a`, `l_s` a lift of the cup component
`x_{s₀s₁} · y_{s₁s₂}`, to `[x] ∧ [y] ⊗ a`. Used by
`exists_rosatiCechCoordinates_markedTwist_cupLine_aux`
(`AbelianDeformRosatiCoordinatesCupLineStepsProofs.lean`). -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open scoped TensorProduct MonoidalCategory CategoryTheory.MonObj
open Stacks.CategoryTheory.CechComplex (inter inter_eq_iInf)

namespace HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoff

open AbelianDeformGluing (LiftAtlas MarkedSmoothLift)
open AbelianDeformLine (idealCech idealPresheaf IdealCechPullback)
open AbelianDeformLineTwist (LiftCover)
open AbelianDeformRosati (MumfordCechData ReducingEndomorphism
  RosatiCechCoordinates onLeftFactor onRightFactor)
open AbelianDeformCohomology (alternatingTensor structureCech structureSections CechKunneth
  CechCup CechPullback cupComponent abelian_Cech_kunneth cechPullbackOfCharts
  exists_orderedAffineCover_subordinate orderedAffineCover_chart_at)
open AbelianDeformIdealCechSteps (idealCech_homology_equiv_closedFibre_tensor)

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom
local notation "front[" a "," b "]" =>
  Fin.castLE (Nat.succ_le_succ (Nat.le_add_right a b))
local notation "back[" a "," b "]" =>
  fun i : Fin (b + 1) => Fin.cast (Eq.symm (Nat.add_assoc a b 1)) (Fin.natAdd a i)

variable {k R' R : Type u} [Field k] [CommRing R'] [CommRing R] [Algebra k R'] [Algebra k R]

/-- The line normalization from piece 17a's representative property. If `Θ` has the
representative property in degree two and `eH2` sends `x ∧ y` to the cup `x ∪ y` of a
Čech cup `c`, then `Θ.trans (eH2.symm ⊗ id)` sends the class of an ideal 2-cycle `w` with
components `l_s · a` to `[x] ∧ [y] ⊗ a` whenever each `l_s` restricts to the cup component
`x_{s₀s₁} · y_{s₁s₂}`: `CechCup.represents` gives a 2-cycle with these components and class
`x ∪ y`. -/
private theorem line_cup_of_representsClosedFibre (π : R' →ₐ[k] R) {X Y : Scheme.{u}}
    (g : Y ⟶ Spec (CommRingCat.of R')) (i : X ⟶ Y)
    (X₀ : Over (Spec (CommRingCat.of k))) (φ : X₀.left ⟶ X)
    (K : Y.OrderedAffineCover) (K₀ : X₀.left.OrderedAffineCover) (e : K₀.ι ≃ K.ι)
    (hpre : ∀ a, K₀.U a = (φ ≫ i) ⁻¹ᵁ K.U (e a)) (c : CechCup X₀ K₀)
    (eH2 : (⋀[k]^2 ((structureCech X₀ K₀).homology 1)) ≃ₗ[k] (structureCech X₀ K₀).homology 2)
    (hcup : ∀ x y : (structureCech X₀ K₀).homology 1,
      eH2 (exteriorPower.ιMulti k 2 ![x, y]) = c.cup 1 1 x y) :
    letI : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
    ∀ (Θ : (idealCech i K).homology 2 ≃ₗ[ℤ]
        (structureCech X₀ K₀).homology 2 ⊗[k] RingHom.ker (π : R' →+* R)),
      RepresentsClosedFibre π g i X₀ φ K K₀ e hpre 2 Θ →
      ∀ (x y : (structureCech X₀ K₀).cycles 1) (a : RingHom.ker (π : R' →+* R))
        (w : (idealCech i K).cycles 2)
        (l : ∀ s : Fin 3 → K₀.ι, Γ(Y, inter K.U (e ∘ s)))
        (hle : ∀ s : Fin 3 → K₀.ι, inter K₀.U s ≤ (φ ≫ i) ⁻¹ᵁ inter K.U (e ∘ s)),
        (∀ s, ((φ ≫ i).appLE (inter K.U (e ∘ s)) (inter K₀.U s) (hle s)).hom (l s) =
          cupComponent (X := X₀) (K := K₀) (a := 1) (b := 1) s
            ((cechπ K₀.U (structureSections X₀) 1 (s ∘ front[1, 1])).hom
              (((structureCech X₀ K₀).iCycles 1).hom x))
            ((cechπ K₀.U (structureSections X₀) 1 (s ∘ back[1, 1])).hom
              (((structureCech X₀ K₀).iCycles 1).hom y))) →
        (∀ s, ((cechπ K.U (idealPresheaf i) 2 (e ∘ s)).hom
            (((idealCech i K).iCycles 2).hom w)).val =
          letI := sectionAlg g (inter K.U (e ∘ s))
          l s * algebraMap R' Γ(Y, inter K.U (e ∘ s)) (a : R')) →
        (Θ.trans ((TensorProduct.congr eH2.symm (LinearEquiv.refl k _)).restrictScalars ℤ))
            (((idealCech i K).homologyπ 2).hom w) =
          exteriorPower.ιMulti k 2 ![((structureCech X₀ K₀).homologyπ 1).hom x,
            ((structureCech X₀ K₀).homologyπ 1).hom y] ⊗ₜ[k] a := by
  let _ : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
  intro Θ hΘ x y a w l hle hl hw
  obtain ⟨z, hz, hzc⟩ := c.represents x y
  have hΘw : Θ (((idealCech i K).homologyπ 2).hom w) =
      ((structureCech X₀ K₀).homologyπ 2).hom z ⊗ₜ[k] a :=
    hΘ z w a l (fun s => (hl s).trans (hz s).symm) hw
  have hzc' : ((structureCech X₀ K₀).homologyπ 2).hom z =
      eH2 (exteriorPower.ιMulti k 2 ![((structureCech X₀ K₀).homologyπ 1).hom x,
        ((structureCech X₀ K₀).homologyπ 1).hom y]) :=
    hzc.trans (hcup _ _).symm
  change TensorProduct.congr eH2.symm (LinearEquiv.refl k _)
    (Θ (((idealCech i K).homologyπ 2).hom w)) = _
  rw [hΘw, hzc', TensorProduct.congr_tmul, LinearEquiv.symm_apply_apply, LinearEquiv.refl_apply]

/-- `mixedComponent_reducedAddition` of piece 17b with the cup clause kept: the same
identification `e` from `AbelianDeformCohomology.abelian_H2_eq_exteriorSquare_H1` also sends
`x ∧ y` to the cup `x ∪ y` of the Künneth data's base cup. -/
private theorem mixedComponent_reducedAddition_cup [CharZero k]
    {A : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsCommMonObj A] [Smooth A.hom]
    [IsProper A.hom] [GeometricallyIntegral A.hom]
    {K : A.left.OrderedAffineCover} {Q : (A ⊗ A).left.OrderedAffineCover}
    (D : CechKunneth A K Q) (m : CechPullback μ[A] K Q)
    (alternating : (⋀[k]^2 ((structureCech A K).homology 1)) →ₗ[k]
      (structureCech A K).homology 1 ⊗[k] (structureCech A K).homology 1)
    (halt : ∀ x y, alternating (exteriorPower.ιMulti k 2 ![x, y]) =
      alternatingTensor (k := k) x y) :
    ∃ e : (⋀[k]^2 ((structureCech A K).homology 1)) ≃ₗ[k] (structureCech A K).homology 2,
      (∀ x y : (structureCech A K).homology 1,
        e (exteriorPower.ιMulti k 2 ![x, y]) = D.baseCup.cup 1 1 x y) ∧
      ∀ w, mixedComponent D (m.onH 2 w - D.first.onH 2 w - D.second.onH 2 w) =
        alternating (e.symm w) := by
  obtain ⟨Kd, hKd⟩ := exists_orderedAffineCover_subordinate K
    (fun p : K.ι × K.ι => K.U p.1 ⊓ (AbelianDeformCohomology.double A).left ⁻¹ᵁ K.U p.2) (by
      intro x
      obtain ⟨a₁, ha₁⟩ := orderedAffineCover_chart_at K x
      obtain ⟨a₂, ha₂⟩ :=
        orderedAffineCover_chart_at K ((AbelianDeformCohomology.double A).left x)
      exact ⟨(a₁, a₂), TopologicalSpace.Opens.mem_inf.mpr ⟨ha₁, ha₂⟩⟩)
  choose ch hch using hKd
  obtain ⟨e, he, -⟩ := AbelianDeformCohomology.abelian_H2_eq_exteriorSquare_H1 A K Q Kd D m
    (cechPullbackOfCharts (AbelianDeformCohomology.double A) K Kd (fun i => (ch i).2)
      fun i => (hch i).trans inf_le_right)
    (cechPullbackOfCharts (𝟙 A) K Kd (fun i => (ch i).1) fun i => (hch i).trans inf_le_left)
  have hlin : mixedComponent D ∘ₗ (m.onH 2 - D.first.onH 2 - D.second.onH 2) ∘ₗ
      e.toLinearMap = alternating := by
    apply exteriorPower.linearMap_ext
    ext v
    have hv : v = ![v 0, v 1] := by
      ext i
      fin_cases i <;> rfl
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearEquiv.coe_coe]
    rw [hv, (he (v 0) (v 1)).2, halt]
    simp only [mixedComponent, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, DirectSum.component.lof_self]
  refine ⟨e, fun x y => (he x y).1, fun w => ?_⟩
  have h := LinearMap.congr_fun hlin (e.symm w)
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply] at h
  exact h

-- A copy of `rosatiCoordinates_coproduct_piece` (piece 17b), whose body measured above the
set_option maxHeartbeats 400000 in
/-- `rosatiCoordinates_coproduct_piece` of piece 17b with the cup clause kept: the
identification `eH2` that makes the reduced coproduct the alternating map on the `(1, 1)`
component also sends `x ∧ y` to the cup `x ∪ y` of the base cup of `D`. The body is that of
the 17b piece, through `mixedComponent_reducedAddition_cup`. -/
private theorem rosatiCoordinates_coproduct_piece_cup
    [CharZero k] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [IsProper f] [GeometricallyIntegral f]
    (j : X ⟶ X) {K : X.OrderedAffineCover}
    (P : TwistClosedFibre (ρ : R →+* k) f j K) (hcomm : P.group.IsCommutative)
    (A : LiftAtlas (π : R' →+* R) f K) {L : MarkedSmoothLift f (π : R' →+* R)} (B : LiftCover A L)
    (G : RelativeGroupLaw R f) (G' : RelativeGroupLaw R' L.g)
    (hadd₀ : pullback.map P.fibre.hom P.fibre.hom f f P.reduction P.reduction
        σ[(ρ : R →+* k)] P.square.w.symm P.square.w.symm ≫
        Polarisation.addMor f G = Polarisation.addMor P.fibre.hom P.group ≫ P.reduction)
    (hadd : pullback.map f f L.g L.g L.reduction L.reduction
        σ[(π : R' →+* R)] L.pullback.w.symm L.pullback.w.symm ≫
        Polarisation.addMor L.g G' = Polarisation.addMor f G ≫ L.reduction)
    {Kprod : (pullback L.g L.g).OrderedAffineCover}
    (D₉ : MumfordCechData (markedTwistMumfordThickening L G G' hadd) B.cover Kprod)
    (K₀prod : (P.fibre ⊗ P.fibre).left.OrderedAffineCover) (eprod : K₀prod.ι ≃ Kprod.ι)
    (hK₀prod : ∀ a, K₀prod.U a = (productFibreMap P ≫
      (markedTwistMumfordThickening L G G' hadd).productReduction) ⁻¹ᵁ Kprod.U (eprod a))
    (D : CechKunneth P.fibre P.cover K₀prod)
    (alternating : (⋀[k]^2 ((structureCech P.fibre P.cover).homology 1)) →ₗ[k]
      (structureCech P.fibre P.cover).homology 1 ⊗[k] (structureCech P.fibre P.cover).homology 1)
    (halt : ∀ x y, alternating (exteriorPower.ιMulti k 2 ![x, y]) =
      alternatingTensor (k := k) x y) :
    letI : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
    ∀ (Θl : (idealCech L.reduction B.cover).homology 2 ≃ₗ[ℤ]
        (structureCech P.fibre P.cover).homology 2 ⊗[k] RingHom.ker (π : R' →+* R))
      (Θp : (idealCech (markedTwistMumfordThickening L G G' hadd).productReduction Kprod).homology 2
        ≃ₗ[ℤ] (structureCech (P.fibre ⊗ P.fibre) K₀prod).homology 2 ⊗[k]
          RingHom.ker (π : R' →+* R)),
      RepresentsClosedFibre π L.g L.reduction P.fibre P.reduction B.cover P.cover P.index
        (lineCover_preimage P B) 2 Θl →
      RepresentsClosedFibre π (pullback.fst L.g L.g ≫ L.g)
        (markedTwistMumfordThickening L G G' hadd).productReduction (P.fibre ⊗ P.fibre)
        (productFibreMap P) Kprod K₀prod eprod hK₀prod 2 Θp →
      ∃ eH2 : (⋀[k]^2 ((structureCech P.fibre P.cover).homology 1)) ≃ₗ[k]
          (structureCech P.fibre P.cover).homology 2,
        (∀ x y : (structureCech P.fibre P.cover).homology 1,
          eH2 (exteriorPower.ιMulti k 2 ![x, y]) = D.baseCup.cup 1 1 x y) ∧
        ∀ z, TensorProduct.map (mixedComponent D) LinearMap.id (Θp (D₉.reducedCoproduct z)) =
          TensorProduct.map alternating LinearMap.id
            (TensorProduct.congr eH2.symm (LinearEquiv.refl k _) (Θl z)) := by
  let _ : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
  intro Θl Θp hΘl hΘp
  -- The group structure of `P.fibre` is kept opaque after reading off its multiplication.
  obtain ⟨_, _, hμ⟩ : ∃ (_ : GrpObj P.fibre) (_ : IsCommMonObj P.fibre),
      (μ[P.fibre]).left = Polarisation.addMor P.fibre.hom P.group := by
    let _ : GrpObj P.fibre := P.group.grpObjOverMk
    exact ⟨inferInstance,
      P.group.isCommMonObj_grpObjOverMk_iff_mul_comm.mpr fun t x y => hcomm t x y,
      congrArg Subtype.val P.group.grpObjOverMk_mul_eq⟩
  have : Smooth P.fibre.hom :=
    MorphismProperty.of_isPullback (P := @Smooth) P.square inferInstance
  have : IsProper P.fibre.hom :=
    MorphismProperty.of_isPullback (P := @IsProper) P.square inferInstance
  have : GeometricallyIntegral P.fibre.hom :=
    MorphismProperty.of_isPullback (P := @GeometricallyIntegral) P.square inferInstance
  have hmμ : (productFibreMap P ≫ (markedTwistMumfordThickening L G G' hadd).productReduction) ≫
      Polarisation.addMor L.g G' = (μ[P.fibre]).left ≫ P.reduction ≫ L.reduction := by
    rw [hμ, Category.assoc]
    have e₁ := congrArg (productFibreMap P ≫ ·) hadd
    have e₂ := congrArg (· ≫ L.reduction) hadd₀
    simp only [Category.assoc] at e₁ e₂
    exact e₁.trans e₂
  have hm₁ : (productFibreMap P ≫ (markedTwistMumfordThickening L G G' hadd).productReduction) ≫
      pullback.fst L.g L.g =
      (CartesianMonoidalCategory.fst P.fibre P.fibre).left ≫ P.reduction ≫ L.reduction := by
    change (productFibreMap P ≫ (markedTwistMumfordThickening L G G' hadd).productReduction) ≫
      pullback.fst L.g L.g = pullback.fst P.fibre.hom P.fibre.hom ≫ P.reduction ≫ L.reduction
    simp [productFibreMap]
  have hm₂ : (productFibreMap P ≫ (markedTwistMumfordThickening L G G' hadd).productReduction) ≫
      pullback.snd L.g L.g =
      (CartesianMonoidalCategory.snd P.fibre P.fibre).left ≫ P.reduction ≫ L.reduction := by
    change (productFibreMap P ≫ (markedTwistMumfordThickening L G G' hadd).productReduction) ≫
      pullback.snd L.g L.g = pullback.snd P.fibre.hom P.fibre.hom ≫ P.reduction ≫ L.reduction
    simp [productFibreMap]
  -- The three closed-fibre pullbacks come opaque out of `coproduct_naturality_step`, so that
  -- rewriting with them never unfolds the group law of `P.fibre`.
  obtain ⟨Fμ, hnatμ⟩ := coproduct_naturality_step π ρ hπ hsmall f j P A B G G' hadd K₀prod
    eprod hK₀prod (Polarisation.addMor_over L.g G') D₉.addition μ[P.fibre] hmμ Θl Θp hΘl hΘp
  obtain ⟨Ffst, hnat₁⟩ := coproduct_naturality_step π ρ hπ hsmall f j P A B G G' hadd K₀prod
    eprod hK₀prod rfl D₉.firstProjection (CartesianMonoidalCategory.fst P.fibre P.fibre) hm₁
    Θl Θp hΘl hΘp
  obtain ⟨Fsnd, hnat₂⟩ := coproduct_naturality_step π ρ hπ hsmall f j P A B G G' hadd K₀prod
    eprod hK₀prod (pullback.condition (f := L.g) (g := L.g)).symm D₉.secondProjection
    (CartesianMonoidalCategory.snd P.fibre P.fibre) hm₂ Θl Θp hΘl hΘp
  rw [AbelianDeformCohomology.structureCech_pullback_chartIndependent Ffst D.first 2] at hnat₁
  rw [AbelianDeformCohomology.structureCech_pullback_chartIndependent Fsnd D.second 2] at hnat₂
  obtain ⟨eH2, hcup, hmix⟩ := mixedComponent_reducedAddition_cup D Fμ alternating halt
  refine ⟨eH2, hcup, fun z => ?_⟩
  simp only [MumfordCechData.reducedCoproduct, LinearMap.sub_apply, map_sub, hnatμ, hnat₁,
    hnat₂]
  generalize Θl z = t
  induction t using TensorProduct.inductionOn with
  | tmul w a =>
    simp only [TensorProduct.map_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      LinearMap.id_apply, ← hmix w, map_sub, TensorProduct.sub_tmul]
  | add x y hx hy =>
    simp only [map_add, ← hx, ← hy]
    abel

-- A copy of `rosatiCechCoordinates_markedTwist_idealFields_step` (piece 17b), which elaborates
-- three instances of piece 17a's statement and the three pieces in one declaration and
set_option maxHeartbeats 400000 in
/-- `rosatiCechCoordinates_markedTwist_idealFields_step` of piece 17b with the line
normalization: the same six coordinates (built as there, with
`rosatiCoordinates_coproduct_piece_cup` in place of the coproduct piece), and the line
coordinate `Θl.trans (eH2.symm ⊗ id)` sends the class of an ideal 2-cycle with components
`l_s · a`, `l_s` a lift of the cup component `x_{s₀s₁} · y_{s₁s₂}`, to `[x] ∧ [y] ⊗ a`
(`line_cup_of_representsClosedFibre` at piece 17a's representative property `hΘl`). -/
private theorem rosatiCechCoordinates_markedTwist_idealFields_cup_step
    [CharZero k] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [IsProper f] [GeometricallyIntegral f]
    (j : X ⟶ X) (hj : j ≫ f = f) {K : X.OrderedAffineCover}
    (P : TwistClosedFibre (ρ : R →+* k) f j K) (hcomm : P.group.IsCommutative)
    (A : LiftAtlas (π : R' →+* R) f K) {L : MarkedSmoothLift f (π : R' →+* R)} (B : LiftCover A L)
    (G : RelativeGroupLaw R f) (G' : RelativeGroupLaw R' L.g)
    (hadd₀ : pullback.map P.fibre.hom P.fibre.hom f f P.reduction P.reduction
        σ[(ρ : R →+* k)] P.square.w.symm P.square.w.symm ≫
        Polarisation.addMor f G = Polarisation.addMor P.fibre.hom P.group ≫ P.reduction)
    (hadd : pullback.map f f L.g L.g L.reduction L.reduction
        σ[(π : R' →+* R)] L.pullback.w.symm L.pullback.w.symm ≫
        Polarisation.addMor L.g G' = Polarisation.addMor f G ≫ L.reduction)
    {Kprod Kref : (pullback L.g L.g).OrderedAffineCover}
    (D₉ : MumfordCechData (markedTwistMumfordThickening L G G' hadd) B.cover Kprod)
    (jLift jConj : ReducingEndomorphism (markedTwistMumfordThickening L G G' hadd))
    (hjLift : jLift.original = j) (b : ℤ)
    (hjConj :
      letI := G.grpObjOverMk
      jConj.original = ((𝟙 (Over.mk f)) ^ b * (Over.homMk j hj)⁻¹).left)
    (Pj : IdealCechPullback (markedTwistMumfordThickening L G G' hadd).productReduction
      (markedTwistMumfordThickening L G G' hadd).productReduction
      (onRightFactor L.g jLift.lifted jLift.lifted_over) Kprod Kref)
    (Pconj : IdealCechPullback (markedTwistMumfordThickening L G G' hadd).productReduction
      (markedTwistMumfordThickening L G G' hadd).productReduction
      (onLeftFactor L.g jConj.lifted jConj.lifted_over) Kprod Kref)
    (alternating : (⋀[k]^2 ((structureCech P.fibre P.cover).homology 1)) →ₗ[k]
      (structureCech P.fibre P.cover).homology 1 ⊗[k] (structureCech P.fibre P.cover).homology 1)
    (halt : ∀ x y, alternating (exteriorPower.ιMulti k 2 ![x, y]) =
      alternatingTensor (k := k) x y) :
    letI : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
    let M := idealCech L.reduction B.cover
    let S := markedTwistMumfordThickening L G G' hadd
    let W := (structureCech P.fibre P.cover).homology 1
    let I := RingHom.ker (π : R' →+* R)
    ∃ (line : M.homology 2 ≃ₗ[ℤ] (⋀[k]^2 W) ⊗[k] I)
      (product : (idealCech S.productReduction Kprod).homology 2 →ₗ[ℤ] (W ⊗[k] W) ⊗[k] I)
      (refinement : (idealCech S.productReduction Kref).homology 2 →ₗ[ℤ] (W ⊗[k] W) ⊗[k] I),
      (∀ z, product (D₉.reducedCoproduct z) =
        TensorProduct.map alternating LinearMap.id (line z)) ∧
      (∀ z, refinement (Pj.onH 2 z) =
        TensorProduct.map (TensorProduct.map LinearMap.id P.U) LinearMap.id (product z)) ∧
      (∀ z, refinement (Pconj.onH 2 z) =
        TensorProduct.map (TensorProduct.map ((b : k) • LinearMap.id - P.U) LinearMap.id)
          LinearMap.id (product z)) ∧
      ∀ (x y : (structureCech P.fibre P.cover).cycles 1) (a : RingHom.ker (π : R' →+* R))
        (w : (idealCech L.reduction B.cover).cycles 2)
        (l : ∀ s : Fin 3 → P.cover.ι, Γ(L.Y, inter B.cover.U (P.index ∘ s)))
        (hle : ∀ s : Fin 3 → P.cover.ι,
          inter P.cover.U s ≤ (P.reduction ≫ L.reduction) ⁻¹ᵁ inter B.cover.U (P.index ∘ s)),
        (∀ s, ((P.reduction ≫ L.reduction).appLE (inter B.cover.U (P.index ∘ s))
            (inter P.cover.U s) (hle s)).hom (l s) =
          cupComponent (X := P.fibre) (K := P.cover) (a := 1) (b := 1) s
            ((cechπ P.cover.U (structureSections P.fibre) 1 (s ∘ front[1, 1])).hom
              (((structureCech P.fibre P.cover).iCycles 1).hom x))
            ((cechπ P.cover.U (structureSections P.fibre) 1 (s ∘ back[1, 1])).hom
              (((structureCech P.fibre P.cover).iCycles 1).hom y))) →
        (∀ s, ((cechπ B.cover.U (idealPresheaf L.reduction) 2 (P.index ∘ s)).hom
            (((idealCech L.reduction B.cover).iCycles 2).hom w)).val =
          letI := sectionAlg L.g (inter B.cover.U (P.index ∘ s))
          l s * algebraMap R' Γ(L.Y, inter B.cover.U (P.index ∘ s)) (a : R')) →
        line (((idealCech L.reduction B.cover).homologyπ 2).hom w) =
          exteriorPower.ιMulti k 2 ![((structureCech P.fibre P.cover).homologyπ 1).hom x,
            ((structureCech P.fibre P.cover).homologyπ 1).hom y] ⊗ₜ[k] a := by
  let _ : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
  intro M S W I
  have : IsSeparated L.g := markedLift_isSeparated π ρ hπ hsmall f L
  have : Smooth L.g := L.smooth
  have : IsSeparated P.fibre.hom :=
    MorphismProperty.of_isPullback (P := @IsSeparated) P.square inferInstance
  have hiprod : IsPullback S.productReduction (pullback.fst f f ≫ f)
      (pullback.fst L.g L.g ≫ L.g) σ[(π : R' →+* R)] :=
    isPullback_pullbackMap_fst_comp_of_isPullback_of_isPullback L.g L.g σ[(π : R' →+* R)] f f
      L.reduction L.reduction L.pullback L.pullback
  have hφprod : IsPullback (productFibreMap P) (P.fibre ⊗ P.fibre).hom
      (pullback.fst f f ≫ f) σ[(ρ : R →+* k)] :=
    isPullback_pullbackMap_fst_comp_of_isPullback_of_isPullback f f σ[(ρ : R →+* k)]
      P.fibre.hom P.fibre.hom P.reduction P.reduction P.square P.square
  have : IsClosedImmersion σ[(π : R' →+* R)] :=
    IsClosedImmersion.spec_of_surjective _ fun y => hπ y
  have : IsClosedImmersion σ[(ρ : R →+* k)] :=
    IsClosedImmersion.spec_of_surjective _ fun c => ⟨algebraMap k R c, by simp⟩
  have : IsClosedImmersion S.productReduction :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hiprod.flip inferInstance
  have : IsClosedImmersion (productFibreMap P) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hφprod.flip inferInstance
  let q := productFibreMap P ≫ S.productReduction
  let K₀prod := Kprod.affinePullback q
  let K₀ref := Kref.affinePullback q
  have hm₁ : q ≫ pullback.fst L.g L.g =
      (CartesianMonoidalCategory.fst P.fibre P.fibre).left ≫ P.reduction ≫ L.reduction := by
    change (productFibreMap P ≫ S.productReduction) ≫ pullback.fst L.g L.g =
      pullback.fst P.fibre.hom P.fibre.hom ≫ P.reduction ≫ L.reduction
    simp [productFibreMap, S]
  have hm₂ : q ≫ pullback.snd L.g L.g =
      (CartesianMonoidalCategory.snd P.fibre P.fibre).left ≫ P.reduction ≫ L.reduction := by
    change (productFibreMap P ≫ S.productReduction) ≫ pullback.snd L.g L.g =
      pullback.snd P.fibre.hom P.fibre.hom ≫ P.reduction ≫ L.reduction
    simp [productFibreMap, S]
  have hright : onRightFactor L.g jLift.lifted jLift.lifted_over ≫ pullback.fst L.g L.g =
      pullback.fst L.g L.g := pullback.lift_fst _ _ _
  have hleft : onLeftFactor L.g jConj.lifted jConj.lifted_over ≫ pullback.snd L.g L.g =
      pullback.snd L.g L.g := pullback.lift_snd _ _ _
  obtain ⟨D⟩ := abelian_Cech_kunneth P.fibre P.cover K₀prod
    (fun a => ⟨_, fibreChart_le P B q _ _ hm₁ _ (D₉.firstProjection.mapsTo a)⟩)
    (fun a => ⟨_, fibreChart_le P B q _ _ hm₂ _ (D₉.secondProjection.mapsTo a)⟩)
  have hrefFst (a : Kref.ι) : Kref.U a ≤ pullback.fst L.g L.g ⁻¹ᵁ
      B.U (D₉.firstProjection.chart (Pj.chart a)) := by
    refine (Pj.mapsTo a).trans ?_
    have h := (onRightFactor L.g jLift.lifted jLift.lifted_over).preimage_mono
      (D₉.firstProjection.mapsTo (Pj.chart a))
    rw [← Scheme.Hom.comp_preimage, hright] at h
    exact h
  have hrefSnd (a : Kref.ι) : Kref.U a ≤ pullback.snd L.g L.g ⁻¹ᵁ
      B.U (D₉.secondProjection.chart (Pconj.chart a)) := by
    refine (Pconj.mapsTo a).trans ?_
    have h := (onLeftFactor L.g jConj.lifted jConj.lifted_over).preimage_mono
      (D₉.secondProjection.mapsTo (Pconj.chart a))
    rw [← Scheme.Hom.comp_preimage, hleft] at h
    exact h
  obtain ⟨E⟩ := abelian_Cech_kunneth P.fibre P.cover K₀ref
    (fun a => ⟨_, fibreChart_le P B q _ _ hm₁ _ (hrefFst a)⟩)
    (fun a => ⟨_, fibreChart_le P B q _ _ hm₂ _ (hrefSnd a)⟩)
  obtain ⟨Θl, hΘl, -⟩ := idealCech_homology_equiv_closedFibre_tensor π ρ hsmall f L.g
    L.reduction L.pullback P.fibre P.reduction P.square B.cover
    (fun s => inter_isAffineOpen L.g B.cover s) P.cover P.index (lineCover_preimage P B) 2
  obtain ⟨Θp, hΘp, -⟩ := idealCech_homology_equiv_closedFibre_tensor π ρ hsmall
    (pullback.fst f f ≫ f) (pullback.fst L.g L.g ≫ L.g) S.productReduction hiprod
    (P.fibre ⊗ P.fibre) (productFibreMap P) hφprod Kprod
    (fun s => inter_isAffineOpen (pullback.fst L.g L.g ≫ L.g) Kprod s) K₀prod (Equiv.refl _)
    (fun _ => rfl) 2
  obtain ⟨Θr, hΘr, -⟩ := idealCech_homology_equiv_closedFibre_tensor π ρ hsmall
    (pullback.fst f f ≫ f) (pullback.fst L.g L.g ≫ L.g) S.productReduction hiprod
    (P.fibre ⊗ P.fibre) (productFibreMap P) hφprod Kref
    (fun s => inter_isAffineOpen (pullback.fst L.g L.g ≫ L.g) Kref s) K₀ref (Equiv.refl _)
    (fun _ => rfl) 2
  obtain ⟨eH2, hcup, hcop⟩ := rosatiCoordinates_coproduct_piece_cup π ρ hπ hsmall f j P hcomm
    A B G G' hadd₀ hadd D₉ K₀prod (Equiv.refl _) (fun _ => rfl) D alternating halt Θl Θp hΘl
    hΘp
  refine ⟨Θl.trans ((TensorProduct.congr eH2.symm (LinearEquiv.refl k _)).restrictScalars ℤ),
    ((TensorProduct.map (mixedComponent D) LinearMap.id).restrictScalars ℤ).comp
      Θp.toLinearMap,
    ((TensorProduct.map (mixedComponent E) LinearMap.id).restrictScalars ℤ).comp
      Θr.toLinearMap, fun z => hcop z, fun z => ?_, fun z => ?_,
    line_cup_of_representsClosedFibre π L.g L.reduction P.fibre P.reduction B.cover P.cover
      P.index (lineCover_preimage P B) D.baseCup eH2 hcup Θl hΘl⟩
  · exact rosatiCoordinates_right_piece π ρ hπ hsmall f j P L G G' hadd jLift hjLift Pj
      K₀prod (Equiv.refl _) (fun _ => rfl) K₀ref (Equiv.refl _) (fun _ => rfl) D E Θp Θr
      hΘp hΘr z
  · exact rosatiCoordinates_left_piece π ρ hπ hsmall f j hj P hcomm L G G' hadd₀ hadd jConj
      b hjConj Pconj K₀prod (Equiv.refl _) (fun _ => rfl) K₀ref (Equiv.refl _) (fun _ => rfl)
      D E Θp Θr hΘp hΘr z

end HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoff
