module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuityDefs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuitySteps
import HodgeLean.Foundations.Program.ProjectiveLinearTwist
import HodgeLean.Foundations.Library.AlgebraicGeometry.ComplexPointExt
import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.RelativeGlobalFunctions
import all HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuityStepsProofs
import all HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorusDefs

/-! # Normalized inversion and half-period signs of the cubic graph line -/

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuityCubicInversionSignsProofs

open G34PaperHmwcContinuity

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicGeometry.ComplexProjectiveSpace
open CategoryTheory CategoryTheory.Limits HodgeLean.Papers HodgeLean.Foundations.Program
open HodgeLean.Foundations.Curves.Picard.LineBundles BoundaryPeriodTorus
open HodgeLean.Foundations.Library.Families.RelativeSymmetricLineTorsion
open scoped CategoryTheory.MonObj

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "B" => wtr_Domain 4
local notation "CSpec" => Spec (CommRingCat.of ℂ)
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)
local notation "Q" => weil_period_E (weil_period_diag 3 1)
local notation "GraphCoordinates" => (Fin 4 ⊕ Fin 4 → ℂ)

private abbrev graphFibre (m : B) := (boundary_g34_universalFamily.univ m).X

local notation "V[" m "]" => graphFibre m

private abbrev graphFrameCenter (m : B) : (graphCubeFrameAt m).domain :=
  ⟨m, (graphCubeFrameAt m).center_mem⟩

private abbrev graphFrameVector (m : B) (z : GraphCoordinates) :=
  (graphCubeFrameAt m).values (graphFrameCenter m, z)

private abbrev graphImmersion (m : B) :=
  ((graphCubeFrameAt m).chart.2.2 (graphFrameCenter m)).choose

private abbrev graphProj (m : B) :=
  graphImmersion m ≫ (ProjSpace.projectiveSpaceIso ℂ (graphCubeFrameAt m).n).hom

private def graphPoint (m : B) (z : GraphCoordinates) : ComplexPoint V[m] :=
  theta m (QuotientAddGroup.mk ((filtration m).mkQ (graphQuotientLift z)))

private theorem graphPoint_group (m : B) (P : B → wtr_Variety 4)
    (hP : P = weil_period_fibre 3 1 (by norm_num)) :
    let thetaFor : b2_fiberTorus latticeSystem filtration m ≃ₜ ComplexPoint (P m).X := by
      rw [hP]
      exact b5_thetaEquiv Λ (filtration m) (weightOne m) Q (graphPolarization_riemann m)
    thetaFor 0 = 1 ∧ ∀ t, thetaFor (-t) = (thetaFor t)⁻¹ := by
  cases hP
  have h := b5_group Λ (filtration m) (weightOne m) Q (graphPolarization_riemann m)
  exact ⟨h.1, h.2.2⟩

private theorem graphPoint_zero (m : B) : graphPoint m 0 = 1 := by
  have hzero : (filtration m).mkQ (graphQuotientLift 0) = 0 :=
    ((filtration m).mkQ.comp graphQuotientLift).map_zero
  rw [graphPoint, hzero, QuotientAddGroup.mk_zero]
  exact (graphPoint_group m boundary_g34_universalFamily.univ boundary_g34_universalFamily_fibres).1

private theorem graphPoint_neg (m : B) (z : GraphCoordinates) :
    graphPoint m (-z) = Point.map ι[V[m]] (graphPoint m z) := by
  have hneg : (filtration m).mkQ (graphQuotientLift (-z)) =
      -((filtration m).mkQ (graphQuotientLift z)) :=
    ((filtration m).mkQ.comp graphQuotientLift).map_neg z
  rw [graphPoint, hneg, QuotientAddGroup.mk_neg]
  exact (graphPoint_group m boundary_g34_universalFamily.univ boundary_g34_universalFamily_fibres).2
    (QuotientAddGroup.mk ((filtration m).mkQ (graphQuotientLift z)))

private theorem graphPoint_surjective (m : B) : Function.Surjective (graphPoint m) := by
  intro p
  obtain ⟨t, rfl⟩ := (theta m).surjective p
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective t
  obtain ⟨v, rfl⟩ := (filtration m).mkQ_surjective u
  refine ⟨graphQuotientCoordinates m v, congrArg (fun w ↦ theta m (QuotientAddGroup.mk w)) ?_⟩
  exact ((Submodule.Quotient.eq (filtration m)).mpr
    (graphQuotientCoordinates_remainder_mem m v)).symm

private theorem graphImmersion_point (m : B) (z : GraphCoordinates) :
    ∃ hv : graphFrameVector m z ≠ 0,
      (graphPoint m z).left ≫ graphImmersion m =
        (vectorToComplexPoint (graphFrameVector m z) hv).left :=
  (((graphCubeFrameAt m).chart.2.2 (graphFrameCenter m)).choose_spec).2.2 z

private theorem graphProj_point (m : B) (z : GraphCoordinates) (hv : graphFrameVector m z ≠ 0) :
    (graphPoint m z).left ≫ graphProj m ≫
      (ProjSpace.projectiveSpaceIso ℂ (graphCubeFrameAt m).n).inv =
        (vectorToComplexPoint (graphFrameVector m z) hv).left := by
  obtain ⟨_, hp⟩ := graphImmersion_point m z
  simpa only [graphProj, Category.assoc, Iso.hom_inv_id, Category.comp_id] using hp

set_option maxHeartbeats 400000 in
private theorem graphChart_inversion_equivariant (m : B)
    (T : CoordinateSpace (graphCubeFrameAt m).n ≃ₗ[ℂ] CoordinateSpace (graphCubeFrameAt m).n)
    (hT : ∀ z, T (graphFrameVector m z) = graphFrameVector m (-z)) :
    ι[V[m]].left ≫ graphProj m = graphProj m ≫ (s2e_linearProjIso T).hom := by
  let d := (graphCubeFrameAt m).n
  let Y := Over.mk (ProjectiveSpace.toBase (Fin (d + 1)) CSpec)
  let j : V[m] ⟶ Y := Over.homMk (graphImmersion m)
    (((graphCubeFrameAt m).chart.2.2 (graphFrameCenter m)).choose_spec).2.1
  let e := s2e_linearProjectiveOverIso T
  have he : ι[V[m]] ≫ j = j ≫ e.hom := by
    apply Over.hom_ext_of_point_map
    funext p
    obtain ⟨z, rfl⟩ := graphPoint_surjective m p
    obtain ⟨hv, hp⟩ := graphImmersion_point m z
    obtain ⟨hv', hp'⟩ := graphImmersion_point m (-z)
    have hpj (y : GraphCoordinates) (hy : graphFrameVector m y ≠ 0)
        (h : (graphPoint m y).left ≫ graphImmersion m =
          (vectorToComplexPoint (graphFrameVector m y) hy).left) :
        Point.map j (graphPoint m y) = vectorToComplexPoint (graphFrameVector m y) hy :=
      Over.OverMorphism.ext h
    have hvEq : vectorToComplexPoint (T (graphFrameVector m z)) (T.map_ne_zero_iff.mpr hv) =
        vectorToComplexPoint (graphFrameVector m (-z)) hv' := by
      have congrPoint {v u : CoordinateSpace d} (h : v = u) (hv : v ≠ 0) (hu : u ≠ 0) :
          vectorToComplexPoint v hv = vectorToComplexPoint u hu := by
        subst u
        rfl
      exact congrPoint (hT z) _ _
    have hlinear : Point.map e.hom (vectorToComplexPoint (graphFrameVector m z) hv) =
        vectorToComplexPoint (T (graphFrameVector m z)) (T.map_ne_zero_iff.mpr hv) := by
      apply underlying_injective_of_locallyOfFiniteType
      exact s2e_linearProjectiveOverIso_point T _ hv
    change Point.map j (Point.map ι[V[m]] (graphPoint m z)) =
      Point.map e.hom (Point.map j (graphPoint m z))
    rw [← graphPoint_neg, hpj _ hv' hp', hpj _ hv hp, hlinear, hvEq]
  have h := congrArg Over.Hom.left he
  let E := ProjSpace.projectiveSpaceIso ℂ d
  let E' := s2_polynomialProjectiveSpaceIso ℂ (Fin (d + 1))
  have hE : E.inv = E'.hom :=
    G34PaperHmwcContinuity.SupplierProofs.twisting_comparison_inv d
  have hE' : E'.inv = E.hom := by
    apply (cancel_mono E.inv).mp
    exact (show E'.inv ≫ E.inv = 𝟙 _ by rw [hE, Iso.inv_hom_id]).trans E.hom_inv_id.symm
  have hlinear : e.hom.left = E.hom ≫ (s2e_linearProjIso T).hom ≫ E.inv := by
    change E'.inv ≫ (s2e_linearProjIso T).hom ≫ E'.hom = _
    rw [hE', ← hE]
  change ι[V[m]].left ≫ graphImmersion m = graphImmersion m ≫ e.hom.left at h
  simpa only [graphProj, Category.assoc, hlinear, Iso.inv_hom_id, Category.comp_id] using
    congrArg (· ≫ E.hom) h

private theorem graphLine_inversion_of_equivariance (m : B)
    (T : CoordinateSpace (graphCubeFrameAt m).n ≃ₗ[ℂ] CoordinateSpace (graphCubeFrameAt m).n)
    (hT : ι[V[m]].left ≫ graphProj m = graphProj m ≫ (s2e_linearProjIso T).hom) :
    Nonempty (((Scheme.Modules.pullback ι[V[m]].left).obj (graphCubicLine m).module) ≅
      (graphCubicLine m).module) := by
  obtain ⟨e⟩ := ProjectiveLinearTwist.pullback_twistingSheaf_iso T
  let M := ProjSpace.twistingSheaf ℂ (graphCubeFrameAt m).n
  exact ⟨(Scheme.Modules.pullbackComp ι[V[m]].left (graphProj m)).app M ≪≫
    (Scheme.Modules.pullbackCongr hT).app M ≪≫
    ((Scheme.Modules.pullbackComp (graphProj m) (s2e_linearProjIso T).hom).app M).symm ≪≫
    (Scheme.Modules.pullback (graphProj m)).mapIso e⟩

set_option maxHeartbeats 400000 in
/-- Global functions of a graph fibre are the constants: the unit of the structure map is an isomorphism.
Source: G34 v1.5, §2.1, TeX line 150, for the family; `projectiveProduct_app_isIso` for the
global functions of the projective fibre. -/
public theorem graph_pushforwardUnit_isIso (m : B) :
    IsIso (pushforwardUnit (boundary_g34_universalFamily.univ m).X.hom) := by
  change IsIso (pushforwardUnit V[m].hom)
  let Z := Over.mk (𝟙 CSpec)
  let f := pullback.fst V[m].hom Z.hom
  let g := pullback.snd V[m].hom Z.hom
  haveI : IsIso f := inferInstanceAs (IsIso (pullback.fst V[m].hom (𝟙 CSpec)))
  have hg : f ≫ V[m].hom = g := (pullback.condition (f := V[m].hom) (g := Z.hom)).trans
    (Category.comp_id _)
  apply module_isIso_of_affine_app
  intro U
  change Function.Bijective (V[m].hom.app U.1)
  haveI : IsIso (g.app U.1) := projectiveProduct_app_isIso V[m] Z U
  haveI : IsIso (f.app (V[m].hom ⁻¹ᵁ U.1)) :=
    f.isIso_app _ (by rw [f.opensRange_of_isIso]; exact le_top)
  have appIso {p q : pullback V[m].hom Z.hom ⟶ CSpec} (h : p = q)
      (hq : IsIso (q.app U.1)) : IsIso (p.app U.1) := by
    subst q
    exact hq
  haveI : IsIso (V[m].hom.app U.1 ≫ f.app (V[m].hom ⁻¹ᵁ U.1)) :=
    appIso hg inferInstance
  haveI := IsIso.of_isIso_comp_right (V[m].hom.app U.1) (f.app (V[m].hom ⁻¹ᵁ U.1))
  exact ConcreteCategory.bijective_of_isIso _

set_option maxHeartbeats 400000 in
private theorem graphCubicLine_normalizedInversion : CubicNormalizedInversions := by
  intro m
  obtain ⟨T, _, hT⟩ := exists_graphFrame_negation_matrix m
  obtain ⟨e⟩ := graphLine_inversion_of_equivariance m T (graphChart_inversion_equivariant m T hT)
  letI := graph_pushforwardUnit_isIso m
  have hz := congrArg Over.Hom.left (GrpObj.one_inv (G := V[m]))
  obtain ⟨N, _, _⟩ := existsUnique_normalizedInversion_of_locIsoOnBase V[m].hom (graphCubicLine m)
    ι[V[m]].left ι[V[m]].w η[V[m]].left η[V[m]].w hz
    (fun w ↦ ⟨⊤, TopologicalSpace.Opens.mem_top w, ⟨(Scheme.Modules.pullback _).mapIso e⟩⟩)
  exact ⟨N⟩

private theorem graphFrame_eigenvalue_sq {d : ℕ} {v w : CoordinateSpace d} {a : ℂ}
    (hv : v ≠ 0) (hShift : v = a • w) (hEig : w = a • v) : a ^ 2 = 1 := by
  apply smul_left_injective ℂ hv
  change (a ^ 2) • v = (1 : ℂ) • v
  calc
    (a ^ 2) • v = a • w := by rw [pow_two, mul_smul, ← hEig]
    _ = v := hShift.symm
    _ = (1 : ℂ) • v := (one_smul ℂ v).symm

private theorem graphHalfPeriod_eigenvalue (m : B) (l : Λ)
    (T : CoordinateSpace (graphCubeFrameAt m).n ≃ₗ[ℂ] CoordinateSpace (graphCubeFrameAt m).n)
    (hInv : ∀ v, T (T v) = v) (hT : ∀ z, T (graphFrameVector m z) = graphFrameVector m (-z)) :
    let z := (2 : ℂ)⁻¹ • graphPeriodShift m l
    let a := graphPolarizationFactor m l (-z) ^ 3
    T (graphFrameVector m z) = a • graphFrameVector m z ∧ a ^ 2 = 1 := by
  intro z a
  have hz : -z + graphPeriodShift m l = z := by
    calc
      _ = (-(2 : ℂ)⁻¹ + 1) • graphPeriodShift m l := by rw [add_smul, neg_smul, one_smul]
      _ = z := by norm_num [z]
  have hShift := (graphCubeFrameAt m).chart.2.1 (graphFrameCenter m) l (-z)
  change graphFrameVector m (-z + graphPeriodShift m l) = a • graphFrameVector m (-z) at hShift
  rw [hz, ← hT z] at hShift
  have hEig : T (graphFrameVector m z) = a • graphFrameVector m z := by
    simpa only [map_smul, hInv] using congrArg T hShift
  obtain ⟨hv, _⟩ := graphImmersion_point m z
  exact ⟨hEig, graphFrame_eigenvalue_sq hv hShift hEig⟩

set_option maxHeartbeats 400000 in
private theorem graphCubicLine_graphSignValues : CubicGraphSignValues := by
  intro m _ N l
  let z : GraphCoordinates := (2 : ℂ)⁻¹ • graphPeriodShift m l
  let a := graphPolarizationFactor m l (-z) ^ 3
  let x := graphPoint m z
  let o : ComplexPoint V[m] := η[V[m]]
  obtain ⟨T, hInv, hT⟩ := exists_graphFrame_negation_matrix m
  have he := graphChart_inversion_equivariant m T hT
  obtain ⟨hEig, hSq⟩ := graphHalfPeriod_eigenvalue m l T hInv hT
  change a ^ 2 = 1 at hSq
  have hEig₀ : T (graphFrameVector m 0) = (1 : ℂ) • graphFrameVector m 0 := by
    simpa only [neg_zero, one_smul] using hT 0
  obtain ⟨hv₀, _⟩ := graphImmersion_point m 0
  obtain ⟨hv, hp⟩ := graphImmersion_point m z
  obtain ⟨hv', hp'⟩ := graphImmersion_point m (-z)
  have ha : a ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide)] at hSq
    exact zero_ne_one hSq
  have hVec : graphFrameVector m (-z) = a • graphFrameVector m z := (hT z).symm.trans hEig
  have hScaled {v u : CoordinateSpace (graphCubeFrameAt m).n} (h : u = a • v)
      (hv : v ≠ 0) (hu : u ≠ 0) :
      (vectorToComplexPoint u hu).left = (vectorToComplexPoint v hv).left := by
    subst u
    exact vectorToProjectiveSpace_smul v hv a ha
  have hx : x.left ≫ ι[V[m]].left = x.left := by
    haveI : IsClosedImmersion (graphImmersion m) :=
      (((graphCubeFrameAt m).chart.2.2 (graphFrameCenter m)).choose_spec).1
    apply (cancel_mono (graphImmersion m)).mp
    change (Point.map ι[V[m]] (graphPoint m z)).left ≫ graphImmersion m =
      (graphPoint m z).left ≫ graphImmersion m
    rw [← graphPoint_neg, hp', hp]
    exact hScaled hVec hv hv'
  have hxGraph : graphPeriodPoint m ((2 : ℝ)⁻¹) l = x := by
    simp only [graphPeriodPoint, x, graphPoint, z, Complex.ofReal_inv, Complex.ofReal_ofNat]
  have h₀ : o.left ≫ graphProj m ≫ (ProjSpace.projectiveSpaceIso ℂ (graphCubeFrameAt m).n).inv =
      (vectorToComplexPoint (graphFrameVector m 0) hv₀).left := by
    have ho : graphPoint m 0 = o := (graphPoint_zero m).trans
      (Over.OverMorphism.ext (Category.id_comp _))
    rw [← ho]
    exact graphProj_point m 0 hv₀
  have hAction := projective_fixedLineAction_eq_refl_iff_eigenvalues_eq (X := V[m])
    (graphProj m) ι[V[m]].left T he o x hx (graphFrameVector m 0) (graphFrameVector m z)
    hv₀ hv h₀ (graphProj_point m z hv) 1 a hEig₀ hEig N
  let signAt (p : ComplexPoint V[m]) : Prop :=
    ∃ h : p.left ≫ ι[V[m]].left = p.left,
      (a = 1 ∨ a = -1) ∧
        (fixedLineAction (graphCubicLine m) ι[V[m]].left p.left h N.iso = Iso.refl _ ↔ a = 1)
  change signAt (graphPeriodPoint m ((2 : ℝ)⁻¹) l)
  rw [hxGraph]
  exact ⟨hx, sq_eq_one_iff.mp hSq, hAction⟩

/-- The selected cubic graph line has an inversion normalized at zero, and every
normalized lift has the signs given by the cubic graph factor at negative half-periods.
Source: G34 v1.5, §2.1 and §6, proof of Theorem `thm:transfer` (checked against source),
for the marked family. -/
public theorem cubicInversionSigns : CubicNormalizedInversions ∧ CubicGraphSignValues :=
  ⟨graphCubicLine_normalizedInversion, graphCubicLine_graphSignValues⟩

#print axioms cubicInversionSigns

end

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuityCubicInversionSignsProofs
