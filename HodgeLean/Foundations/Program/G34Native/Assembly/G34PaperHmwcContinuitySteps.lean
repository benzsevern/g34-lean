module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuityStepsProofs

/-! # Suppliers for the marked HMWC continuity implications

These steps compare the actual framed carrier, period marking, affine chart and cubic graph
line used by the continuity fills. -/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory CategoryTheory.Limits
open GoodReductionJacobian NeronModelInfra TopologicalSpace
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations
open HodgeLean.Foundations.Program HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.Library HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.Library.Families.RelativeSymmetricLineTorsion
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity

open G34PaperHmwc G34PaperModuliA2W G34HModForgetFrameCarrier BoundaryPeriodTorus
open AlgebraicGeometry.ComplexProjectiveSpace

local notation "B" => wtr_Domain 4
local notation "CSpec" => Spec (CommRingCat.of ℂ)
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)

local notation "ProjC[" d "]" =>
  Proj (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ)

/-- The actual comparison to the framed carrier preserves multiplication on complex fibre points.
Source: G34 v1.5, §2.1, TeX line 150 (checked against source); G34 v1.5, §6, proof of Theorem `thm:transfer`, TeX lines 369–371 (checked against source);
`gluedFamily_fibreIso_spec` for the structured fibre comparison. -/
theorem coverToFramed_map_mul {n : ℕ} {hn : 3 ≤ n} (C : Cover hn) (m : B)
    (x y : ComplexPoint (b1_complexFiber C.family (C.lift m)).total) :
    let toPt (z : ComplexPoint (b1_complexFiber C.family (C.lift m)).total) :
        SchemeHomOver (𝟙 CSpec) (C.obj m).f :=
      ⟨(Point.map (C.toFramed m).hom z).left, (Point.map (C.toFramed m).hom z).w⟩
    toPt (x * y) = (C.obj m).L.mul (𝟙 CSpec) (toPt x) (toPt y) :=
  SupplierProofs.coverToFramed_map_mul_aux C m x y

set_option maxHeartbeats 400000 in
/-- The real-parameter graph point is the additive-circle lattice loop in the retained marking.
Source: G34 v1.5, §6, proof of Theorem `thm:transfer`, TeX lines 369–371 (checked against source);
Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1 (checked against source), for uniformization. -/
theorem graphPeriodPoint_eq_abelianLatticeLoop (m : B) (t : ℝ) (l : Λ) :
    let V := boundary_g34_universalFamily.univ m
    let marking := weilPeriodIntegralMarking 3 1 (by norm_num)
      boundary_g34_universalFamily.univ boundary_g34_universalFamily_fibres m
    graphPeriodPoint m t l =
      @abelianLatticeLoop V.X V.grp V.integral V.smooth V.projective
        (marking.toFun l) (t : UnitAddCircle) :=
  SupplierProofs.graphPeriodPoint_eq_abelianLatticeLoop_aux m t l

/-- Rebase the actual framed affine chart along a surjective ring map with the specified
factorization of its lift. The output ring retains the input quotient up to isomorphism.
Source: G34 v1.5, §2.1, TeX line 150 (checked against source);
`FramedPolarisedAbelianScheme.IsPullback` for framed base change. -/
theorem exists_affineFamily_baseChange_of_surjective
    {n : ℕ} {hn : 3 ≤ n} {C : Cover hn} {U : Opens B} (D : AffineFamily C U)
    {S' : CommRingCat.{0}} (φ : D.S ⟶ S') (hφ : Function.Surjective φ.hom)
    (q' : C(U, ComplexPoint (Over.mk (Spec.map φ ≫ D.s))))
    (hq' : ∀ w, (q' w).left ≫ Spec.map φ = (D.q w).left) :
    ∃ (D' : AffineFamily C U) (ψ : D.S ⟶ D'.S) (e : D'.S ≅ S'),
      ψ ≫ e.hom = φ ∧ Function.Surjective ψ.hom ∧
      Spec.map ψ ≫ D.s = D'.s ∧
      Spec.map ψ ≫ D.chart.left = D'.chart.left ∧
      (∀ w, (D'.q w).left ≫ Spec.map ψ = (D.q w).left) ∧
      FramedPolarisedAbelianScheme.IsPullback ψ.hom D.X D'.X :=
  SupplierProofs.exists_affineFamily_baseChange_of_surjective_aux D φ hφ q' hq'

/-- The unit for global functions of the actual framed affine abelian scheme is an isomorphism.
Source: G34 v1.5, §2.1, TeX line 150 (checked against source);
`bijective_app_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected`
for the relative global functions. -/
theorem framedAffine_pushforwardUnit_isIso
    {n : ℕ} {hn : 3 ≤ n} {C : Cover hn} {U : Opens B} (D : AffineFamily C U) :
    IsIso (pushforwardUnit D.X.f) :=
  SupplierProofs.framedAffine_pushforwardUnit_isIso_aux D

/-- A line locally isomorphic on the base to its inversion pullback has a unique lift
normalized along the specified fixed section.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 4.6.3 (checked against source), for fibre
normalization; `section_line_end_maps_injective` for relative uniqueness. -/
theorem existsUnique_normalizedInversion_of_locIsoOnBase
    {S : Type} [CommRing S] {Y : Scheme.{0}} (p : Y ⟶ Spec (CommRingCat.of S))
    [IsIso (pushforwardUnit p)] (L : Line Y) (neg : Y ⟶ Y)
    (hneg : neg ≫ p = p) (z : Spec (CommRingCat.of S) ⟶ Y)
    (hz : z ≫ p = 𝟙 _) (hzneg : z ≫ neg = z)
    (hL : Polarisation.LocIsoOnBase p ((Scheme.Modules.pullback neg).obj L.module)
      L.module) :
    ∃! N : NormalizedInversion L neg z, True :=
  SupplierProofs.existsUnique_normalizedInversion_of_locIsoOnBase_aux p L neg hneg z hz hzneg hL

/-- A normalized lift of an involution induces an action squaring to the identity on a fixed pullback.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 4.6.3 (checked against source), for fibre
normalization; `section_line_end_maps_injective` for detection along the section. -/
theorem fixedLineAction_trans_self_of_normalizedInversion
    {Y Z T : Scheme} (p : Y ⟶ Z) [IsIso (pushforwardUnit p)]
    (L : Line Y) (neg : Y ⟶ Y) (hneg : neg ≫ neg = 𝟙 Y)
    (z : Z ⟶ Y) (hz : z ≫ p = 𝟙 Z) (N : NormalizedInversion L neg z)
    (j : T ⟶ Y) (hj : j ≫ neg = j) :
    let e := fixedLineAction L neg j hj N.iso
    e ≪≫ e = Iso.refl _ :=
  SupplierProofs.fixedLineAction_trans_self_of_normalizedInversion_aux p L neg hneg z hz N j hj

/-- The regular scalar of the actual chart action gives the normalized graph signs at the marked lifts.
Source: G34 v1.5, §6, proof of Theorem `thm:transfer`, TeX lines 369–371 (checked against source);
Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 4.6.3 and Proposition 4.7.2 (checked against source), for fixed-fibre signs. -/
theorem graphSigns_of_chartHalfPeriodAction
    {n : ℕ} {hn : 3 ≤ n} {C : Cover hn} {U : Opens B}
    {D : AffineFamily C U} {E : SymmetricFamily D}
    (A : HalfPeriodAction E) (w : U) (hC : IsMonHom (C.fibreIso w.val).hom) :
    GraphSigns w.val (C.transportedLine w.val) (fun l ↦
      Point.evaluate ⊤ (frameScalar A.action ⊤ : Γ(E.family.twoTorsion.left, ⊤))
        (A.lift l w)) :=
  SupplierProofs.graphSigns_of_chartHalfPeriodAction_aux A w hC

/-- Precomposition by negation induces a complex linear involution on the evaluation vectors
of the selected cubic graph frame.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §4.6 following Lemma 4.6.3 (checked against source);
`graphCubeFrameAt_evaluation` for the selected frame. -/
theorem exists_graphFrame_negation_matrix (m : B) :
    let c := graphCubeFrameAt m
    let w : c.domain := ⟨m, c.center_mem⟩
    ∃ T : (Fin (c.n + 1) → ℂ) ≃ₗ[ℂ] (Fin (c.n + 1) → ℂ),
      (∀ v, T (T v) = v) ∧ ∀ z, T (c.values (w, z)) = c.values (w, -z) :=
  SupplierProofs.exists_graphFrame_negation_matrix_aux m

attribute [local instance] MvPolynomial.gradedAlgebra

/-- On the projective twisting-line pullback the normalized fixed action is the identity
exactly when the two selected eigenvalues are equal.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 4.6.3 (checked against source), for
normalization at zero; `s2e_linearProjectiveOverIso_point` for the projective action. -/
theorem projective_fixedLineAction_eq_refl_iff_eigenvalues_eq
    {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [IsProjective X.hom]
    {d : ℕ} (j : X.left ⟶ ProjC[d]) (neg : X.left ⟶ X.left)
    (e : CoordinateSpace d ≃ₗ[ℂ] CoordinateSpace d)
    (he : neg ≫ j = j ≫ (s2e_linearProjIso e).hom)
    (z x : ComplexPoint X) (hx : x.left ≫ neg = x.left)
    (v₀ v : CoordinateSpace d) (hv₀ : v₀ ≠ 0) (hv : v ≠ 0)
    (h₀ : z.left ≫ j ≫ (ProjSpace.projectiveSpaceIso ℂ d).inv =
      (vectorToComplexPoint v₀ hv₀).left)
    (h₁ : x.left ≫ j ≫ (ProjSpace.projectiveSpaceIso ℂ d).inv =
      (vectorToComplexPoint v hv).left)
    (eigZero eigX : ℂ) (hEigZero : e v₀ = eigZero • v₀) (hEigX : e v = eigX • v)
    (N : NormalizedInversion
      ((lineOfInvertible (ProjSpace.isInvertible_twistingSheaf ℂ d)).pullback j) neg z.left) :
    fixedLineAction ((lineOfInvertible (ProjSpace.isInvertible_twistingSheaf ℂ d)).pullback j)
      neg x.left hx N.iso = Iso.refl _ ↔ eigX = eigZero :=
  SupplierProofs.projective_fixedLineAction_eq_refl_iff_eigenvalues_eq_aux
    j neg e he z x hx v₀ v hv₀ hv h₀ h₁ eigZero eigX hEigZero hEigX N

#print axioms coverToFramed_map_mul
#print axioms graphPeriodPoint_eq_abelianLatticeLoop
#print axioms exists_affineFamily_baseChange_of_surjective
#print axioms framedAffine_pushforwardUnit_isIso
#print axioms existsUnique_normalizedInversion_of_locIsoOnBase
#print axioms fixedLineAction_trans_self_of_normalizedInversion
#print axioms graphSigns_of_chartHalfPeriodAction
#print axioms exists_graphFrame_negation_matrix
#print axioms projective_fixedLineAction_eq_refl_iff_eigenvalues_eq

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity
