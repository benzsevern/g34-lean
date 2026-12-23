module

public import HodgeLean.Foundations.Program.G34Native.SupplierTowerSlicedComponentDefs
public import HodgeLean.Foundations.Library.AlgebraicGeometry.ConormalComparisonMap
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheaf
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.Monoidal
public import HodgeLean.Foundations.Library.JointSelected.ResidueJointSelectedOrientedPositiveData
public import HodgeLean.Foundations.Program.SchoenPolynomialProjectiveSpace
public import HodgeLean.Foundations.Program.G32Native.PairedConormalLocalFrameIso
public import HodgeLean.Foundations.Program.G32Native.PairedC3SelectedNormalizedResidualOpenCover
public import HodgeLean.Foundations.Program.G32Native.PairedC3QuotientRulingCharts
public import HodgeLean.Foundations.Program.G32Native.PairedC3RouteNNormalizedResidualCover
public import HodgeLean.Foundations.Program.G32Native.PairedC3ProjectiveFactorCoordinates
public import HodgeLean.Foundations.Program.G32Native.PairedC3RouteNObjects
public import HodgeLean.Foundations.Program.SchoenCycleC2ConormalIsoHelpers
public import HodgeLean.Foundations.Program.G34Native.SupplierSchoenRouteDefs

/-!
# C3 tower records at a supplier tower (definitions)

Library retype of the G32 tower records the C3 tower steps read: the stage conormal
and its comparison, the selected and Route N ruling parameters and the initial flag and fibre
records. Each is the G32 definition with `G32JointPrefix`/`G32JointOrientedPositiveData` replaced by
a supplier tower `R : SupplierCyclicChartTower D S h` over any finite group and its sliced final
component `C : SupplierTowerSlicedComponent S R k hdegree W eWr`. No G32 data.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.G32Native
open HodgeLean.Foundations.Program.ResidueSelected
open AlgebraicGeometry.RamifiedNormalization.StageFour
open scoped BigOperators Manifold ContDiff

namespace HodgeLean.Foundations.Program.SchoenC3Tower

attribute [local instance] SupplierCyclicChartTower.integralY
  SupplierCyclicChartTower.smoothY SupplierCyclicChartTower.projectiveY
  SupplierCyclicChartTower.integralZ SupplierCyclicChartTower.smoothZ
  SupplierCyclicChartTower.projectiveZ SupplierCyclicChartTower.integralW
  SupplierCyclicChartTower.projectiveW SupplierCyclicChartTower.integralB
  SupplierCyclicChartTower.smoothB SupplierCyclicChartTower.projectiveB
  SupplierCyclicChartTower.integralC SupplierCyclicChartTower.smoothC
  SupplierCyclicChartTower.projectiveC
  SupplierCyclicChartTower.finiteQ SupplierCyclicChartTower.finiteGamma
  SupplierCyclicChartTower.finiteBeta SupplierCyclicChartTower.finiteP
attribute [local instance] SupplierPairedNormalization.inst20
  SupplierPairedNormalization.inst21 SupplierPairedNormalization.inst22
  SupplierPairedNormalization.inst23 SupplierPairedNormalization.inst24
attribute [local instance] SupplierTowerSlicedComponent.hQ
attribute [local instance] SupplierTowerSlicedComponent.slice_immersion
  SupplierTowerSlicedComponent.sliceImmersion
attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The actual slice conormal at a specified tower stage, transported to Proj. Source: Schoen, Compositio Math. 65
(1988), Lemmas 2.4-2.5 (citation not checked against the text). Retype of
`HodgeLean.Foundations.Program.G32Native.pairedC3StageConormal` over a supplier tower (G32 record fields replaced by the
tower and sliced component). -/
def supplierC3StageConormal
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} {R : SupplierCyclicChartTower D S h} {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin (R.r + 1)) : (pairedC3Proj k).Modules :=
  (Scheme.Modules.pullback
    (s2_polynomialProjectiveSpaceIso ℂ (Fin (k + 1))).hom).obj
      (s2c_conormal (C.slices i).left)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The natural comparison for one retained blow-up, with the identity pullback on the slice source removed before
transport to Proj. Source: Schoen, Compositio Math. 65 (1988), Lemmas 2.4-2.5 (citation not checked against the text).
Retype of `HodgeLean.Foundations.Program.G32Native.pairedC3StageComparison` over a supplier tower (G32 record fields
replaced by the tower and sliced component). -/
def supplierC3StageComparison
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} {R : SupplierCyclicChartTower D S h} {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) : supplierC3StageConormal C i.castSucc ⟶
      supplierC3StageConormal C i.succ := by
  let X := ProjectiveSpace (Fin (k + 1)) (Spec ↧ℂ)
  let e := s2_polynomialProjectiveSpaceIso ℂ (Fin (k + 1))
  have h : (𝟙 X) ≫ (C.slices i.castSucc).left =
      (C.slices i.succ).left ≫ (R.tower.b i).left := by
    rw [Category.id_comp]
    exact (congrArg Over.Hom.left (C.sliceComp i)).symm
  exact (Scheme.Modules.pullback e.hom).map
    (((Scheme.Modules.pullbackId X).app
      (s2c_conormal (C.slices i.castSucc).left)).inv ≫
      Conormal.comparisonMap (C.slices i.castSucc).left
        (C.slices i.succ).left (R.tower.b i).left (𝟙 X) h)

set_option genInjectivity false in
set_option genSizeOfSpec false in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The original neighbourhoods and coefficients of the selected Rees charts.
The data store equations and maps, without ruling assertions.
Source: Hartshorne, Algebraic Geometry, II.3 and II.7.13.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.PairedC3SelectedRulingParameters` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
structure SupplierC3SelectedRulingParameters
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) where
  U : {x : ComplexPoint (Over.mk
      (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ))) //
      x.underlying ∈ (s2e_s2b_residueIdeal k (C.residue.indices i)).support} → (R.tower.B i.castSucc).left.affineOpens
  V : {x : ComplexPoint (Over.mk
      (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ))) //
      x.underlying ∈ (s2e_s2b_residueIdeal k (C.residue.indices i)).support} → Fin 2 → (R.tower.B i.succ).left.affineOpens
  contains : ∀ x, (Point.map (C.slices i.castSucc) x.val).underlying ∈ (U x).1
  chartCover : ∀ x, (V x 0).1 ⊔ (V x 1).1 = (R.tower.b i).left ⁻¹ᵁ (U x).1
  u : ∀ x, Γ((R.tower.B i.castSucc).left, U x)
  v : ∀ x, Γ((R.tower.B i.castSucc).left, U x)
  α : ∀ x, Γ((R.tower.B i.castSucc).left, U x)
  h₀ : ∀ x, (V x 0).1 ≤ (R.tower.b i).left ⁻¹ᵁ (U x).1
  h₁ : ∀ x, (V x 1).1 ≤ (R.tower.b i).left ⁻¹ᵁ (U x).1
  s : ∀ x, Γ((R.tower.B i.succ).left, V x 0)
  t : ∀ x, Γ((R.tower.B i.succ).left, V x 1)
  equations :
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    let D := K ⊔ (C.slices i.castSucc).left.ker
    ∀ x,
    (R.tower.D i.castSucc ⟨2 * i.val, by omega⟩).ideal (U x) = Ideal.span {(u x)} ∧
        (R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩).ideal (U x) = Ideal.span {(v x)} ∧
        ((C.slices i.castSucc).left.app (U x).1).hom ((v x) - (α x) * (u x)) = 0 ∧
        IsUnit (((C.slices i.castSucc).left.app (U x).1).hom (α x)) ∧
        IsUnit (Ideal.Quotient.mk (D.ideal (U x)) (α x)) ∧
        let f₀ : Γ((R.tower.B i.castSucc).left, U x) →+*
          Γ((R.tower.B i.succ).left, V x 0) := ((R.tower.b i).left.appLE (U x).1 (V x 0).1 (h₀ x)).hom
        let f₁ : Γ((R.tower.B i.castSucc).left, U x) →+*
          Γ((R.tower.B i.succ).left, V x 1) := ((R.tower.b i).left.appLE (U x).1 (V x 1).1 (h₁ x)).hom
        f₀ (u x) = (s x) * f₀ (v x) ∧ f₁ (v x) = (t x) * f₁ (u x) ∧
        Function.Surjective (Polynomial.eval₂RingHom f₀ (s x)) ∧
        RingHom.ker (Polynomial.eval₂RingHom f₀ (s x)) =
          Ideal.span {Polynomial.C (u x) - (Polynomial.X : Polynomial Γ((R.tower.B i.castSucc).left, U x)) * Polynomial.C (v x)} ∧
        Function.Surjective (Polynomial.eval₂RingHom f₁ (t x)) ∧
        RingHom.ker (Polynomial.eval₂RingHom f₁ (t x)) =
          Ideal.span {Polynomial.C (v x) - (Polynomial.X : Polynomial Γ((R.tower.B i.castSucc).left, U x)) * Polynomial.C (u x)}
  covers :
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    let D := K ⊔ (C.slices i.castSucc).left.ker
    (⨆ j : {x : ComplexPoint (Over.mk
      (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ))) //
      x.underlying ∈ (s2e_s2b_residueIdeal k (C.residue.indices i)).support} × Fin 2,
      (D.comap (R.tower.b i).left).subschemeι ⁻¹ᵁ (V j.1 j.2).1) = ⊤

set_option genInjectivity false in
set_option genSizeOfSpec false in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The original neighbourhoods and coefficients of the selected Rees charts.
The data store equations and maps, without ruling assertions.
Source: Hartshorne, Algebraic Geometry, II.3 and II.7.13.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.PairedC3RouteNRulingParameters` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
structure SupplierC3RouteNRulingParameters
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) where
  U : {x : ProjectiveSpace (Fin (k + 1)) (Spec ↧ℂ) //
      x ∈ (s2e_s2b_residueIdeal k (C.residue.indices i)).support} → (R.tower.B i.castSucc).left.affineOpens
  V : {x : ProjectiveSpace (Fin (k + 1)) (Spec ↧ℂ) //
      x ∈ (s2e_s2b_residueIdeal k (C.residue.indices i)).support} → Fin 2 → (R.tower.B i.succ).left.affineOpens
  contains : ∀ x, (C.slices i.castSucc).left x.val ∈ (U x).1
  chartCover : ∀ x, (V x 0).1 ⊔ (V x 1).1 = (R.tower.b i).left ⁻¹ᵁ (U x).1
  u : ∀ x, Γ((R.tower.B i.castSucc).left, U x)
  v : ∀ x, Γ((R.tower.B i.castSucc).left, U x)
  α : ∀ x, Γ((R.tower.B i.castSucc).left, U x)
  h₀ : ∀ x, (V x 0).1 ≤ (R.tower.b i).left ⁻¹ᵁ (U x).1
  h₁ : ∀ x, (V x 1).1 ≤ (R.tower.b i).left ⁻¹ᵁ (U x).1
  s : ∀ x, Γ((R.tower.B i.succ).left, V x 0)
  t : ∀ x, Γ((R.tower.B i.succ).left, V x 1)
  equations :
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    let D := K ⊔ (C.slices i.castSucc).left.ker
    ∀ x,
    (R.tower.D i.castSucc ⟨2 * i.val, by omega⟩).ideal (U x) = Ideal.span {(u x)} ∧
        (R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩).ideal (U x) = Ideal.span {(v x)} ∧
        ((C.slices i.castSucc).left.app (U x).1).hom ((v x) - (α x) * (u x)) = 0 ∧
        IsUnit (((C.slices i.castSucc).left.app (U x).1).hom (α x)) ∧
        IsUnit (Ideal.Quotient.mk (D.ideal (U x)) (α x)) ∧
        let f₀ : Γ((R.tower.B i.castSucc).left, U x) →+*
          Γ((R.tower.B i.succ).left, V x 0) := ((R.tower.b i).left.appLE (U x).1 (V x 0).1 (h₀ x)).hom
        let f₁ : Γ((R.tower.B i.castSucc).left, U x) →+*
          Γ((R.tower.B i.succ).left, V x 1) := ((R.tower.b i).left.appLE (U x).1 (V x 1).1 (h₁ x)).hom
        f₀ (u x) = (s x) * f₀ (v x) ∧ f₁ (v x) = (t x) * f₁ (u x) ∧
        Function.Surjective (Polynomial.eval₂RingHom f₀ (s x)) ∧
        RingHom.ker (Polynomial.eval₂RingHom f₀ (s x)) =
          Ideal.span {Polynomial.C (u x) - (Polynomial.X : Polynomial Γ((R.tower.B i.castSucc).left, U x)) * Polynomial.C (v x)} ∧
        Function.Surjective (Polynomial.eval₂RingHom f₁ (t x)) ∧
        RingHom.ker (Polynomial.eval₂RingHom f₁ (t x)) =
          Ideal.span {Polynomial.C (v x) - (Polynomial.X : Polynomial Γ((R.tower.B i.castSucc).left, U x)) * Polynomial.C (u x)}
  covers :
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    let D := K ⊔ (C.slices i.castSucc).left.ker
    (⨆ j : {x : ProjectiveSpace (Fin (k + 1)) (Spec ↧ℂ) //
      x ∈ (s2e_s2b_residueIdeal k (C.residue.indices i)).support} × Fin 2,
      (D.comap (R.tower.b i).left).subschemeι ⁻¹ᵁ (V j.1 j.2).1) = ⊤

set_option genInjectivity false in
set_option genSizeOfSpec false in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Geometric maps and the exact conormal sequence on the original slice.
The fibre dimension is k+r-1, rather than the selected dimension k.
Source: Hartshorne, Algebraic Geometry, II.8.12;
Schoen, Compositio Mathematica 65 (1988), Lemma 2.3(ii).
Retype of `HodgeLean.Foundations.Program.G32Native.PairedC3InitialFlag` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
structure SupplierC3InitialFlag
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr) where
  fibre : ProjectiveSpace (Fin (k + R.r)) (Spec ↧ℂ) ⟶ (R.tower.B 0).left
  inclusion : pairedC3Proj k ⟶ ProjectiveSpace (Fin (k + R.r)) (Spec ↧ℂ)
  linearCoordinates : PairedC3ProjectiveFactorCoordinates k (k + R.r - 1) _
    ((s2_polynomialProjectiveSpaceIso ℂ (Fin (k + 1))).inv ≫ inclusion)
  fibreImmersion : IsClosedImmersion fibre
  inclusionImmersion : IsClosedImmersion inclusion
  comp : inclusion ≫ fibre =
    (s2_polynomialProjectiveSpaceIso ℂ (Fin (k + 1))).hom ≫ (C.slices 0).left
  sequence : ShortComplex (pairedC3Proj k).Modules
  exact : sequence.ShortExact
  leftTerm : sequence.X₁ ≅ (Scheme.Modules.pullback inclusion).obj (s2c_conormal fibre)
  middleTerm : sequence.X₂ ≅ s2c_conormal (inclusion ≫ fibre)
  stageTerm : sequence.X₂ ≅ supplierC3StageConormal C 0
  rightTerm : sequence.X₃ ≅ s2c_conormal inclusion
  firstMap : sequence.f ≫ middleTerm.hom = leftTerm.hom ≫
    Conormal.comparisonMap fibre (inclusion ≫ fibre) (𝟙 _) inclusion
      (by rw [Category.comp_id])
  secondMap : sequence.g ≫ rightTerm.hom = middleTerm.hom ≫
    ((Scheme.Modules.pullbackId _).app (s2c_conormal (inclusion ≫ fibre))).inv ≫
      Conormal.comparisonMap (inclusion ≫ fibre) inclusion fibre (𝟙 _)
        (by rw [Category.id_comp])
  fullFibreFrame : s2c_conormal fibre ≅
    (SheafOfModules.free (R :=
      (ProjectiveSpace (Fin (k + R.r)) (Spec ↧ℂ)).ringCatSheaf)
      (Fin (k + 1 - R.r)))

set_option genInjectivity false in
set_option genSizeOfSpec false in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The full initial fibre geometry, before forming its conormal flag.
Source: Schoen, Compositio Mathematica 65 (1988), Lemma 2.3(ii).
Retype of `HodgeLean.Foundations.Program.G32Native.PairedC3InitialFibreGeometry` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
structure SupplierC3InitialFibreGeometry
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr) where
  fibre : ProjectiveSpace (Fin (k + R.r)) (Spec ↧ℂ) ⟶ (R.tower.B 0).left
  inclusion : pairedC3Proj k ⟶ ProjectiveSpace (Fin (k + R.r)) (Spec ↧ℂ)
  fibreOver : fibre ≫ (R.tower.B 0).hom =
    ProjectiveSpace.toBase (Fin (k + R.r)) (Spec ↧ℂ)
  linearCoordinates : PairedC3ProjectiveFactorCoordinates k (k + R.r - 1) _
    ((s2_polynomialProjectiveSpaceIso ℂ (Fin (k + 1))).inv ≫ inclusion)
  fibreImmersion : IsClosedImmersion fibre
  inclusionImmersion : IsClosedImmersion inclusion
  comp : inclusion ≫ fibre =
    (s2_polynomialProjectiveSpaceIso ℂ (Fin (k + 1))).hom ≫ (C.slices 0).left
  fullFibreFrame : s2c_conormal fibre ≅
    (SheafOfModules.free (R :=
      (ProjectiveSpace (Fin (k + R.r)) (Spec ↧ℂ)).ringCatSheaf)
      (Fin (k + 1 - R.r)))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- B0.2: restrict the retained full-fibre frame to the selected slice.
Source: Hartshorne, Algebraic Geometry (1977), II.5 (pullback of a free module).
Retype of `HodgeLean.Foundations.Program.G32Native.PairedC3InitialFlag.fibreFrame` over a supplier tower. -/
def SupplierC3InitialFlag.fibreFrame
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} {R : SupplierCyclicChartTower D S h} {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    {C : SupplierTowerSlicedComponent S R k hdegree W eWr} (F : SupplierC3InitialFlag R C) :
    (Scheme.Modules.pullback F.inclusion).obj (s2c_conormal F.fibre) ≅
      pairedC3SplitBundle k (k + 1 - R.r) 0 :=
  (Scheme.Modules.pullback F.inclusion).mapIso F.fullFibreFrame ≪≫
    SheafOfModules.pullbackObjFreeIso F.inclusion.toRingCatSheafHom
      (Fin (k + 1 - R.r))

end HodgeLean.Foundations.Program.SchoenC3Tower
