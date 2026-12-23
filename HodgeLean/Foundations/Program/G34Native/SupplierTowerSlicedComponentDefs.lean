module

public import HodgeLean.Foundations.Program.G34Native.SupplierSchoenRouteDefs
public import HodgeLean.Foundations.Program.G34Native.SupplierCyclicChartTowerInstances
public import HodgeLean.Foundations.Program.G32Native.InitialResidueData
public import HodgeLean.Foundations.Program.SchoenCycleS2bDefs

/-!
# Sliced final component at a supplier tower (definitions)

The structure `SupplierTowerSlicedComponent S R k hdegree W eWr` over a supplier chart
`S : SupplierChartData G` and a tower `R : SupplierCyclicChartTower D S h`. Its fields are those of
the G32 record `G32SchoenRoute.G32TowerSlicedComponent`, which reads its supplier only through
`S.toChart` and `S.m`. It is the type the L4b leaf and the (C) declarations consume.

Definitions only.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open scoped BigOperators Manifold ContDiff

namespace HodgeLean.Foundations.Program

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

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- **Sliced final component at a supplier tower.** The final component `ι : Q ⟶ W` over the last
slice `ℓ`, its disjoint exhaustive deck orbit (deck powers `t : Fin S.m`), the coherent slice family
through the paired blow-ups with its initial intersection pattern, and the initial residue
presentation. Fields of `G32SchoenRoute.G32TowerSlicedComponent` with the G32 supplier replaced by a
supplier chart `S : SupplierChartData G` over any finite group. Source: Schoen, Compositio Math. 65
(1988), §2, Lemma 2.3 to Lemma 2.5 (citation not checked against the text); G34 v1.5
(weil-qsqrt3-v1.5.tex), §4.1, Schoen's construction (line 256). -/
structure SupplierTowerSlicedComponent {G : Type} [Group G] [Finite G] (S : SupplierChartData G)
    {n h : ℕ} {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hdegree : h + 1 = 2 * k) (W : Over (Spec ↧ℂ))
    (eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W) where
  Q : Over (Spec ↧ℂ)
  [hQ : IsIntegral Q.left]
  eQ : Q ≅ Over.mk (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ))
  ℓ : Over.mk (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ)) ⟶ R.tower.B (Fin.last R.r)
  ι : Q ⟶ W
  slice_immersion : IsClosedImmersion ℓ.left
  component_immersion : IsClosedImmersion ι.left
  square : ι ≫ eWr.inv ≫ s2b_normalizationMap (R.tower.B (Fin.last R.r))
    (R.tower.η (Fin.last R.r)) = eQ.hom ≫ ℓ
  avoidance : ∀ t, Disjoint (Set.range ℓ.left) (R.tower.D (Fin.last R.r) t).support
  orbitImmersion : ∀ t : Fin S.m, IsClosedImmersion
    (ι ≫ (End.of (eWr.inv ≫ R.tower.d (Fin.last R.r) ≫ eWr.hom) ^ t.val).asHom).left
  orbitDisjoint : ∀ s t : Fin S.m, s ≠ t → Disjoint
    (Set.range (ι ≫ (End.of (eWr.inv ≫ R.tower.d (Fin.last R.r) ≫ eWr.hom) ^ s.val).asHom).left)
    (Set.range (ι ≫ (End.of (eWr.inv ≫ R.tower.d (Fin.last R.r) ≫ eWr.hom) ^ t.val).asHom).left)
  orbitUnion : (eWr.inv ≫ s2b_normalizationMap (R.tower.B (Fin.last R.r))
      (R.tower.η (Fin.last R.r))).left ⁻¹' Set.range ℓ.left = ⋃ t : Fin S.m,
    Set.range (ι ≫ (End.of (eWr.inv ≫ R.tower.d (Fin.last R.r) ≫ eWr.hom) ^ t.val).asHom).left
  slices : ∀ i, Over.mk (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ)) ⟶ R.tower.B i
  sliceImmersion : ∀ i, IsClosedImmersion (slices i).left
  sliceComp : ∀ i : Fin R.r, slices i.succ ≫ R.tower.b i = slices i.castSucc
  sliceLast : slices (Fin.last R.r) = ℓ
  sliceStrict : ∀ i : Fin R.r, (slices i.succ).left.ker =
    s2c_strictTransform (R.tower.b i).left (slices i.castSucc).left.ker
      (R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔ R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩)
  sliceAvoidance : ∀ (i : Fin (R.r + 1)) (t : Fin (2 * R.r)), t.val < 2 * i.val →
    Disjoint (Set.range (slices i).left) (R.tower.D i t).support
  intersectionsInitial :
    let PP : Over (Spec ↧ℂ) := Over.mk (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ))
    ∀ T : Finset (Fin R.r),
      let K := T.sup (fun i => (R.tower.D 0 ⟨2 * i.val, by omega⟩).comap (slices 0).left)
      (T.card ≤ k → Nonempty (s2c_subscheme PP K ≅
        Over.mk (ProjectiveSpace.toBase (Fin (k - T.card + 1)) (Spec ↧ℂ)))) ∧
      (k < T.card → IsEmpty (s2c_subscheme PP K).left) ∧
      (∀ x : (s2c_subscheme PP K).left,
        ∃ U : (s2c_subscheme PP K).left.Opens, x ∈ U ∧
          Nonempty (Scheme.Modules.restrict (s2c_conormal (s2c_subschemeι PP K).left) U.ι ≅
            (SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin T.card) :
              U.toScheme.Modules)))
  pairInitial : ∀ i : Fin R.r,
    (R.tower.D 0 ⟨2 * i.val, by omega⟩).comap (slices 0).left =
      (R.tower.D 0 ⟨2 * i.val + 1, by omega⟩).comap (slices 0).left
  singleInitial : ∀ i : Fin R.r, Nonempty (s2c_subscheme
    (Over.mk (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ)))
    ((R.tower.D 0 ⟨2 * i.val, by omega⟩).comap (slices 0).left) ≅
      Over.mk (ProjectiveSpace.toBase (Fin (k - 1 + 1)) (Spec ↧ℂ)))
  residue : G32InitialResidueData R.Z R.B₀ k R.r
    (fun t => Point.map R.p₀ (R.eY (R.y (R.σ t)))) (R.branch_injective.comp R.σ.injective)
    (eqToHom (congrArg (g3_power R.Z) hdegree.symm) ≫ R.«γ»)
    (slices 0 ≫ R.tower.e₀.hom)
  residueIdeals : ∀ j : Fin R.r,
    (R.tower.D 0 ⟨2 * j.val, by omega⟩).comap (slices 0).left =
      s2e_s2b_residueIdeal k (residue.indices j) ∧
    (R.tower.D 0 ⟨2 * j.val + 1, by omega⟩).comap (slices 0).left =
      s2e_s2b_residueIdeal k (residue.indices j)

end HodgeLean.Foundations.Program
