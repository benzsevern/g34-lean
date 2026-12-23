module

public import HodgeLean.Foundations.Program.SchoenC3.Tower.SupplierC3TowerRulingProofs
public import HodgeLean.Foundations.Program.G32Native.PairedC3SelectedRatioAtlas
public import HodgeLean.Foundations.Program.G32Native.PairedC3RouteNRatioAtlas

/-!
# Deferred C3 atlas and ruling records at a supplier tower (definitions)

Library retype of the G32 ruling definitions on the C3 tower path that need the atlas structures
`PairedC3AffineRatioAtlas`/`PairedC3RouteNRatioAtlas`: the selected and Route N ruling parameters, ratio atlases and
ruling charts. Each is the G32 definition with the G32 tower records replaced by a supplier tower
`R : SupplierCyclicChartTower D S h` over any finite group and its sliced final component
`C : SupplierTowerSlicedComponent S R k hdegree W eWr`, with the G32 body copied over the retyped suppliers. The bodies
read the proofs in `SupplierC3TowerRulingProofs` and `SupplierC3TowerStepsProofs` directly, so this module sits below
the tower proofs that use the deferred statements. The penultimate frame (item 80) is in `SupplierC3DeferredFrame`. No
G32 data.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.G32Native
open HodgeLean.Foundations.Program.ResidueSelected
open AlgebraicGeometry.RamifiedNormalization.StageFour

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
/-- Select the original normalized chart equations once, retaining their witnesses.
Source: Hartshorne, Algebraic Geometry (1977), II.3 and II.7.13.
Built from `supplierC3_selected_normalized_residual_open_cover_aux`.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.pairedC3SelectedRulingParameters` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
def supplierC3SelectedRulingParameters
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) (hi : i.val + 1 = R.r) : SupplierC3SelectedRulingParameters R C i := by
  classical
  choose U V hx hc hd ht using supplierC3_selected_normalized_residual_open_cover_aux R C i hi
  choose u v α h₀ h₁ s t hdata using hd
  exact ⟨U, V, hx, hc, u, v, α, h₀, h₁, s, t, hdata, ht⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Select the original normalized chart equations once, retaining their witnesses.
Source: Hartshorne, Algebraic Geometry (1977), II.3 and II.7.13.
Built from `supplier_c3_route_n_normalized_residual_cover_aux`.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.pairedC3RouteNRulingParameters` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
def supplierC3RouteNRulingParameters
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) : SupplierC3RouteNRulingParameters R C i := by
  classical
  choose U V hx hc hd ht using supplier_c3_route_n_normalized_residual_cover_aux R C i
  choose u v α h₀ h₁ s t hdata using hd
  exact ⟨U, V, hx, hc, u, v, α, h₀, h₁, s, t, hdata, ht⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Retain the actual selected Rees equations together with their entire
normalized residual cover.
Source: Hartshorne, Algebraic Geometry (1977), II.3 and II.7.13.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.pairedC3SelectedRatioAtlas` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
def supplierC3SelectedRatioAtlas
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) (hi : i.val + 1 = R.r) :
    PairedC3AffineRatioAtlas (R.tower.B i.succ) (R.tower.b i).left
      (C.slices i.castSucc).left
      (R.tower.D i.castSucc ⟨2 * i.val, by omega⟩)
      (R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩) := by
  classical
  let A := supplierC3SelectedRulingParameters R C i hi
  let U := A.U
  let V := A.V
  let u := A.u
  let v := A.v
  let α := A.α
  let h₀ := A.h₀
  let h₁ := A.h₁
  let s := A.s
  let t := A.t
  let hdata := A.equations
  let ht := A.covers
  let idx := {x : ComplexPoint (Over.mk
    (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ))) //
    x.underlying ∈ (s2e_s2b_residueIdeal k (C.residue.indices i)).support}
  let Ch : idx × Fin 2 → PairedC3AffineRatioData (R.tower.B i.succ) (R.tower.b i).left
      (C.slices i.castSucc).left
      (R.tower.D i.castSucc ⟨2 * i.val, by omega⟩)
      (R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩) := by
    rintro ⟨x, l⟩
    refine Fin.cases ?_ (fun l => ?_) l
    · refine ⟨U x, V x 0, h₀ x, u x, v x, α x, 0, s x,
        (hdata x).1, (hdata x).2.1, ?_, (hdata x).2.2.2.2.1, ?_⟩
      · rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
        exact (hdata x).2.2.1
      · exact (hdata x).2.2.2.2.2.1
    · have hl : l = 0 := Subsingleton.elim _ _
      subst l
      refine ⟨U x, V x 1, h₁ x, u x, v x, α x, 1, t x,
        (hdata x).1, (hdata x).2.1, ?_, (hdata x).2.2.2.2.1, ?_⟩
      · rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
        exact (hdata x).2.2.1
      · exact (hdata x).2.2.2.2.2.2.1
  refine ⟨idx × Fin 2, Ch, ?_⟩
  have hCV (j : idx × Fin 2) : (Ch j).V = V j.1 j.2 := by
    rcases j with ⟨x, l⟩
    fin_cases l <;> rfl
  simp_rw [hCV]
  exact ht

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Choose the checked normalized Rees charts and attach their actual
projective ratio maps. On the two charts the parameters are αs and α⁻¹t.
Source: Hartshorne, Algebraic Geometry (1977), II.7.13;
Schoen, Compositio Mathematica 65 (1988), Sublemma 2.7.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.pairedC3SelectedRulingCharts` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
def supplierC3SelectedRulingCharts
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) (hi : i.val + 1 = R.r) :
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    let M := (K ⊔ (C.slices i.castSucc).left.ker).comap (R.tower.b i).left
    PairedC3QuotientRulingCharts M
      (M.subschemeι ≫ (R.tower.B i.succ).hom) := by
  dsimp only
  let A := supplierC3SelectedRatioAtlas R C i hi
  exact ⟨A.Index, (fun j => (A.chart j).V), A.covers, (fun j => (A.chart j).map)⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Retain the actual selected Rees equations together with their entire
normalized residual cover.
Source: Hartshorne, Algebraic Geometry (1977), II.3 and II.7.13.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.pairedC3RouteNRatioAtlas` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
def supplierC3RouteNRatioAtlas
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) :
    PairedC3RouteNRatioAtlas (R.tower.B i.succ) (R.tower.b i).left
      (C.slices i.castSucc).left
      (R.tower.D i.castSucc ⟨2 * i.val, by omega⟩)
      (R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩) := by
  classical
  let A := supplierC3RouteNRulingParameters R C i
  let U := A.U
  let V := A.V
  let u := A.u
  let v := A.v
  let α := A.α
  let h₀ := A.h₀
  let h₁ := A.h₁
  let s := A.s
  let t := A.t
  let hdata := A.equations
  let ht := A.covers
  let idx := {x : ProjectiveSpace (Fin (k + 1)) (Spec ↧ℂ) //
      x ∈ (s2e_s2b_residueIdeal k (C.residue.indices i)).support}
  let Ch : idx × Fin 2 → PairedC3AffineRatioData (R.tower.B i.succ) (R.tower.b i).left
      (C.slices i.castSucc).left
      (R.tower.D i.castSucc ⟨2 * i.val, by omega⟩)
      (R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩) := by
    rintro ⟨x, l⟩
    refine Fin.cases ?_ (fun l => ?_) l
    · refine ⟨U x, V x 0, h₀ x, u x, v x, α x, 0, s x,
        (hdata x).1, (hdata x).2.1, ?_, (hdata x).2.2.2.2.1, ?_⟩
      · rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
        exact (hdata x).2.2.1
      · exact (hdata x).2.2.2.2.2.1
    · have hl : l = 0 := Subsingleton.elim _ _
      subst l
      refine ⟨U x, V x 1, h₁ x, u x, v x, α x, 1, t x,
        (hdata x).1, (hdata x).2.1, ?_, (hdata x).2.2.2.2.1, ?_⟩
      · rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
        exact (hdata x).2.2.1
      · exact (hdata x).2.2.2.2.2.2.1
  refine ⟨idx × Fin 2, Ch, ?_⟩
  have hCV (j : idx × Fin 2) : (Ch j).V = V j.1 j.2 := by
    rcases j with ⟨x, l⟩
    fin_cases l <;> rfl
  simp_rw [hCV]
  exact ht

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Choose the checked normalized Rees charts and attach their actual
projective ratio maps. On the two charts the parameters are αs and α⁻¹t.
Source: Hartshorne, Algebraic Geometry (1977), II.7.13;
Schoen, Compositio Mathematica 65 (1988), Sublemma 2.7.
Retype of `HodgeLean.Foundations.Program.ResidueSelected.pairedC3RouteNRulingCharts` over a supplier tower (G32 record fields replaced by the tower and sliced component). -/
def supplierC3RouteNRulingCharts
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h) {k : ℕ} {hdegree : h + 1 = 2 * k} {W : Over (Spec ↧ℂ)}
    {eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W}
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (i : Fin R.r) :
    let K := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    let M := (K ⊔ (C.slices i.castSucc).left.ker).comap (R.tower.b i).left
    PairedC3QuotientRulingCharts M
      (M.subschemeι ≫ (R.tower.B i.succ).hom) := by
  dsimp only
  let A := supplierC3RouteNRatioAtlas R C i
  exact ⟨A.Index, (fun j => (A.chart j).V), A.covers, (fun j => (A.chart j).map)⟩

/-- The two Rees charts over a residue point: the ratio-atlas index is the residue points times `Fin 2`. -/
example : Fintype.card (Fin 3 × Fin 2) = 6 := rfl

end HodgeLean.Foundations.Program.SchoenC3Tower
