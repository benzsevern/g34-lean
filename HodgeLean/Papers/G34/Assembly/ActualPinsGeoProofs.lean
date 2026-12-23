module

public import HodgeLean.Papers.G34.Assembly.ActualPinsGeoDefs

@[expose] public section

/-!
# The geometric slit datum (unit G3): proofs

One `_aux` body per field law of the slit datum and the slit pin carried along a flat
isomorphism. The public wrappers are in `ActualPinsGeo`.
-/

noncomputable section

open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.G34Native
open scoped TensorProduct Manifold ContDiff

namespace HodgeLean.Papers.G34.G34ActualPinsGeo

/-- Body of `transferLattice_fg`. -/
theorem transferLattice_fg_aux {B : Type*} [TopologicalSpace B] {L' L : d1_LocalSystem B}
    (Φ : L'.FlatIso L) (Λ : ∀ b, Submodule ℤ (L.fiber b)) (b : B) (hfg : (Λ b).FG) :
    (transferLattice Φ Λ b).FG := by
  unfold transferLattice
  rw [Submodule.comap_equiv_eq_map_symm]
  exact hfg.map _

/-- Body of `transferLattice_span`. -/
theorem transferLattice_span_aux {B : Type*} [TopologicalSpace B] {L' L : d1_LocalSystem B}
    (Φ : L'.FlatIso L) (Λ : ∀ b, Submodule ℤ (L.fiber b)) (b : B)
    (hspan : Submodule.span ℚ (Λ b : Set (L.fiber b)) = ⊤) :
    Submodule.span ℚ (transferLattice Φ Λ b : Set (L'.fiber b)) = ⊤ := by
  have hset : (transferLattice Φ Λ b : Set (L'.fiber b)) =
      (Φ.equiv b).symm '' (Λ b : Set (L.fiber b)) := by
    ext x
    constructor
    · intro hx
      exact ⟨Φ.equiv b x, hx, (Φ.equiv b).symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      show Φ.equiv b ((Φ.equiv b).symm y) ∈ Λ b
      rw [LinearEquiv.apply_symm_apply]
      exact hy
  rw [hset, ← LinearEquiv.coe_coe, Submodule.span_image, hspan, Submodule.map_top,
    LinearEquiv.range]

/-- Body of `transferLattice_flat`. -/
theorem transferLattice_flat_aux {B : Type*} [TopologicalSpace B] {L' L : d1_LocalSystem B}
    (Φ : L'.FlatIso L) (Λ : ∀ b, Submodule ℤ (L.fiber b))
    (hflat : ∀ b b' (γ : Path.Homotopic.Quotient b b') x, x ∈ Λ b → L.transport γ x ∈ Λ b') :
    ∀ b b' (γ : Path.Homotopic.Quotient b b') x, x ∈ transferLattice Φ Λ b →
      L'.transport γ x ∈ transferLattice Φ Λ b' := by
  intro b b' γ x hx
  show Φ.equiv b' (L'.transport γ x) ∈ Λ b'
  rw [← Φ.flat γ x]
  exact hflat b b' γ _ hx

/-- Body of `transfer_effective`. -/
theorem transfer_effective_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B : Type*} [TopologicalSpace B] [ChartedSpace E B]
    [IsManifold 𝓘(ℂ, E) ω B]
    (V : d1_PolarizedVHS E B) {L' : d1_LocalSystem B} (Φ : L'.FlatIso V.L)
    (heff : ∀ b, V.F 0 b = ⊤) :
    ∀ b, (V.transfer Φ).F 0 b = ⊤ := by
  intro b
  show (V.F 0 b).comap (Φ.cEquiv b).toLinearMap = ⊤
  rw [heff b, Submodule.comap_top]

/-- Body of `transferCompare_filtration`. -/
theorem transferCompare_filtration_aux {F : g34h_PrymFamily}
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)} {s : marked_smoothing_domain W → F.S}
    (D : MarkedDiagonalIntegralDataOf F W s) {L' : d1_LocalSystem (boundary_punctured 17)}
    (Φ : L'.FlatIso D.variation.L) (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
    ((D.variation.transfer Φ).F 1 b).map ((transferCompare D Φ b hb).toLinearMap.baseChange ℂ) =
      b60c_F (F.fiber (s ⟨_, D.chart_mem b hb⟩)) := by
  rw [← D.compare_filtration b hb]
  show ((D.variation.F 1 b).comap ((Φ.equiv b).toLinearMap.baseChange ℂ)).map
      (((D.compare b hb).toLinearMap ∘ₗ (Φ.equiv b).toLinearMap).baseChange ℂ) = _
  rw [LinearMap.baseChange_comp, Submodule.map_comp,
    Submodule.map_comap_eq_of_surjective]
  exact (Φ.cEquiv b).surjective

/-- Body of `transferCompare_polarization`. -/
theorem transferCompare_polarization_aux {F : g34h_PrymFamily}
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)} {s : marked_smoothing_domain W → F.S}
    (D : MarkedDiagonalIntegralDataOf F W s) {L' : d1_LocalSystem (boundary_punctured 17)}
    (Φ : L'.FlatIso D.variation.L) (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re)
    (x y : L'.fiber b) :
    let P := F
    let k := s ⟨_, D.chart_mem b hb⟩
    (D.variation.transfer Φ).Q b x y =
      polarizationForm (torusCohomology_cupProductOf (P.fiber k).X) (P.nondegenerate k)
        (transferCompare D Φ b hb x) (transferCompare D Φ b hb y) :=
  D.compare_polarization b hb (Φ.equiv b x) (Φ.equiv b y)

/-- Body of `transferCompare_integral`. -/
theorem transferCompare_integral_aux {F : g34h_PrymFamily}
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)} {s : marked_smoothing_domain W → F.S}
    (D : MarkedDiagonalIntegralDataOf F W s) {L' : d1_LocalSystem (boundary_punctured 17)}
    (Φ : L'.FlatIso D.variation.L) (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re)
    (x : L'.fiber b) :
    x ∈ transferLattice Φ D.lattice b ↔
      ∀ l, ∃ m : ℤ, b63g4_periodEval (F.fiber (s ⟨_, D.chart_mem b hb⟩)).X l
        (transferCompare D Φ b hb x) = (m : ℚ) :=
  D.compare_integral b hb (Φ.equiv b x)

set_option maxHeartbeats 400000 in
/-- Body of `pinTransfer_flat_quadratic_action`. -/
theorem pinTransfer_flat_quadratic_action_aux (P : G34SlitComparisonPin)
    {L' : d1_LocalSystem (boundary_punctured 17)}
    (Φ : L'.FlatIso (MarkedPhiPoweredTransportSplit.rootData P.data).variation.L) :
    ∃ A : ∀ b, Module.End ℚ (L'.fiber b),
      (∀ {b d} (p : Path.Homotopic.Quotient b d) x,
        L'.transport p (A b x) = A d (L'.transport p x)) ∧
      ∀ b (hb : ∀ j, 0 < (b.val j).re) x,
        transferCompare (MarkedPhiPoweredTransportSplit.rootData P.data) Φ b hb (A b x) =
          ((markedPrintedGeometricPrymFamily.toPrymFamily).fiber
            (markedRootPlumbingSelector markedRootPlumbingExponent
              ⟨_, (MarkedPhiPoweredTransportSplit.rootData P.data).chart_mem b hb⟩)).W.J
            (transferCompare (MarkedPhiPoweredTransportSplit.rootData P.data) Φ b hb x) := by
  obtain ⟨A, hA, hJ⟩ := P.flat_quadratic_action
  refine ⟨fun b ↦ (Φ.equiv b).symm.toLinearMap ∘ₗ A b ∘ₗ (Φ.equiv b).toLinearMap, ?_, ?_⟩
  · intro b d p x
    apply (Φ.equiv d).injective
    change Φ.equiv d (L'.transport p ((Φ.equiv b).symm (A b (Φ.equiv b x)))) =
      Φ.equiv d ((Φ.equiv d).symm (A d (Φ.equiv d (L'.transport p x))))
    rw [← Φ.flat p, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, ← Φ.flat p x]
    exact hA p (Φ.equiv b x)
  · intro b hb x
    change (MarkedPhiPoweredTransportSplit.rootData P.data).compare b hb
        (Φ.equiv b ((Φ.equiv b).symm (A b (Φ.equiv b x)))) = _
    rw [LinearEquiv.apply_symm_apply]
    exact hJ b hb (Φ.equiv b x)

end HodgeLean.Papers.G34.G34ActualPinsGeo
