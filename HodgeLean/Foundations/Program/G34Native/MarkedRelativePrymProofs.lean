module
-- shake: keep-all

public import HodgeLean.Foundations.Program.RelativeSaturatedLattice
public import HodgeLean.Foundations.Program.RelativeTorusVHS
public import HodgeLean.Foundations.Program.TorusCohomologyDescent
public import HodgeLean.Foundations.Program.G34Native.RelativePrymPeriodsChecks
public import HodgeLean.Foundations.Program.G34Native.MarkedUntwistForward

@[expose] public section

noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped BigOperators Matrix CategoryTheory.MonObj UpperHalfPlane TensorProduct

namespace HodgeLean.Foundations.Program.G34Native

set_option maxHeartbeats 400000 in
theorem marked_relative_prym_lattice_aux
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    (s : marked_smoothing_domain W → PrintedCoverIndex)
    (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (marked_smoothing_domain W : Set (Fin 17 → ℂ)))
    (L : b2_LatticeLocalSystem (boundary_punctured 17))
    (a j : ∀ b, Module.End ℤ (L.fiber b))
    (ha : ∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
      L.transport path (a b x) = a c (L.transport path x))
    (hj : ∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
      L.transport path (j b x) = j c (L.transport path x))
    (hcomm : ∀ b x, a b (j b x) = j b (a b x))
    (ambient : ∀ b hb, L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ
      (markedPrintedGeometricPrymFamily.cover (s ⟨_, hmem b hb⟩)).C)
    (hprojector : ∀ b hb x, ambient b hb (a b x) =
      b4_groupEnd ℂ (markedPrintedGeometricPrymFamily.factor
        (s ⟨_, hmem b hb⟩)).coefficient (ambient b hb x)) :
    ∃ (H : b2_LatticeLocalSystem (boundary_punctured 17))
      (e : ∀ b, H.fiber b ≃+ b63l_saturation (LinearMap.range (a b)))
      (J : ∀ b, Module.End ℤ (H.fiber b)),
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : H.fiber b),
        (e c (H.transport path x) : L.fiber c) = L.transport path (e b x : L.fiber b)) ∧
      (∀ b (x : H.fiber b), (e b (J b x) : L.fiber b) = j b (e b x : L.fiber b)) ∧
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : H.fiber b),
        H.transport path (J b x) = J c (H.transport path x)) ∧
      ∃ periods : ∀ b hb, H.fiber b ≃+
          b2_abelianLattice (markedPrintedGeometricPrymFamily.toPrymFamily.fiber
            (s ⟨_, hmem b hb⟩)).X,
        ∀ b hb, periods b hb =
          (e b).trans (selectedFactorPeriodsOfAmbient s r hmem L a ambient hprojector b hb) := by
  obtain ⟨H, e, J, htransport, hoperator, hflat⟩ :=
    latticeLocalSystem_saturatedImage_withOperator L a j ha hj hcomm
  exact ⟨H, e, J, htransport, hoperator, hflat,
    fun b hb ↦ (e b).trans (selectedFactorPeriodsOfAmbient s r hmem L a ambient hprojector b hb),
    fun _ _ ↦ rfl⟩

set_option maxHeartbeats 400000 in
theorem marked_relative_prym_integral_data_aux
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    (s : marked_smoothing_domain W → PrintedCoverIndex)
    (r : ℝ) (hr : 0 < r)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (marked_smoothing_domain W : Set (Fin 17 → ℂ)))
    (H : b2_LatticeLocalSystem (boundary_punctured 17))
    (F : ∀ b, Submodule ℂ (H.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (H.fiber b))
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H F Q)
    (periods : ∀ b hb, H.fiber b ≃+ b2_abelianLattice
      (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s ⟨_, hmem b hb⟩)).X)
    (reference : ℍ)
    (hreference : ∀ k, 0 < ((boundary_cover 17 (fun _ ↦ reference)).val k).re) :
    let V := b2b_vhs (Fin 17 → ℂ) H F Q h
    let P := markedPrintedGeometricPrymFamily.toPrymFamily
    ∃ compare : ∀ b hb, V.L.fiber b ≃ₗ[ℚ] HQ (P.fiber (s ⟨_, hmem b hb⟩)).X 1,
      (∀ b hb (x : b2b_dual (H.fiber b)) l,
        b63g4_periodEval (P.fiber (s ⟨_, hmem b hb⟩)).X (periods b hb l)
          (compare b hb x) = x l) ∧
      (∀ (hF : ∀ b hb, (V.F 1 b).map ((compare b hb).toLinearMap.baseChange ℂ) =
          b60c_F (P.fiber (s ⟨_, hmem b hb⟩)))
        (hQ : ∀ b hb x y,
          let k := s ⟨_, hmem b hb⟩
          V.Q b x y =
            polarizationForm (torusCohomology_cupProductOf (P.fiber k).X) (P.nondegenerate k)
              (compare b hb x) (compare b hb y)),
        ∃ D : MarkedDiagonalIntegralData W s,
          D.radius = r ∧ D.reference = reference ∧ D.variation = V ∧ HEq D.compare compare) := by
  let V := b2b_vhs (Fin 17 → ℂ) H F Q h
  let S := {b : boundary_punctured 17 // ∀ k, 0 < (b.val k).re}
  obtain ⟨compare, Λ, heval, hfg, hspan, hflat, _, hint⟩ := torus_integralCharacters_flat H
    (fun b : S ↦ b.val)
    (fun b ↦ (markedPrintedGeometricPrymFamily.toPrymFamily.fiber
      (s ⟨_, hmem b.val b.property⟩)).X)
    (fun b ↦ periods b.val b.property)
  refine ⟨fun b hb ↦ compare ⟨b, hb⟩, fun b hb ↦ heval ⟨b, hb⟩, ?_⟩
  intro hF hQ
  have heffective (b : boundary_punctured 17) : V.F 0 b = ⊤ := by
    change b2b_filtration (H.fiber b) (F b) 0 = ⊤
    simp only [b2b_filtration, b2b_weightOne, le_refl, if_true]
  let D : MarkedDiagonalIntegralData W s :=
    { radius := r
      radius_pos := hr
      chart_mem := hmem
      variation := V
      weight_one := rfl
      effective := heffective
      lattice := Λ
      lattice_fg := hfg
      lattice_span := hspan
      lattice_flat := hflat
      compare := fun b hb ↦ compare ⟨b, hb⟩
      compare_filtration := hF
      compare_polarization := hQ
      compare_integral := fun b hb ↦ hint ⟨b, hb⟩
      reference := reference
      reference_pos := hreference }
  exact ⟨D, rfl, rfl, rfl, HEq.rfl⟩

end HodgeLean.Foundations.Program.G34Native
