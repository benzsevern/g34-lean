module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedRelativePrymProofs

/-! Implications from the flat ambient integral operators and the selected
projector comparisons to marked Prym homology, and from a polarized torus
family with compatible fibre comparisons to the integral VHS on the marked
chart. -/

@[expose] public section

noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped BigOperators Matrix CategoryTheory.MonObj UpperHalfPlane TensorProduct

namespace HodgeLean.Foundations.Program.G34Native

set_option maxHeartbeats 400000 in
/-- Equip the saturated flat homology factor with the selected Prym period markings.
Source: G34 v1.5, Definition 3.2 for the cleared-denominator projector.
The integral construction uses `latticeLocalSystem_saturatedImage_withOperator`
and `selectedFactorPeriodsOfAmbient`. -/
theorem marked_relative_prym_lattice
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
          (e b).trans (selectedFactorPeriodsOfAmbient s r hmem L a ambient hprojector b hb) :=
  marked_relative_prym_lattice_aux s r hmem L a j ha hj hcomm ambient hprojector

set_option maxHeartbeats 400000 in
example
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
          (e b).trans (selectedFactorPeriodsOfAmbient s r hmem L a ambient hprojector b hb) :=
  marked_relative_prym_lattice s r hmem L a j ha hj hcomm ambient hprojector

set_option maxHeartbeats 400000 in
/-- Assemble the marked integral VHS from the polarized torus family and its period comparison.
Source: `b2b_vhs` and `torus_integralCharacters_flat` for the integral assembly.
G34 v1.5, Lemma 8.2 gives the local monodromy after base change as chart context. -/
theorem marked_relative_prym_integral_data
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
          D.radius = r ∧ D.reference = reference ∧ D.variation = V ∧ HEq D.compare compare) :=
  marked_relative_prym_integral_data_aux s r hr hmem H F Q h periods reference hreference

set_option maxHeartbeats 400000 in
example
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
          D.radius = r ∧ D.reference = reference ∧ D.variation = V ∧ HEq D.compare compare) :=
  marked_relative_prym_integral_data s r hr hmem H F Q h periods reference hreference

end HodgeLean.Foundations.Program.G34Native
