module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedRelativePrymTorusProofs

/-! Implications from the ambient polarized family and flat scaled retraction to the relative
Prym torus, and from compatible ambient markings to its filtration and form comparisons.
The ambient family and its marked comparisons are inputs. -/

noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped BigOperators CategoryTheory.MonObj UpperHalfPlane TensorProduct

namespace HodgeLean.Foundations.Program.G34Native

local notation "Family" => markedPrintedGeometricPrymFamily.toPrymFamily
local notation "Cover" => markedPrintedGeometricPrymFamily.cover
local notation "Factor" => markedPrintedGeometricPrymFamily.factor

set_option maxHeartbeats 400000 in
/-- Restrict a polarized family along flat lattice maps whose composite is a nonzero scalar.
Source: Deligne, Théorie de Hodge II, §4.4; Birkenhake–Lange, Complex Abelian Varieties, §§5.3, 12.1. -/
public theorem b2_polarizedFamily_of_scaledRetraction
    {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace B] [ChartedSpace E B]
    (L H : b2_LatticeLocalSystem B)
    (i : ∀ b, H.fiber b →+ L.fiber b)
    (FL : ∀ b, Submodule ℂ (L.cFiber b))
    (QL : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (p : ∀ b, L.fiber b →+ H.fiber b)
    (n : B → ℕ)
    (hn : ∀ b, n b ≠ 0)
    (hsplit : ∀ b x, p b (i b x) = n b • x)
    (hi : ∀ {b c} (path : Path.Homotopic.Quotient b c) x,
      L.transport path (i b x) = i c (H.transport path x))
    (hp : ∀ {b c} (path : Path.Homotopic.Quotient b c) x,
      H.transport path (p b x) = p c (L.transport path x))
    (hL : b2_IsPolarizedTorusFamily E L FL QL)
    (hpres : ∀ b, FL b ≤ (FL b).comap (b2_cplxMap ((i b).comp (p b))))
    : b2_IsPolarizedTorusFamily E H
      (fun b ↦ (FL b).comap (b2_cplxMap (i b)))
      (fun b ↦ (QL b).compl₁₂ (i b).toIntLinearMap (i b).toIntLinearMap) :=
  b2_polarizedFamily_of_scaledRetraction_aux L H i FL QL p n hn hsplit hi hp hL hpres

set_option maxHeartbeats 400000 in
example
    {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace B] [ChartedSpace E B]
    (L H : b2_LatticeLocalSystem B)
    (i : ∀ b, H.fiber b →+ L.fiber b)
    (FL : ∀ b, Submodule ℂ (L.cFiber b))
    (QL : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (p : ∀ b, L.fiber b →+ H.fiber b)
    (n : B → ℕ)
    (hn : ∀ b, n b ≠ 0)
    (hsplit : ∀ b x, p b (i b x) = n b • x)
    (hi : ∀ {b c} (path : Path.Homotopic.Quotient b c) x,
      L.transport path (i b x) = i c (H.transport path x))
    (hp : ∀ {b c} (path : Path.Homotopic.Quotient b c) x,
      H.transport path (p b x) = p c (L.transport path x))
    (hL : b2_IsPolarizedTorusFamily E L FL QL)
    (hpres : ∀ b, FL b ≤ (FL b).comap (b2_cplxMap ((i b).comp (p b))))
    : b2_IsPolarizedTorusFamily E H
      (fun b ↦ (FL b).comap (b2_cplxMap (i b)))
      (fun b ↦ (QL b).compl₁₂ (i b).toIntLinearMap (i b).toIntLinearMap) :=
  b2_polarizedFamily_of_scaledRetraction L H i FL QL p n hn hsplit hi hp hL hpres

set_option maxHeartbeats 400000 in
/-- Identify the restricted filtration in the selected integral marking.
Source: CurveFactorData.filtration and b2a_cplxMap_comp; Birkenhake–Lange, Complex Abelian Varieties, §12.1. -/
public theorem marked_selectedFactor_filtration_pullback
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    (s : marked_smoothing_domain W → PrintedCoverIndex)
    (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (marked_smoothing_domain W : Set (Fin 17 → ℂ)))
    (L H : b2_LatticeLocalSystem (boundary_punctured 17))
    (i : ∀ b, H.fiber b →+ L.fiber b)
    (ambient : ∀ b hb, L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ
      (Cover (s ⟨_, hmem b hb⟩)).C)
    (e : ∀ b hb, H.fiber b ≃+
      (Factor (s ⟨_, hmem b hb⟩)).lattice (Cover (s ⟨_, hmem b hb⟩)))
    (hinclude : ∀ b hb x, ambient b hb (i b x) = (e b hb x : _))
    (FL : ∀ b, Submodule ℂ (L.cFiber b))
    (hFL : ∀ b hb, FL b =
      (b3_periodF ℂ (Cover (s ⟨_, hmem b hb⟩)).C).comap
        (b2_cplxMap (ambient b hb).toAddEquiv.toAddMonoidHom))
    : ∀ b hb,
      let k := s ⟨_, hmem b hb⟩
      (FL b).comap (b2_cplxMap (i b)) =
        ((Factor k).filtration (Cover k)).comap (b2_cplxMap (e b hb).toAddMonoidHom) :=
  marked_selectedFactor_filtration_pullback_aux s r hmem L H i ambient e hinclude FL hFL

set_option maxHeartbeats 400000 in
example
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    (s : marked_smoothing_domain W → PrintedCoverIndex)
    (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (marked_smoothing_domain W : Set (Fin 17 → ℂ)))
    (L H : b2_LatticeLocalSystem (boundary_punctured 17))
    (i : ∀ b, H.fiber b →+ L.fiber b)
    (ambient : ∀ b hb, L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ
      (Cover (s ⟨_, hmem b hb⟩)).C)
    (e : ∀ b hb, H.fiber b ≃+
      (Factor (s ⟨_, hmem b hb⟩)).lattice (Cover (s ⟨_, hmem b hb⟩)))
    (hinclude : ∀ b hb x, ambient b hb (i b x) = (e b hb x : _))
    (FL : ∀ b, Submodule ℂ (L.cFiber b))
    (hFL : ∀ b hb, FL b =
      (b3_periodF ℂ (Cover (s ⟨_, hmem b hb⟩)).C).comap
        (b2_cplxMap (ambient b hb).toAddEquiv.toAddMonoidHom))
    : ∀ b hb,
      let k := s ⟨_, hmem b hb⟩
      (FL b).comap (b2_cplxMap (i b)) =
        ((Factor k).filtration (Cover k)).comap (b2_cplxMap (e b hb).toAddMonoidHom) :=
  marked_selectedFactor_filtration_pullback s r hmem L H i ambient e hinclude FL hFL

set_option maxHeartbeats 400000 in
/-- Identify the restricted integral form in the selected integral marking.
Source: projectorQ and CurveFactorData.intersection; Birkenhake–Lange, Complex Abelian Varieties, §§5.3, 12.1. -/
public theorem marked_selectedFactor_form_pullback
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    (s : marked_smoothing_domain W → PrintedCoverIndex)
    (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (marked_smoothing_domain W : Set (Fin 17 → ℂ)))
    (L H : b2_LatticeLocalSystem (boundary_punctured 17))
    (i : ∀ b, H.fiber b →+ L.fiber b)
    (ambient : ∀ b hb, L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ
      (Cover (s ⟨_, hmem b hb⟩)).C)
    (e : ∀ b hb, H.fiber b ≃+
      (Factor (s ⟨_, hmem b hb⟩)).lattice (Cover (s ⟨_, hmem b hb⟩)))
    (hinclude : ∀ b hb x, ambient b hb (i b x) = (e b hb x : _))
    (QL : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (hQL : ∀ b hb, QL b =
      ((Factor (s ⟨_, hmem b hb⟩)).intersection).compl₁₂
        (ambient b hb).toLinearMap (ambient b hb).toLinearMap)
    : ∀ b hb,
      let k := s ⟨_, hmem b hb⟩
      (QL b).compl₁₂ (i b).toIntLinearMap (i b).toIntLinearMap =
        (projectorQ (b4_groupEnd ℂ (C := (Cover k).C) (Factor k).coefficient)
        (Factor k).denominator (Factor k).intersection).compl₁₂
          (e b hb).toIntLinearEquiv.toLinearMap (e b hb).toIntLinearEquiv.toLinearMap :=
  marked_selectedFactor_form_pullback_aux s r hmem L H i ambient e hinclude QL hQL

set_option maxHeartbeats 400000 in
example
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    (s : marked_smoothing_domain W → PrintedCoverIndex)
    (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (marked_smoothing_domain W : Set (Fin 17 → ℂ)))
    (L H : b2_LatticeLocalSystem (boundary_punctured 17))
    (i : ∀ b, H.fiber b →+ L.fiber b)
    (ambient : ∀ b hb, L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ
      (Cover (s ⟨_, hmem b hb⟩)).C)
    (e : ∀ b hb, H.fiber b ≃+
      (Factor (s ⟨_, hmem b hb⟩)).lattice (Cover (s ⟨_, hmem b hb⟩)))
    (hinclude : ∀ b hb x, ambient b hb (i b x) = (e b hb x : _))
    (QL : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (hQL : ∀ b hb, QL b =
      ((Factor (s ⟨_, hmem b hb⟩)).intersection).compl₁₂
        (ambient b hb).toLinearMap (ambient b hb).toLinearMap)
    : ∀ b hb,
      let k := s ⟨_, hmem b hb⟩
      (QL b).compl₁₂ (i b).toIntLinearMap (i b).toIntLinearMap =
        (projectorQ (b4_groupEnd ℂ (C := (Cover k).C) (Factor k).coefficient)
        (Factor k).denominator (Factor k).intersection).compl₁₂
          (e b hb).toIntLinearEquiv.toLinearMap (e b hb).toIntLinearEquiv.toLinearMap :=
  marked_selectedFactor_form_pullback s r hmem L H i ambient e hinclude QL hQL

end HodgeLean.Foundations.Program.G34Native
