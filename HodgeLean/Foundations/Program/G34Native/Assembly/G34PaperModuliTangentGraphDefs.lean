module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliTangentSupportDefs
public import HodgeLean.Foundations.Library.Families.WeilModuliTwistKernelDefs

/-! # The Weil-pair comparison predicate -/

@[expose] public section

open AlgebraicGeometry
open HodgeLean.Foundations.Library.Families.WeilModuli

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentGraph

open G34PaperModuliTangentSupport
open HodgeLean.Foundations.Library.Families.WeilModuliTwistKernel (PairedGraphLifts)

section DeformationComparison

variable {sig N n : ℕ} {δ : Fin (2 * sig) → ℕ} [∀ i, NeZero (δ i)]

local notation "WeilPairFor[" a "," b "]" =>
  WeilPair (QuadraticAlgebra ℤ a b) star sig (2 * sig) (N + 1) n
local notation "Theta" => PolarisedAbelianScheme.ThetaTypeLocally (N := N) (n := n) δ
local notation "PELPair[" a "," b "]" => WeilPairFor[a, b] Theta
local notation "PairWithoutTheta[" a "," b "]" => WeilPairFor[a, b] (fun _ _ _ ↦ True)

/-- Forget the local theta-type property while retaining the Weil structure, symmetric
presenting line, and ordered level.
Source: G34 v1.5 §2.1 and the FLT port at 6e837e75 (2026), `PolarisedAbelianScheme.Satisfying`. -/
abbrev forgetTheta {a b : ℤ} {S : Type} [CommRing S] (u : PELPair[a, b] S) :
    PairWithoutTheta[a, b] S :=
  ⟨⟨u.1.val, True.intro⟩, u.2⟩

variable {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme (2 * sig) (N + 1) n S → Prop}

/-- A family of equivalences from pointed Weil-pair classes to paired graphs,
compatible with pullback along linear maps of coefficient modules.
Source: Lan (2021), *Arithmetic compactifications of PEL-type Shimura varieties*,
Cor. 2.2.4.10–12 (checked against source). -/
def PointedWeilPairGraphComparison (a b : ℤ) (u : WeilPairFor[a, b] Q ℂ) : Prop :=
  ∃ γ : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
      [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V],
      PointedWeilPairClasses u V ≃ PairedGraphLifts sig V,
    ∀ (V W : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
      [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V] [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
      [Module ℂᵐᵒᵖ W] [IsCentralScalar ℂ W] (φ : V →ₗ[ℂ] W)
      (v : PointedWeilPairs u V) (w : PointedWeilPairs u W),
      WeilStructure.IsPullback (TrivSqZeroExt.map φ).toRingHom v.1.2 w.1.2 →
        γ W w.isoClass = (γ V v.isoClass).map φ

/-- A pointed Weil-pair graph comparison gives polarized graph coordinates: compose
each equivalence with the first matrix of the paired graphs, which commutes with
changing coefficients.
Source: G34 v1.5 §2.1 and van Geemen, LNM 1594, §§5.7–5.10, in signed coordinates
(the first graph determines the pair). -/
theorem polarizedGraphCoordinates_of_pairedGraphs (a b : ℤ) (u : PELPair[a, b] ℂ)
    (h : PointedWeilPairGraphComparison a b u) : PolarizedGraphCoordinates a b u := by
  obtain ⟨γ, hmap⟩ := h
  refine ⟨fun V ↦ (γ V).trans PairedGraphLifts.firstMatrix, ?_⟩
  intro V W _ _ _ _ _ _ _ _ _ _ φ v w hpb
  change PairedGraphLifts.firstMatrix (γ W w.isoClass) =
    (PairedGraphLifts.firstMatrix (γ V v.isoClass)).map φ
  rw [hmap V W φ v w hpb, PairedGraphLifts.firstMatrix_map]

#print axioms polarizedGraphCoordinates_of_pairedGraphs

end DeformationComparison

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentGraph
