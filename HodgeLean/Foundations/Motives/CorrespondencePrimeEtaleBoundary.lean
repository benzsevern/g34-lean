module

public import HodgeLean.Foundations.Motives.CorrespondencePrimePushEtaleNeighbourhood
public import HodgeLean.Foundations.Motives.CorrespondencePrimeComponentOpenBoundary

@[expose] public section

/-! # Original finite etale component coordinates off an ambient algebraic boundary
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual finite etale component coordinates retain an ambient algebraic
boundary whose complement is exactly the selected component open.
Source: Fulton, Intersection Theory, second edition, §1.4, generic degree. -/
theorem positive_degree_component_finite_etale_off_boundary {X Y : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) [IsProper f.left] (w : X.left) (hdeg : 0 < a1p_degree f.left w) :
    ∃ h : a2r_component X w ⟶ a2r_component Y (f.left w),
      h.left ≫ cycleComponentι Y.left (f.left w) = cycleComponentι X.left w ≫ f.left ∧
      ∃ (V : (a2r_component Y (f.left w)).left.Opens) (U : V.toScheme.Opens),
        genericPoint (a2r_component Y (f.left w)).left ∈ V ∧ IsAffineOpen V ∧
        IsFinite (h.left ∣_ V) ∧ Flat (h.left ∣_ V) ∧
        Smooth (V.ι ≫ (a2r_component Y (f.left w)).hom) ∧
        Smooth ((h.left ⁻¹ᵁ V).ι ≫ (a2r_component X w).hom) ∧
        (U : Set V.toScheme).Nonempty ∧ IsAffineOpen U ∧
        IsFinite ((h.left ∣_ V) ∣_ U) ∧ Etale ((h.left ∣_ V) ∣_ U) ∧
        (∀ y : U.toScheme, ((h.left ∣_ V) ∣_ U).finrank y = a1p_degree f.left w) ∧
        ∃ B : Closeds Y.left, (B : Set Y.left) ⊆ closure ({f.left w} : Set Y.left) ∧
          f.left w ∉ B ∧
          ∀ y : cycleComponent Y.left (f.left w),
            cycleComponentι Y.left (f.left w) y ∉ B ↔ y ∈ V.ι ''ᵁ U := by
  obtain ⟨h, hcomm, V, hy, hV, hfin, hflat, hsmY, hsmX,
      U, hUne, hU, hfinU, hEtU, hrank⟩ :=
    positive_degree_component_finite_etale_original_degree f w hdeg
  have hW : (↑(V.ι ''ᵁ U) : Set (a2r_component Y (f.left w)).left).Nonempty := by
    obtain ⟨u, hu⟩ := hUne
    exact ⟨V.ι u, ⟨u, hu, rfl⟩⟩
  obtain ⟨B, hB, hwB, he⟩ := prime_component_open_boundary Y.left (f.left w) (V.ι ''ᵁ U) hW
  exact ⟨h, hcomm, V, U, hy, hV, hfin, hflat, hsmY, hsmX,
    hUne, hU, hfinU, hEtU, hrank, B, hB, hwB, he⟩

end HodgeLean.Foundations.Motives
