module

public import HodgeLean.Foundations.Motives.CorrespondenceFiniteFlatNeighbourhood
public import HodgeLean.Foundations.Motives.CorrespondenceOpenCycles
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ClosedImmersion.ResidueField

@[expose] public section

/-! # The original generic degree on the actual component factorization
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual map between reduced prime components carries generic point to generic point. -/
theorem component_factor_genericPoint {X Y : Over (Spec ↧ℂ)}
    (f : X ⟶ Y) (w : X.left)
    (h : a2r_component X w ⟶ a2r_component Y (f.left w))
    (hcomm : h.left ≫ cycleComponentι Y.left (f.left w) = cycleComponentι X.left w ≫ f.left) :
    h.left (genericPoint (a2r_component X w).left) =
      genericPoint (a2r_component Y (f.left w)).left := by
  apply (cycleComponentι Y.left (f.left w)).isClosedEmbedding.injective
  change (h.left ≫ cycleComponentι Y.left (f.left w))
    (genericPoint (a2r_component X w).left) =
      cycleComponentι Y.left (f.left w) (genericPoint (a2r_component Y (f.left w)).left)
  rw [hcomm, Scheme.Hom.comp_apply]
  change f.left (cycleComponentι X.left w (genericPoint (cycleComponent X.left w))) =
    cycleComponentι Y.left (f.left w) (genericPoint (cycleComponent Y.left (f.left w)))
  rw [a3m_cycleComponentι_genericPoint, a3m_cycleComponentι_genericPoint]

/-- Factoring through the reduced source and image components preserves the original residue-field degree. -/
theorem component_factor_degree {X Y : Over (Spec ↧ℂ)}
    (f : X ⟶ Y) (w : X.left)
    (h : a2r_component X w ⟶ a2r_component Y (f.left w))
    (hcomm : h.left ≫ cycleComponentι Y.left (f.left w) = cycleComponentι X.left w ≫ f.left) :
    a1p_degree h.left (genericPoint (a2r_component X w).left) = a1p_degree f.left w := by
  change a1p_degree h.left (genericPoint (cycleComponent X.left w)) = _
  have hs : a1p_degree (cycleComponentι X.left w) (genericPoint (cycleComponent X.left w)) = 1 :=
    a1x_degree_eq_one_of_surjective _ _ (IsClosedImmersion.residueFieldMap_surjective _)
  have ht (a : cycleComponent Y.left (f.left w)) :
      a1p_degree (cycleComponentι Y.left (f.left w)) a = 1 :=
    a1x_degree_eq_one_of_surjective _ _ (IsClosedImmersion.residueFieldMap_surjective _)
  have he := congrArg (fun g : cycleComponent X.left w ⟶ Y.left =>
    a1p_degree g (genericPoint (cycleComponent X.left w))) hcomm
  rw [a1p_degree_comp, a1p_degree_comp, ht, hs,
    a3m_cycleComponentι_genericPoint, one_mul, mul_one] at he
  exact he

/-- The finite flat component neighbourhood retains the original proper pushforward degree.
Source: Fulton, Intersection Theory, second edition, §1.4 and Proposition 1.7. -/
theorem positive_degree_component_finite_flat_original_degree {X Y : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) [IsProper f.left] (w : X.left) (hdeg : 0 < a1p_degree f.left w) :
    ∃ h : a2r_component X w ⟶ a2r_component Y (f.left w),
      h.left ≫ cycleComponentι Y.left (f.left w) = cycleComponentι X.left w ≫ f.left ∧
      ∃ V : (a2r_component Y (f.left w)).left.Opens,
        genericPoint (a2r_component Y (f.left w)).left ∈ V ∧ IsAffineOpen V ∧
          IsFinite (h.left ∣_ V) ∧ Flat (h.left ∣_ V) ∧
          IsAffineOpen (h.left ⁻¹ᵁ V) ∧ (h.left.app V).hom.Finite ∧
          ∃ hx : genericPoint (a2r_component X w).left ∈ h.left ⁻¹ᵁ V,
            a1p_degree (h.left ∣_ V)
              (⟨genericPoint (a2r_component X w).left, hx⟩ : (h.left ⁻¹ᵁ V).toScheme) =
              a1p_degree f.left w := by
  obtain ⟨h, hcomm, V, hy, hV, hfin, hflat, haff, happ⟩ :=
    positive_degree_component_finite_flat_affine f w hdeg
  have hx : genericPoint (a2r_component X w).left ∈ h.left ⁻¹ᵁ V := by
    change h.left (genericPoint (a2r_component X w).left) ∈ V
    rw [component_factor_genericPoint f w h hcomm]
    exact hy
  refine ⟨h, hcomm, V, hy, hV, hfin, hflat, haff, happ, hx, ?_⟩
  exact (degree_morphismRestrict h.left V
    (⟨genericPoint (a2r_component X w).left, hx⟩ : (h.left ⁻¹ᵁ V).toScheme)).trans
      (component_factor_degree f w h hcomm)

end HodgeLean.Foundations.Motives
