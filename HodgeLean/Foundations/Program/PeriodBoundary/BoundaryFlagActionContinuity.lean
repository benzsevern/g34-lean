module

public import HodgeLean.Foundations.Program.PeriodDomainGeometry

@[expose] public section

/-! # Continuity of varying invertible actions on flags -/
noncomputable section
open Module Set Topology
open scoped TensorProduct
namespace HodgeLean.Foundations.Program
open HodgeBlocks

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
local notation "EV" => EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))

/-- Varying invertible endomorphisms act continuously on varying flags when
both the endomorphisms and their inverses vary continuously in coordinates.
Source: Griffiths--Schmid, Acta Math. 123 (1969), §9; the orthogonal
projection formula for the image of a subspace under an invertible map. -/
theorem boundary_continuous_flag_map {X : Type*} [TopologicalSpace X]
    (A B : X → Module.End ℂ (ℂ ⊗[ℚ] V)) (G : X → d1b_Flag V)
    (hA : Continuous fun x ↦ PeriodDomainGeometryGeo_theta V (A x))
    (hB : Continuous fun x ↦ PeriodDomainGeometryGeo_theta V (B x))
    (hG : Continuous G) (hBA : ∀ x, B x * A x = 1) (hAB : ∀ x, A x * B x = 1) :
    Continuous (Y := d1b_Flag V) (fun x p ↦ (G x p).map (A x)) := by
  refine continuous_induced_rng.mpr (continuous_pi fun p ↦ ?_)
  have hP : Continuous fun x ↦ d1b_proj (G x p) :=
    (continuous_apply p).comp (continuous_induced_rng.mp hG)
  let T : X → (EV →L[ℂ] EV) := fun x ↦
    PeriodDomainGeometryGeo_theta V (A x) * d1b_proj (G x p) *
      PeriodDomainGeometryGeo_theta V (B x)
  have hT : Continuous T := (hA.mul hP).mul hB
  have hidem : ∀ x, T x * T x = T x := by
    intro x
    have h1 : PeriodDomainGeometryGeo_theta V (B x) *
        PeriodDomainGeometryGeo_theta V (A x) = 1 := by
      rw [← map_mul, hBA, map_one]
    have h2 : d1b_proj (G x p) * d1b_proj (G x p) = d1b_proj (G x p) :=
      (Submodule.isIdempotentElem_starProjection _).eq
    dsimp [T]
    calc _ = PeriodDomainGeometryGeo_theta V (A x) *
        (d1b_proj (G x p) * (PeriodDomainGeometryGeo_theta V (B x) *
          PeriodDomainGeometryGeo_theta V (A x)) * d1b_proj (G x p)) *
          PeriodDomainGeometryGeo_theta V (B x) := by simp only [mul_assoc]
      _ = _ := by rw [h1, mul_one, h2]
  have heq : (fun x ↦ d1b_flagEmbedding V (fun p ↦ (G x p).map (A x)) p) =
      fun x ↦ T x * Ring.inverse (PeriodDomainGeometryGeo_idemOp (T x)) := by
    funext x
    exact PeriodDomainGeometryGeo_proj_map (hBA x) (hAB x) (G x p)
  change Continuous fun x ↦ d1b_flagEmbedding V (fun p ↦ (G x p).map (A x)) p
  rw [heq]
  exact PeriodDomainGeometryGeo_continuous_starProjection_idem hT hidem

#print axioms boundary_continuous_flag_map
end HodgeLean.Foundations.Program
