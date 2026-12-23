module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryLiftedSlice

@[expose] public section


/-! # Joint holomorphic frames on the actual simultaneous cover -/
noncomputable section
open Manifold
open scoped UpperHalfPlane ContDiff
namespace HodgeLean.Foundations.Program

/-- Complex coordinates on the product of upper half-planes.
Source: Schmid, Invent. Math. 22 (1973), §4 before (4.12). -/
def boundary_upperDomain (n : ℕ) : TopologicalSpace.Opens (Fin n → ℂ) :=
  ⟨{z | ∀ i, 0 < (z i).im}, by
    convert isOpen_iInter_of_finite (fun i : Fin n ↦
      isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_apply i))) using 1
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rfl⟩

#print axioms boundary_upperDomain

/-- The actual lifted Hodge steps have jointly holomorphic local frames
on the product cover in complex coordinates, in the retained reference fibre.
Source: Griffiths III, Publ. Math. IHES 38 (1970), §1; Schmid, §4. -/
theorem boundary_lifted_joint_holomorphic {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (z₀ : Fin n → ℍ) (p : ℤ) :
    d1_IsHolomorphicFamilyOn (Fin n → ℂ)
      (fun z : boundary_upperDomain n ↦
        boundary_lifted V z₀ (fun j ↦ ⟨z.val j, z.property j⟩) p) Set.univ := by
  letI : LocallyPathConnectedSpace (boundary_upperDomain n) :=
    ChartedSpace.locallyPathConnectedSpace (Fin n → ℂ) _
  let q : C(boundary_upperDomain n, Fin n → ℍ) :=
    ⟨fun z j ↦ ⟨z.val j, z.property j⟩, continuous_pi fun j ↦
      UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff.mpr
        ((continuous_apply j).comp continuous_subtype_val)⟩
  have hq : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
      ((boundary_cover n).comp q) := by
    intro z
    have h : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
        (Subtype.val ∘ ((boundary_cover n).comp q)) z := by
      have h1 : ContDiff ℂ ω (fun w : Fin n → ℂ ↦ fun j ↦
          Complex.exp (2 * Real.pi * Complex.I * w j / (1 : ℝ))) := by fun_prop
      convert! (h1.contMDiff.contMDiffAt.comp z contMDiff_subtype_val.contMDiffAt) using 1
    exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
      (U := boundary_punctured n) ((boundary_cover n).comp q) _ _).mp h
  exact boundary_lifted_curve_holomorphic V q hq z₀ p

#print axioms boundary_lifted_joint_holomorphic
end HodgeLean.Foundations.Program
