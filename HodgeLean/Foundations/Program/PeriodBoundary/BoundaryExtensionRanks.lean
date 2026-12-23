module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryDescendedUntwistHolomorphic

@[expose] public section


/-! # Density and rank retention for continuous flag extensions -/
noncomputable section
open Topology
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

/-- Every point of the unit polydisc is approached by points with all
coordinates nonzero, including at intersections of coordinate divisors.
Source: Bourbaki, General Topology, ch. I, §4, density in finite products. -/
theorem boundary_punctured_dense_in_polydisc (n : ℕ) :
    {u : Fin n → ℂ | ∀ j, ‖u j‖ < 1} ⊆ closure (boundary_punctured n : Set (Fin n → ℂ)) := by
  let Ω : Set (Fin n → ℂ) := {u | ∀ j, ‖u j‖ < 1}
  let D : Set (Fin n → ℂ) := Set.pi Set.univ (fun _ ↦ ({0}ᶜ : Set ℂ))
  have hD : Dense D := dense_pi Set.univ (fun _ _ ↦ dense_compl_singleton (0 : ℂ))
  have hΩ : IsOpen Ω := by
    simpa only [Ω, Set.setOf_forall] using
      isOpen_iInter_of_finite (fun j : Fin n ↦
        isOpen_lt (continuous_apply j).norm continuous_const)
  have heq : Ω ∩ D = (boundary_punctured n : Set (Fin n → ℂ)) := by
    ext u
    constructor
    · rintro ⟨hu, hDu⟩
      intro j
      have hj : u j ≠ 0 := by
        simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hDu j (Set.mem_univ j)
      exact ⟨norm_pos_iff.mpr hj, hu j⟩
    · intro hu
      refine ⟨fun j ↦ (hu j).2, ?_⟩
      intro j _
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using
        norm_pos_iff.mp (hu j).1
  simpa only [heq] using hD.open_subset_closure_inter hΩ

#print axioms boundary_punctured_dense_in_polydisc

/-- The projection topology distinguishes flags, since every subspace is
determined by its orthogonal projection.
Source: Griffiths--Harris, Principles of Algebraic Geometry, ch. 1, §5. -/
theorem boundary_flag_t2Space
    {H : Type*} [AddCommGroup H] [Module ℚ H] [Module.Finite ℚ H] :
    T2Space (d1b_Flag H) := by
  have he : IsEmbedding (d1b_flagEmbedding H) := by
    refine ⟨IsInducing.induced _, ?_⟩
    intro G G' h
    funext p
    exact PeriodDomainGeometryGeo_proj_injective (congrFun h p)
  exact he.t2Space

#print axioms boundary_flag_t2Space

/-- A continuous extension of a compact-dual-valued map still lies in the
same compact dual wherever the original domain is dense. In particular,
all ranks and isotropy relations persist.
Source: Bourbaki, General Topology, ch. I, §4, preservation of values in
a compact subset of a Hausdorff space under limits. -/
theorem boundary_continuous_extension_mem_compactDual
    {H : Type*} [AddCommGroup H] [Module ℚ H] [Module.Finite ℚ H]
    {X : Type*} [TopologicalSpace X]
    (w : ℤ) (Q : LinearMap.BilinForm ℚ H) (f : ℤ → ℕ)
    {I S : Set X} (hIS : I ⊆ S) (hd : S ⊆ closure I)
    (Ψ : X → d1b_Flag H) (hΨ : ContinuousOn Ψ S)
    (hI : Set.MapsTo Ψ I (d1b_CompactDual w Q f)) :
    Set.MapsTo Ψ S (d1b_CompactDual w Q f) := by
  letI : T2Space (d1b_Flag H) := boundary_flag_t2Space
  have hc : IsClosed (d1b_CompactDual w Q f) := (d1b_isCompact_compactDual w Q f).isClosed
  intro x hx
  rw [← hc.closure_eq]
  exact ((hΨ x hx).mono hIS).mem_closure (hd hx) hI

#print axioms boundary_continuous_extension_mem_compactDual

/-- Any continuous extension of the specified descended untwist retains
all reference ranks; rank retention requires no further asymptotic input.
Source: Schmid, Invent. Math. 22 (1973), §4, compact-dual-valued extension
in (4.12); compactness of fixed-rank flag manifolds. -/
theorem boundary_continuous_descendedUntwist_finrank {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1))
    (Ψ : (Fin n → ℂ) → d1b_Flag (V.L.fiber (boundary_cover n z₀)))
    (hΨ : ContinuousOn Ψ {u | ∀ j, ‖u j‖ < 1})
    (heq : ∀ u : boundary_punctured n, Ψ u = boundary_descendedUntwist V z₀ u) :
    ∀ u, (∀ j, ‖u j‖ < 1) → ∀ p,
      Module.finrank ℂ (Ψ u p) = Module.finrank ℂ (V.F p (boundary_cover n z₀)) := by
  have hIS : (boundary_punctured n : Set (Fin n → ℂ)) ⊆ {u | ∀ j, ‖u j‖ < 1} :=
    fun u hu j ↦ (hu j).2
  have hI : Set.MapsTo Ψ (boundary_punctured n : Set (Fin n → ℂ))
      (d1b_CompactDual V.weight (V.Q (boundary_cover n z₀))
        (d1_hodgeNumbers V (boundary_cover n z₀))) := by
    intro u hu
    change Ψ (⟨u, hu⟩ : boundary_punctured n) ∈ _
    rw [heq ⟨u, hu⟩]
    exact boundary_descendedUntwist_mem_compactDual V z₀ hT ⟨u, hu⟩
  have hmem := boundary_continuous_extension_mem_compactDual V.weight
    (V.Q (boundary_cover n z₀)) (d1_hodgeNumbers V (boundary_cover n z₀))
    hIS (boundary_punctured_dense_in_polydisc n) Ψ hΨ hI
  exact fun u hu p ↦ (hmem hu).2 p

#print axioms boundary_continuous_descendedUntwist_finrank
end HodgeLean.Foundations.Program
