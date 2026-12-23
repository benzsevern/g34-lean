module
-- shake: keep-all

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryJointLiftedPeriod
import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryHolomorphicFamilyIdentityProofs
import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryUntwistDescent

@[expose] public section

noncomputable section
open scoped TensorProduct UpperHalfPlane

namespace HodgeLean.Foundations.Program

theorem boundary_flat_preserves_filtration_of_open_aux
    {n : ℕ} (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (J : ∀ b, Module.End ℚ (V.L.fiber b))
    (hJ : ∀ {b c} (γ : Path.Homotopic.Quotient b c) (x : V.L.fiber b),
      V.L.transport γ (J b x) = J c (V.L.transport γ x))
    (p : ℤ) (S : Set (boundary_punctured n)) (hS : IsOpen S) (hne : S.Nonempty)
    (hpres : ∀ b ∈ S, ∀ x ∈ V.F p b, (J b).baseChange ℂ x ∈ V.F p b) :
    ∀ b, ∀ x ∈ V.F p b, (J b).baseChange ℂ x ∈ V.F p b := by
  let z₀ : Fin n → ℍ := fun _ ↦ default
  let lift : (Fin n → ℍ) → boundary_upperDomain n :=
    fun z ↦ ⟨fun j ↦ (z j : ℂ), fun j ↦ (z j).im_pos⟩
  let up : boundary_upperDomain n → (Fin n → ℍ) :=
    fun z j ↦ ⟨z.val j, z.property j⟩
  have hlift (z : Fin n → ℍ) : up (lift z) = z := by
    funext j
    exact UpperHalfPlane.ext rfl
  let q := fun z ↦ boundary_cover n (up z)
  have hq : Continuous q := by
    apply (boundary_cover n).continuous.comp
    exact continuous_pi fun j ↦
      UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff.mpr
        ((continuous_apply j).comp continuous_subtype_val)
  have hsurj : Function.Surjective q := fun b ↦
    ⟨lift (boundary_principalLift b), by
      change boundary_cover n (up (lift (boundary_principalLift b))) = b
      rw [hlift, boundary_cover_principalLift]⟩
  have hc : IsPreconnected (Set.univ : Set (boundary_upperDomain n)) := by
    have hcont : Continuous lift :=
      (continuous_pi fun j ↦ UpperHalfPlane.continuous_coe.comp (continuous_apply j)).subtype_mk _
    have hrange : Set.range lift = Set.univ := Set.range_eq_univ.mpr fun z ↦
      ⟨up z, Subtype.ext rfl⟩
    rw [← hrange]
    exact isPreconnected_range hcont
  let P := fun z : boundary_upperDomain n ↦ boundary_lifted V z₀ (up z) p
  let A := (J (boundary_cover n z₀)).baseChange ℂ
  have hP := boundary_lifted_joint_holomorphic V z₀ p
  have htransport (z : boundary_upperDomain n) :
      ((P z).map A ≤ P z) ↔ ∀ x ∈ V.F p (q z), (J (q z)).baseChange ℂ x ∈ V.F p (q z) := by
    let γ : Path.Homotopic.Quotient (q z) (boundary_cover n z₀) :=
      Path.Homotopic.Quotient.mk
        ((PathConnectedSpace.somePath (up z) z₀).map (boundary_cover n).continuous)
    let e := LinearEquiv.baseChange ℚ ℂ _ _ (V.L.transport γ)
    have hcomm (x : V.L.cFiber (q z)) : e ((J (q z)).baseChange ℂ x) = A (e x) := by
      induction x using TensorProduct.inductionOn with
      | tmul a x =>
        simp only [e, A, LinearMap.baseChange_tmul, LinearEquiv.baseChange_tmul, hJ γ x]
      | add x y hx hy => simp only [map_add, hx, hy]
    have hPz : P z = (V.F p (q z)).map e.toLinearMap := rfl
    rw [hPz]
    constructor
    · intro h x hx
      have him : A (e x) ∈ (V.F p (q z)).map e.toLinearMap :=
        h (Submodule.mem_map.mpr ⟨e x, Submodule.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩)
      rw [← hcomm x] at him
      obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp him
      exact (e.injective he) ▸ hy
    · intro h _ hy
      obtain ⟨_, hy', rfl⟩ := Submodule.mem_map.mp hy
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy'
      exact Submodule.mem_map.mpr ⟨_, h x hx, hcomm x⟩
  have hseed : (q ⁻¹' S).Nonempty := by
    obtain ⟨b, hb⟩ := hne
    obtain ⟨z, rfl⟩ := hsurj b
    exact ⟨z, hb⟩
  have hstable := BoundaryHolomorphicFamilyIdentityProofs.mapped_le_of_open
    A P P Set.univ (q ⁻¹' S) isOpen_univ hc (hS.preimage hq) hseed
    (Set.subset_univ _) hP hP (fun z hz ↦ (htransport z).2 (hpres (q z) hz))
  intro b
  obtain ⟨z, rfl⟩ := hsurj b
  exact (htransport z).1 (hstable z (Set.mem_univ _))

#print axioms boundary_flat_preserves_filtration_of_open_aux

end HodgeLean.Foundations.Program
