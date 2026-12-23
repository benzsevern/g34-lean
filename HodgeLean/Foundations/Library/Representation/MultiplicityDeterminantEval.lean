module

public import HodgeLean.Foundations.RepFoundations

@[expose] public section

/-! # Multiplicity determinants through an evaluation identification

If a linear map `π : V → Y` intertwines a centralizer element `u` with an endomorphism `a` of `Y`,
and evaluation at a fixed vector `x ∈ σ` followed by `π` identifies the multiplicity space
`M_σ = Hom_G(σ, V)` with an `a`-stable subspace `S ⊆ Y`, then `det(a | S) = det(u | M_σ)`. -/

noncomputable section

namespace HodgeLean.Foundations

set_option maxHeartbeats 400000 in
/-- The determinant of an intertwined endomorphism on a subspace identified with a multiplicity
space by `φ ↦ π (φ x)` is the multiplicity determinant `rfd_det`. Source: Serre, *Linear
representations of finite groups* (1977), §2.6 (the isotypic component of type `σ` is the image of
`σ ⊗ Hom_G(σ, V)`) (citation not checked against the text); `LinearMap.det_conj`. -/
theorem det_restrict_eq_rfd_det_of_eval
    {G V Y : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
    (ρ : Representation ℂ G V) (σ : FDRep ℂ G)
    (u : Module.End ℂ V) (hu : u ∈ Subalgebra.centralizer ℂ (Set.range ρ))
    (π : V →ₗ[ℂ] Y) (a : Module.End ℂ Y) (hπ : π ∘ₗ u = a ∘ₗ π)
    (S : Submodule ℂ Y) (hS : ∀ y ∈ S, a y ∈ S) (x : σ)
    (hinj : Function.Injective fun φ : rfd_mult σ ρ => π (φ.1 x))
    (hrange : ∀ y, y ∈ S ↔ ∃ φ : rfd_mult σ ρ, π (φ.1 x) = y) :
    LinearMap.det (a.restrict hS) = rfd_det σ ρ u hu := by
  let E : rfd_mult σ ρ →ₗ[ℂ] Y :=
    π ∘ₗ (LinearMap.applyₗ (R := ℂ) x) ∘ₗ (rfd_mult σ ρ).subtype
  have hE : ∀ φ : rfd_mult σ ρ, E φ = π (φ.1 x) := fun _ => rfl
  have hEinj : Function.Injective E := hinj
  have hErange : LinearMap.range E = S := by
    ext y
    rw [LinearMap.mem_range, hrange y]
    exact Iff.rfl
  let e : rfd_mult σ ρ ≃ₗ[ℂ] S :=
    (LinearEquiv.ofInjective E hEinj).trans (LinearEquiv.ofEq _ _ hErange)
  have he : ∀ φ : rfd_mult σ ρ, ((e φ : S) : Y) = π (φ.1 x) := fun _ => rfl
  have hconj : a.restrict hS =
      (e : rfd_mult σ ρ →ₗ[ℂ] S) ∘ₗ rfd_multAct σ ρ u hu ∘ₗ
        (e.symm : S →ₗ[ℂ] rfd_mult σ ρ) := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨φ, rfl⟩ := e.surjective y
    apply Subtype.ext
    change a ((e φ : S) : Y) = ((e (rfd_multAct σ ρ u hu (e.symm (e φ))) : S) : Y)
    rw [e.symm_apply_apply, he, he]
    change a (π (φ.1 x)) = π (u (φ.1 x))
    exact (LinearMap.congr_fun hπ (φ.1 x)).symm
  unfold rfd_det
  rw [hconj, LinearMap.det_conj]

#print axioms det_restrict_eq_rfd_det_of_eval

end HodgeLean.Foundations
