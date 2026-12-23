module
-- shake: keep-all

public import HodgeLean.Foundations.Library.BaseChange.ChartKernel

@[expose] public section

/-! # Scalar extension of a cycles-modulo-boundaries quotient -/

noncomputable section
open scoped TensorProduct
namespace HodgeLean.Foundations.Library.BaseChange
universe uR uA u₀ u₁ u₂

theorem cohomology_flat_baseChange_equiv_aux
    {R : Type uR} {A : Type uA} {C₀ : Type u₀} {C₁ : Type u₁} {C₂ : Type u₂} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup C₀] [AddCommGroup C₁] [AddCommGroup C₂]
    [Module R C₀] [Module R C₁] [Module R C₂] [Module.Flat R A]
    (d : C₀ →ₗ[R] C₁) (e : C₁ →ₗ[R] C₂) (hd : e.comp d = 0) :
    Nonempty
      ((A ⊗[R] (LinearMap.ker e ⧸
          (LinearMap.range d).comap (LinearMap.ker e).subtype)) ≃ₗ[A]
        (LinearMap.ker (e.baseChange A) ⧸
          (LinearMap.range (d.baseChange A)).comap (LinearMap.ker (e.baseChange A)).subtype)) := by
  let cycles := LinearMap.ker e
  let boundaries := (LinearMap.range d).comap cycles.subtype
  let cyclesA := LinearMap.ker (e.baseChange A)
  let boundariesA := (LinearMap.range (d.baseChange A)).comap cyclesA.subtype
  have he := Module.Flat.lTensor_exact A e.exact_subtype_ker_map
  -- The chart kernel comparison uses a common universe for the two terms.
  -- Construct the same map directly for the independent universes here.
  let cyclesMap : A ⊗[R] cycles →ₗ[A] cyclesA :=
    (cycles.subtype.baseChange A).codRestrict cyclesA
      (fun x => LinearMap.mem_ker.mpr ((he _).mpr ⟨x, rfl⟩))
  have hi := Module.Flat.lTensor_preserves_injective_linearMap
    cycles.subtype cycles.subtype_injective (M := A)
  let cyclesEquiv : A ⊗[R] cycles ≃ₗ[A] cyclesA :=
    LinearEquiv.ofBijective cyclesMap ⟨fun _ _ h => hi (congrArg Subtype.val h), by
      intro y
      obtain ⟨x, hx⟩ := (he y.val).mp (LinearMap.mem_ker.mp y.property)
      exact ⟨x, Subtype.ext hx⟩⟩
  let incoming : C₀ →ₗ[R] cycles :=
    d.codRestrict cycles (fun x => LinearMap.mem_ker.mpr (LinearMap.congr_fun hd x))
  have hincoming : LinearMap.range incoming = boundaries := by
    ext y
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, congrArg Subtype.val hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, Subtype.ext hx⟩
  let quotientMap := boundaries.mkQ.baseChange A
  have hsurj : Function.Surjective quotientMap :=
    LinearMap.lTensor_surjective A (Submodule.mkQ_surjective boundaries)
  have hker : LinearMap.ker quotientMap = LinearMap.range (incoming.baseChange A) := by
    have hex : Function.Exact incoming boundaries.mkQ :=
      LinearMap.exact_iff.mpr ((Submodule.ker_mkQ boundaries).trans hincoming.symm)
    have hexA := lTensor_exact A hex (Submodule.mkQ_surjective boundaries)
    ext x
    exact hexA x
  have hcomp : cycles.subtype.baseChange A ∘ₗ incoming.baseChange A = d.baseChange A := by
    rw [← LinearMap.baseChange_comp]
    rfl
  have happly (x : A ⊗[R] C₀) :
      (cyclesEquiv (incoming.baseChange A x)).val = d.baseChange A x :=
    LinearMap.congr_fun hcomp x
  have hboundaries :
      (LinearMap.ker quotientMap).map cyclesEquiv.toLinearMap = boundariesA := by
    rw [hker]
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, (happly x).symm⟩
    · rintro ⟨x, hx⟩
      exact ⟨incoming.baseChange A x, ⟨x, rfl⟩, Subtype.ext ((happly x).trans hx)⟩
  exact ⟨(quotientMap.quotKerEquivOfSurjective hsurj).symm.trans
    (Submodule.Quotient.equiv _ _ cyclesEquiv hboundaries)⟩

#print axioms cohomology_flat_baseChange_equiv_aux

end HodgeLean.Foundations.Library.BaseChange
