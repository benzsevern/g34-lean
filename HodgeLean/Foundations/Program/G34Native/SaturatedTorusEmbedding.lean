module

public import HodgeLean.Foundations.Program.G34Native.SaturatedProjectorHodge

@[expose] public section

/-! # The saturated factor is the embedded torus image -/

noncomputable section
open scoped TensorProduct
namespace HodgeLean.Foundations.Program.G34Native
variable {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
variable (a : Λ →+ Λ) (N : ℕ) (ha : ∀ x, a (a x) = N • a x)
variable (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
  (haF : F ≤ F.comap (b2_cplxMap a))

/-- The inclusion from the saturated projector torus to the ambient torus.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §§5.3, 12.1. -/
def saturatedTorusInclusion :
    b2_torus (projectorLattice a N)
      (F.comap (b2_cplxMap (projectorLattice a N).subtype.toAddMonoidHom)) →+
        b2_torus Λ F :=
  b2_torusHom _ F (projectorLattice a N).subtype.toAddMonoidHom le_rfl

include ha in
/-- The scaled projector acts by its denominator on the complexified saturated image.
Source: Birkenhake–Lange, §12.1; `projectorComplexLift_subtype`. -/
theorem projectorComplex_on_subtype (w : ℂ ⊗[ℤ] projectorLattice a N) :
    b2_cplxMap a (b2_cplxMap (projectorLattice a N).subtype.toAddMonoidHom w) =
      (N : ℂ) • b2_cplxMap (projectorLattice a N).subtype.toAddMonoidHom w := by
  rw [← projectorComplexLift_compatible a N ha,
    projectorComplexLift_subtype a N ha, map_smul]

include ha hF haF in
/-- Saturation removes the finite kernel of the scaled-image torus model.
Source: Birkenhake–Lange, §§5.3, 12.1 (the subvariety lattice is the intersection with the
rational projector image). -/
theorem saturatedTorusInclusion_injective :
    Function.Injective (saturatedTorusInclusion a N F) := by
  let L := projectorLattice a N
  let p := b2_cplxMap L.subtype.toAddMonoidHom
  let FL := F.comap p
  refine (injective_iff_map_eq_zero _).mpr fun t ht ↦ ?_
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective t
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  change (QuotientAddGroup.mk (Submodule.Quotient.mk (p w)) : b2_torus Λ F) = 0 at ht
  obtain ⟨x, hx⟩ := (b2a_torus_mk_eq_zero_iff F (p w)).mp ht
  have hp : b2_cplxMap a (p w) = (N : ℂ) • p w :=
    projectorComplex_on_subtype a N ha w
  have htmul : (1 : ℂ) ⊗ₜ[ℤ] (N • x) = (N : ℂ) • ((1 : ℂ) ⊗ₜ[ℤ] x) := by
    change (TensorProduct.mk ℤ ℂ Λ 1) (N • x) = _
    rw [map_nsmul]
    exact (Nat.cast_smul_eq_nsmul ℂ N ((1 : ℂ) ⊗ₜ[ℤ] x)).symm
  have hreal : (1 : ℂ) ⊗ₜ[ℤ] (a x - N • x) ∈ F := by
    have hd := F.sub_mem (F.smul_mem (N : ℂ) hx) (haF hx)
    change (N : ℂ) • (p w - (1 : ℂ) ⊗ₜ[ℤ] x) -
      b2_cplxMap a (p w - (1 : ℂ) ⊗ₜ[ℤ] x) ∈ F at hd
    rw [map_sub, hp, b2a_cplxMap_tmul, smul_sub] at hd
    rw [TensorProduct.tmul_sub, htmul]
    convert hd using 1 <;> abel
  have hz : a x - N • x = 0 := by
    apply b2a_incl_injective
    simpa only [TensorProduct.tmul_zero] using b2a_incl_eq_zero_of_mem hF hreal
  have hxL : x ∈ L := (mem_projectorLattice a N x).mpr (sub_eq_zero.mp hz)
  apply (b2a_torus_mk_eq_zero_iff FL w).mpr
  refine ⟨⟨x, hxL⟩, ?_⟩
  change p (w - (1 : ℂ) ⊗ₜ[ℤ] (⟨x, hxL⟩ : L)) ∈ F
  change b2_cplxMap L.subtype.toAddMonoidHom
    (w - (1 : ℂ) ⊗ₜ[ℤ] (⟨x, hxL⟩ : L)) ∈ F
  rw [map_sub, b2a_cplxMap_tmul]
  exact hx

include ha in
/-- The embedded saturated torus is exactly the image of the specified group-ring operator.
Source: Birkenhake–Lange, §§5.3, 12.1. -/
theorem saturatedTorusInclusion_range (hN : N ≠ 0) :
    (saturatedTorusInclusion a N F).range = (b2_torusHom F F a haF).range := by
  let L := projectorLattice a N
  let p := b2_cplxMap L.subtype.toAddMonoidHom
  let FL := F.comap p
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  ext t
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective u
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨QuotientAddGroup.mk (Submodule.Quotient.mk ((N : ℂ)⁻¹ • p w)), ?_⟩
    change QuotientAddGroup.mk (Submodule.Quotient.mk
      (b2_cplxMap a ((N : ℂ)⁻¹ • p w))) =
      (QuotientAddGroup.mk (Submodule.Quotient.mk (p w)) : b2_torus Λ F)
    rw [map_smul, projectorComplex_on_subtype a N ha, smul_smul, inv_mul_cancel₀ hn, one_smul]
  · rintro ⟨u, rfl⟩
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective u
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨QuotientAddGroup.mk (Submodule.Quotient.mk (b2_cplxMap (projectorLift a N ha) w)), ?_⟩
    change QuotientAddGroup.mk (Submodule.Quotient.mk
      (p (b2_cplxMap (projectorLift a N ha) w))) =
      (QuotientAddGroup.mk (Submodule.Quotient.mk (b2_cplxMap a w)) : b2_torus Λ F)
    rw [projectorComplexLift_compatible a N ha]

end HodgeLean.Foundations.Program.G34Native
