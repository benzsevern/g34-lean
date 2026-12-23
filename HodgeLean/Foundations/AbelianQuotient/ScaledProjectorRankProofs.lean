module
-- shake: keep-all

public import HodgeLean.Foundations.AbelianQuotient.ScaledProjector
import HodgeLean.Adapters.TorusCohomologyChecks

/-! # Proofs for the rational `H¹` dimension of a scaled projector image -/

noncomputable section

open CategoryTheory
open HodgeLean.Adapters HodgeLean.RealDefs
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.AbelianQuotient

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The rational `H¹` of the image of a scaled period projector has the dimension of the integral
image of its period map. -/
public theorem finrank_HQ_one_imageSubvariety_of_scaled_projector_aux
    {A : Variety} (f : Hom A A)
    (φ : abelianPeriodLattice A.X →+ abelianPeriodLattice A.X)
    (hφ : ∀ x l, abelianPeriod A.X (homPullback f.hom 1 x) l =
      abelianPeriod A.X x (φ l))
    (N : ℕ) (hsq : ∀ l, φ (φ l) = N • φ l) (hN : 0 < N) :
    Module.finrank ℚ (HQ (imageSubvariety f).B.X 1) =
      Module.finrank ℤ (LinearMap.range (AddMonoidHom.toIntLinearMap φ)) := by
  let S := imageSubvariety f
  obtain ⟨⟨i, hi, hRange⟩, _⟩ := projector_image_inclusion_periods f φ hφ N hsq hN
  have hRet : S.inclusion.hom ≫ (projectorImageFactor f).hom = (multiplication S.B N).hom :=
    (projector_image_retraction_addition f N hN (hom_square_of_lattice_square f φ hφ N hsq)).1
  have hPull := multiplication_section_pullback (projectorImageFactor f) S.inclusion N hRet
  obtain ⟨p, hp⟩ := spec_homPullback_period (projectorImageFactor f).hom
  obtain ⟨e, he⟩ := spec_abelianPeriod_equiv S.B.X
  have hScale (a : abelianPeriodLattice S.B.X) : p (i a) = N • a := by
    apply lattice_eq_of_period S.B
    intro x
    have hx := DFunLike.congr_fun hPull x
    rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hx
    rw [← hp, ← hi, hx, ← he, ← he]
    calc
      e ((N : ℚ) • x) a = (N : ℚ) • e x a := by
        rw [map_smul, AddMonoidHom.smul_apply]
      _ = N • e x a := Nat.cast_smul_eq_nsmul ℚ N (e x a)
      _ = e x (N • a) := ((e x).map_nsmul N a).symm
  have hNInt : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have hiInj : Function.Injective i := by
    intro a b hab
    have h := congrArg p hab
    rw [hScale, hScale] at h
    exact smul_right_injective _ hNInt (by simpa only [Nat.cast_smul_eq_nsmul] using h)
  let I := AddMonoidHom.toIntLinearMap i
  let F := AddMonoidHom.toIntLinearMap φ
  have hEigen (a : abelianPeriodLattice A.X) : a ∈ I.range ↔ φ a = N • a := by
    change a ∈ Set.range i ↔ a ∈ {l | φ l = N • l}
    rw [hRange]
  letI : Module.Finite ℤ (abelianPeriodLattice A.X) :=
    Module.Finite.of_basis (abelianLatticeBasis A.X)
  have hLe : F.range ≤ I.range := by
    rintro _ ⟨a, rfl⟩
    exact (hEigen (φ a)).2 (hsq a)
  let restrictF : I.range →ₗ[ℤ] F.range := F.rangeRestrict.comp I.range.subtype
  have hRestrict : Function.Injective restrictF := by
    intro a b hab
    have h : φ a.val = φ b.val := congrArg Subtype.val hab
    rw [(hEigen a.val).1 a.property, (hEigen b.val).1 b.property] at h
    exact Subtype.ext (smul_right_injective _ hNInt (by
      simpa only [Nat.cast_smul_eq_nsmul] using h))
  have hRank : Module.finrank ℤ I.range = Module.finrank ℤ F.range :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective hRestrict) (Submodule.finrank_mono hLe)
  change Module.finrank ℚ (HQ S.B.X 1) = Module.finrank ℤ F.range
  rw [← hRank, LinearMap.finrank_range_of_inj (f := I) hiInj, finrank_HQ_abelian S.B.X 1,
    Nat.choose_one_right, Module.finrank_eq_card_basis (abelianLatticeBasis S.B.X),
    Fintype.card_fin]

#print axioms finrank_HQ_one_imageSubvariety_of_scaled_projector_aux

end HodgeLean.Foundations.AbelianQuotient
