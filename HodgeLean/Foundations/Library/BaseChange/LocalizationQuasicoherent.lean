module

public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Quasicoherent.QuasicoherentAffineLocalization
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Quasicoherent.QuasicoherentLocal

@[expose] public section

/-! # Quasicoherence from the actual basic-open localization clauses -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory Opposite
namespace AlgebraicGeometry.Scheme.Modules

/-- The elementwise basic-open localization clauses on a spectrum imply
quasicoherence of the original native sheaf.
Source: Hartshorne, Algebraic Geometry, II.5.1. -/
theorem isQuasicoherent_of_basicOpenLocalization_spec {R : CommRingCat.{u}}
    (M : (Spec R).Modules)
    (h : ∀ a : Γ(Spec R, ⊤), BasicOpenLocalization M ⊤ a) :
    M.IsQuasicoherent := by
  apply (isQuasicoherent_iff_isIso_fromTildeΓ M).mpr
  rw [isIso_fromTildeΓ_iff_isLocalizing]
  intro r
  let l := (((modulesSpecToSheaf.obj M).obj.map
    (PrimeSpectrum.basicOpen r).leTop.op).hom)
  have hr := h ((Scheme.ΓSpecIso R).inv r)
  change (∀ x : Γ(M, (Spec R).basicOpen ((Scheme.ΓSpecIso R).inv r)),
    ∃ (n : ℕ) (y : Γ(M, ⊤)),
      M.presheaf.map ((Spec R).basicOpen ((Scheme.ΓSpecIso R).inv r)).leTop.op y =
        (Spec R).presheaf.map ((Spec R).basicOpen ((Scheme.ΓSpecIso R).inv r)).leTop.op
          (((Scheme.ΓSpecIso R).inv r) ^ n) • x) ∧
    (∀ y : Γ(M, ⊤),
      M.presheaf.map ((Spec R).basicOpen ((Scheme.ΓSpecIso R).inv r)).leTop.op y = 0 →
        ∃ n : ℕ, ((Scheme.ΓSpecIso R).inv r) ^ n • y = 0) at hr
  rw [basicOpen_eq_of_affine r] at hr
  refine ⟨?_, ?_, ?_⟩
  · intro s
    obtain ⟨n, hn⟩ := s.property
    rw [← hn, map_pow]
    exact (isUnit_algebraMap_end_of_le_basicOpen r le_rfl).pow n
  · intro x
    obtain ⟨n, y, hy⟩ := hr.1 x
    refine ⟨⟨y, ⟨r ^ n, ⟨n, rfl⟩⟩⟩, ?_⟩
    change r ^ n • x = l y
    change (r ^ n : R) • (show Γ(M, PrimeSpectrum.basicOpen r) from x) = _
    rw [smul_Spec_def, map_pow]
    exact hy.symm
  · intro x y hxy
    have hz : M.presheaf.map (PrimeSpectrum.basicOpen r).leTop.op (x - y) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hxy
    obtain ⟨n, hn⟩ := hr.2 (x - y) hz
    refine ⟨⟨r ^ n, ⟨n, rfl⟩⟩, ?_⟩
    change r ^ n • x = r ^ n • y
    apply sub_eq_zero.mp
    rw [← smul_sub, smul_Spec_def, map_pow]
    have hid : (Spec R).presheaf.map (⊤ : (Spec R).Opens).leTop.op = 𝟙 _ := by
      rw [Subsingleton.elim (⊤ : (Spec R).Opens).leTop (𝟙 _), op_id, CategoryTheory.Functor.map_id]
    rw [hid]
    exact hn

#print axioms isQuasicoherent_of_basicOpenLocalization_spec
end AlgebraicGeometry.Scheme.Modules
