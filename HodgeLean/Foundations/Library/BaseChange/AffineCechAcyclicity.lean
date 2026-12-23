module

public import HodgeLean.Foundations.Library.BaseChange.CechLocalContraction

@[expose] public section

/-! # Positive-degree affine acyclicity for the actual ordered Čech complex -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory
namespace AlgebraicGeometry.OModulePresheaf

theorem basicOpen_baseSection_identity {A : Type u} [CommRing A]
    (F : OModulePresheaf (𝟙 (Spec (.of A)))) (r : A) :
    (Spec (.of A)).basicOpen (F.baseSection ⊤ r) = PrimeSpectrum.basicOpen r := by
  unfold baseSection Scheme.TwoAffineOpenCover.algebraOfHom
  change (Spec (.of A)).basicOpen
    (((Scheme.ΓSpecIso (.of A)).inv ≫ Scheme.Hom.appLE (𝟙 (Spec (.of A))) ⊤ ⊤ le_top).hom r) = _
  simp only [Scheme.Hom.appLE, Scheme.Hom.id_app, homOfLE_refl, op_id,
    Functor.map_id, Category.id_comp, Category.comp_id]
  exact basicOpen_eq_of_affine (R := CommRingCat.of A) r

/-- Every positive-degree cocycle of the actual quasicoherent section
presheaf on any finite ordered affine cover of a spectrum is a boundary.
Source: Hartshorne, Algebraic Geometry, III.3.5 and III.4.5. -/
theorem affine_cocycle_is_boundary {A : Type u} [CommRing A]
    (F : OModulePresheaf (𝟙 (Spec (.of A)))) (hF : F.IsQuasicoherent)
    (K : (Spec (.of A)).OrderedAffineCover) (q : ℕ)
    (z : F.cochain K (q + 1)) (hz : F.d K (q + 1) z = 0) :
    ∃ b : F.cochain K q, F.d K q b = z := by
  let s : Set A := {r | ∃ p : K.ι, PrimeSpectrum.basicOpen r ≤ K.U p}
  have hs : (⨆ r : s, PrimeSpectrum.basicOpen (r : A)) = ⊤ := by
    apply top_unique
    intro x _
    have hx : x ∈ ⨆ p, K.U p := by rw [K.iSup_eq_top]; trivial
    obtain ⟨p, hp⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hxr, hr⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hp (K.U p).isOpen
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨r, p, hr⟩, hxr⟩
  apply F.boundary_of_basicOpen_cover K s hs q z
  intro r
  obtain ⟨p, hp⟩ := r.property
  let W := (Spec (.of A)).basicOpen (F.baseSection ⊤ (r : A))
  have hW : W ≤ K.U p := by
    change (Spec (.of A)).basicOpen (F.baseSection ⊤ (r : A)) ≤ K.U p
    rw [F.basicOpen_baseSection_identity]
    exact hp
  let zz := F.restrictCochain K W (q + 1) z
  have hzz : F.dOn K W (q + 1) zz = 0 := by
    rw [← F.restrictCochain_d, hz, map_zero]
  exact F.exists_boundary_pow_of_restricted_boundary K hF (r : A) q z
    (F.coneAt K W p hW q zz) (F.dOn_coneAt K W p hW q zz hzz)

#print axioms basicOpen_baseSection_identity
#print axioms affine_cocycle_is_boundary
end AlgebraicGeometry.OModulePresheaf

namespace AlgebraicGeometry.Scheme.Modules

/-- The affine acyclicity adapter for the literal native module sheaf and
its original restriction maps, over any commutative coefficient ring.
Source: Hartshorne, Algebraic Geometry, III.3.5 and III.4.5. -/
theorem affine_orderedCech_cocycle_is_boundary
    (A : Type u) [CommRing A]
    (M : (Spec (.of A)).Modules) [M.IsQuasicoherent]
    (K : (Spec (.of A)).OrderedAffineCover) (q : ℕ)
    (z : (toOModulePresheaf (𝟙 (Spec (.of A))) M).cochain K (q + 1))
    (hz : (toOModulePresheaf (𝟙 (Spec (.of A))) M).d K (q + 1) z = 0) :
    ∃ b : (toOModulePresheaf (𝟙 (Spec (.of A))) M).cochain K q,
      (toOModulePresheaf (𝟙 (Spec (.of A))) M).d K q b = z :=
  OModulePresheaf.affine_cocycle_is_boundary _
    (toOModulePresheaf_isQuasicoherent _ M) K q z hz

#print axioms affine_orderedCech_cocycle_is_boundary
end AlgebraicGeometry.Scheme.Modules
