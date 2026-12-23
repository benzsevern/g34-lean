module

public import HodgeLean.Adapters.NormalConeB4aDefs
public import HodgeLean.Adapters.NormalConeB2Cycle

@[expose] public section

/-! # Normal-cone specialization helpers
-/

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry

def a3b4a_kerSubschemeIso {Z Z' K : Scheme.{0}} (φ : Z ≅ Z') (j : K ⟶ Z) :
    j.ker.subscheme ≅ (j ≫ φ.hom).ker.subscheme where
  hom := Scheme.IdealSheafData.subschemeMap _ _ φ.hom
    (by rw [Scheme.IdealSheafData.map_ker])
  inv := Scheme.IdealSheafData.subschemeMap _ _ φ.inv
    (by rw [Scheme.IdealSheafData.map_ker, Category.assoc, Iso.hom_inv_id, Category.comp_id])
  hom_inv_id := by
    rw [← cancel_mono j.ker.subschemeι, Category.assoc,
      Scheme.IdealSheafData.subschemeMap_subschemeι,
      Scheme.IdealSheafData.subschemeMap_subschemeι_assoc, Iso.hom_inv_id, Category.comp_id,
      Category.id_comp]
  inv_hom_id := by
    rw [← cancel_mono (j ≫ φ.hom).ker.subschemeι, Category.assoc,
      Scheme.IdealSheafData.subschemeMap_subschemeι,
      Scheme.IdealSheafData.subschemeMap_subschemeι_assoc, Iso.inv_hom_id, Category.comp_id,
      Category.id_comp]

theorem a3b4a_kerSubschemeIso_hom_ι {Z Z' K : Scheme.{0}} (φ : Z ≅ Z') (j : K ⟶ Z) :
    (a3b4a_kerSubschemeIso φ j).hom ≫ (j ≫ φ.hom).ker.subschemeι = j.ker.subschemeι ≫ φ.hom := by
  unfold a3b4a_kerSubschemeIso
  exact Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ (by rw [Scheme.IdealSheafData.map_ker])

theorem a3b4a_imageCycle_iso_apply {Z Z' K : Scheme.{0}} [IsNoetherian Z] [IsNoetherian Z']
    (φ : Z ≅ Z') (j : K ⟶ Z) (w : Z) :
    a3b3_imageCycle (j ≫ φ.hom) inferInstance (φ.hom w) =
      a3b3_imageCycle j inferInstance w :=
  a3b2_idealCycle_transfer _ _ φ.hom (Scheme.homeoOfIso φ).injective
    (a3b4a_kerSubschemeIso φ j) (a3b4a_kerSubschemeIso_hom_ι φ j)
    _ _ _ _ w

theorem a3b4a_iso_inv_comp {Z Z' : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)}
    {q' : Z' ⟶ Spec (CommRingCat.of ℂ)} (φ : Z ≅ Z') (hφ : φ.hom ≫ q' = q) : φ.inv ≫ q = q' := by
  rw [← hφ, Iso.inv_hom_id_assoc]

def a3b4a_anHomeomorph {Z Z' : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)}
    {q' : Z' ⟶ Spec (CommRingCat.of ℂ)} (φ : Z ≅ Z') (hφ : φ.hom ≫ q' = q) :
    ComplexPoint (Over.mk q) ≃ₜ ComplexPoint (Over.mk q') where
  toFun := a3b4_anMap φ.hom hφ
  invFun := a3b4_anMap φ.inv (a3b4a_iso_inv_comp φ hφ)
  left_inv z := by
    rw [a3b4a_anMap_comp _ _ _ _ (by rw [Iso.hom_inv_id, Category.id_comp])]
    simp only [Iso.hom_inv_id]
    exact a3b4a_anMap_id _ z
  right_inv z := by
    rw [a3b4a_anMap_comp _ _ _ _ (by rw [Iso.inv_hom_id, Category.id_comp])]
    simp only [Iso.inv_hom_id]
    exact a3b4a_anMap_id _ z
  continuous_toFun := (a3b4_anMap φ.hom hφ).hom.continuous
  continuous_invFun := (a3b4_anMap φ.inv (a3b4a_iso_inv_comp φ hφ)).hom.continuous

theorem a3b4a_iso_mem_closure {Z Z' : Scheme.{0}} (φ : Z ≅ Z') (u ξ : Z) :
    φ.hom u ∈ closure {φ.hom ξ} ↔ u ∈ closure {ξ} := by
  rw [← specializes_iff_mem_closure, ← specializes_iff_mem_closure]
  exact (Scheme.homeoOfIso φ).isInducing.specializes_iff

theorem a3b4a_iso_hom_inv_apply {Z Z' : Scheme.{0}} (φ : Z ≅ Z') (ξ : Z') :
    φ.hom (φ.inv ξ) = ξ := by
  rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
  rfl

theorem a3b4a_iso_inv_hom_apply {Z Z' : Scheme.{0}} (φ : Z ≅ Z') (ξ : Z) :
    φ.inv (φ.hom ξ) = ξ := by
  rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
  rfl

theorem a3b4a_iso_mem_supportClosure {Z Z' : Scheme.{0}} (φ : Z ≅ Z')
    (γ : AlgebraicCycle Z ℚ) (γ' : AlgebraicCycle Z' ℚ) (hγ : ∀ w, γ' (φ.hom w) = γ w) (u : Z) :
    φ.hom u ∈ ⋃ ξ ∈ γ'.support, closure {ξ} ↔ u ∈ ⋃ ξ ∈ γ.support, closure {ξ} := by
  simp only [Set.mem_iUnion, exists_prop, Function.mem_support]
  constructor
  · rintro ⟨ξ', hξ', hu⟩
    refine ⟨φ.inv ξ', ?_, ?_⟩
    · rwa [← hγ, a3b4a_iso_hom_inv_apply]
    · rwa [← a3b4a_iso_mem_closure φ, a3b4a_iso_hom_inv_apply]
  · rintro ⟨ξ, hξ, hu⟩
    exact ⟨φ.hom ξ, by rwa [hγ], (a3b4a_iso_mem_closure φ u ξ).2 hu⟩

theorem a3b4a_anHomeomorph_mem_cycleSupport {Z Z' : Scheme.{0}}
    {q : Z ⟶ Spec (CommRingCat.of ℂ)} {q' : Z' ⟶ Spec (CommRingCat.of ℂ)} (φ : Z ≅ Z')
    (hφ : φ.hom ≫ q' = q) (γ : AlgebraicCycle Z ℚ) (γ' : AlgebraicCycle Z' ℚ)
    (hγ : ∀ w, γ' (φ.hom w) = γ w) (x : ComplexPoint (Over.mk q)) :
    a3b4a_anHomeomorph φ hφ x ∈ a3b4_cycleSupport q' γ' ↔ x ∈ a3b4_cycleSupport q γ :=
  a3b4a_iso_mem_supportClosure φ γ γ' hγ (Point.underlying x)

theorem a3b4a_anHomeomorph_multiplicityCond {Z Z' : Scheme.{0}}
    {q : Z ⟶ Spec (CommRingCat.of ℂ)} {q' : Z' ⟶ Spec (CommRingCat.of ℂ)} (φ : Z ≅ Z')
    (hφ : φ.hom ≫ q' = q) (γ : AlgebraicCycle Z ℚ) (γ' : AlgebraicCycle Z' ℚ)
    (hγ : ∀ w, γ' (φ.hom w) = γ w) (x : ComplexPoint (Over.mk q)) (ξ : Z) :
    (∃ U : Set (ComplexPoint (Over.mk q')), IsOpen U ∧ a3b4a_anHomeomorph φ hφ x ∈ U ∧
        U ∩ a3b4_cycleSupport q' γ' ⊆ Point.underlying ⁻¹' closure {φ.hom ξ}) ↔
      ∃ U : Set (ComplexPoint (Over.mk q)), IsOpen U ∧ x ∈ U ∧
        U ∩ a3b4_cycleSupport q γ ⊆ Point.underlying ⁻¹' closure {ξ} := by
  set Φ := a3b4a_anHomeomorph φ hφ
  constructor
  · rintro ⟨U', hU', hx, hsub⟩
    refine ⟨Φ ⁻¹' U', hU'.preimage Φ.continuous, hx, fun y hy => ?_⟩
    have := hsub ⟨hy.1, (a3b4a_anHomeomorph_mem_cycleSupport φ hφ γ γ' hγ y).2 hy.2⟩
    exact (a3b4a_iso_mem_closure φ _ ξ).1 this
  · rintro ⟨U, hU, hx, hsub⟩
    refine ⟨Φ.symm ⁻¹' U, hU.preimage Φ.symm.continuous, by simpa using hx, fun y' hy' => ?_⟩
    have e : Φ (Φ.symm y') = y' := Φ.apply_symm_apply y'
    have hy : Φ.symm y' ∈ a3b4_cycleSupport q γ := by
      rw [← a3b4a_anHomeomorph_mem_cycleSupport φ hφ γ γ' hγ, e]
      exact hy'.2
    have := hsub ⟨hy'.1, hy⟩
    rw [← e]
    exact (a3b4a_iso_mem_closure φ _ ξ).2 this

theorem a3b4a_anHomeomorph_multiplicity {Z Z' : Scheme.{0}}
    {q : Z ⟶ Spec (CommRingCat.of ℂ)} {q' : Z' ⟶ Spec (CommRingCat.of ℂ)} [QuasiCompact q]
    [QuasiCompact q'] (φ : Z ≅ Z') (hφ : φ.hom ≫ q' = q) (γ : AlgebraicCycle Z ℚ)
    (γ' : AlgebraicCycle Z' ℚ) (hγ : ∀ w, γ' (φ.hom w) = γ w) (x : ComplexPoint (Over.mk q)) :
    a3b4_multiplicity q' γ' (a3b4a_anHomeomorph φ hφ x) = a3b4_multiplicity q γ x := by
  classical
  unfold a3b4_multiplicity
  refine Finset.sum_nbij' (fun ξ' => φ.inv ξ') (fun ξ => φ.hom ξ) ?_ ?_ ?_ ?_ ?_
  · intro ξ' hξ'
    simp only [Set.Finite.mem_toFinset, Function.mem_support] at hξ' ⊢
    rwa [← hγ, a3b4a_iso_hom_inv_apply]
  · intro ξ hξ
    simp only [Set.Finite.mem_toFinset, Function.mem_support] at hξ ⊢
    rwa [hγ]
  · intro ξ' _
    exact a3b4a_iso_hom_inv_apply φ ξ'
  · intro ξ _
    exact a3b4a_iso_inv_hom_apply φ ξ
  · intro ξ' _
    have h := a3b4a_anHomeomorph_multiplicityCond φ hφ γ γ' hγ x (φ.inv ξ')
    rw [a3b4a_iso_hom_inv_apply] at h
    have hv : γ' ξ' = γ (φ.inv ξ') := by rw [← hγ, a3b4a_iso_hom_inv_apply]
    rw [hv]
    exact if_congr h rfl rfl

end HodgeLean.Adapters
