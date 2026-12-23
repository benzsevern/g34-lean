module

public import HodgeLean.Foundations.Library.BaseChange.AffineCechAcyclicity
public import HodgeLean.Foundations.Library.BaseChange.AffineCoverPullback
public import HodgeLean.Foundations.Library.BaseChange.OrderedVertices

@[expose] public section

/-! # Native affine acyclicity on intersections with an affine open -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory
namespace AlgebraicGeometry.Scheme.Modules
variable {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsSeparated f]
    (M : X.Modules) (K : X.OrderedAffineCover) (W : X.Opens) (hW : IsAffineOpen W)

include f hW

/-- The affine chart inclusion is affine over a separated coefficient base. -/
theorem fromSpec_isAffineHom : IsAffineHom hW.fromSpec := by
  constructor
  intro U hU
  rw [← hW.fromSpec.isAffineOpen_iff_of_isOpenImmersion,
    hW.fromSpec.image_preimage_eq_opensRange_inf, hW.opensRange_fromSpec]
  exact Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated f hW hU

/-- Pull back the original cover to the actual spectrum of an affine open. -/
def affineOpenCover : (Spec Γ(X, W)).OrderedAffineCover := by
  letI := fromSpec_isAffineHom f W hW
  exact K.affinePullback hW.fromSpec

theorem affineOpenCover_image_inter {q : ℕ} (s : K.Idx q) :
    hW.fromSpec ''ᵁ (affineOpenCover f K W hW).inter s = W ⊓ K.inter s := by
  letI := fromSpec_isAffineHom f W hW
  rw [show (affineOpenCover f K W hW).inter s =
    hW.fromSpec ⁻¹ᵁ K.inter s from K.affinePullback_inter hW.fromSpec s,
    hW.fromSpec.image_preimage_eq_opensRange_inf, hW.opensRange_fromSpec]

/-- The chart comparison is additive and uses the original section
identifications. No comparison of different coefficient actions is assumed. -/
def affineOpenCochainEquiv (q : ℕ) :
    (toOModulePresheaf (𝟙 (Spec Γ(X, W))) (M.restrict hW.fromSpec)).cochain
      (affineOpenCover f K W hW) q ≃+
      (toOModulePresheaf f M).cochainOn K W q :=
  AddEquiv.piCongrRight fun s =>
    ((toOModulePresheaf f M).resEq (affineOpenCover_image_inter f K W hW s)).toAddEquiv

theorem affineOpenCochainEquiv_d (q : ℕ)
    (c : (toOModulePresheaf (𝟙 (Spec Γ(X, W))) (M.restrict hW.fromSpec)).cochain
      (affineOpenCover f K W hW) q) :
    affineOpenCochainEquiv f M K W hW (q + 1)
      ((toOModulePresheaf (𝟙 (Spec Γ(X, W))) (M.restrict hW.fromSpec)).d
        (affineOpenCover f K W hW) q c) =
      (toOModulePresheaf f M).dOn K W q (affineOpenCochainEquiv f M K W hW q c) := by
  funext s
  change (toOModulePresheaf f M).res _
    ((toOModulePresheaf (𝟙 (Spec Γ(X, W))) (M.restrict hW.fromSpec)).d
      (affineOpenCover f K W hW) q c s) = _
  rw [OModulePresheaf.d_apply, map_sum, OModulePresheaf.dOn_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul]
  apply congrArg (fun x => (-1 : ℤ) ^ (j : ℕ) • x)
  change (toOModulePresheaf f M).res _ ((toOModulePresheaf f M).res _ _) =
    (toOModulePresheaf f M).res _ ((toOModulePresheaf f M).res _ _)
  rw [OModulePresheaf.res_res, OModulePresheaf.res_res]
  rfl

/-- Positive native Čech cohomology vanishes on the restriction to any
affine open, keeping the original index type and original restrictions.
Source: Hartshorne, Algebraic Geometry, III.3.5 and III.4.5. -/
theorem affineOpen_cocycle_is_boundary [M.IsQuasicoherent] (q : ℕ)
    (z : (toOModulePresheaf f M).cochainOn K W (q + 1))
    (hz : (toOModulePresheaf f M).dOn K W (q + 1) z = 0) :
    ∃ b : (toOModulePresheaf f M).cochainOn K W q,
      (toOModulePresheaf f M).dOn K W q b = z := by
  let E := affineOpenCochainEquiv f M K W hW
  have hc : (toOModulePresheaf (𝟙 (Spec Γ(X, W))) (M.restrict hW.fromSpec)).d
      (affineOpenCover f K W hW) (q + 1) ((E (q + 1)).symm z) = 0 := by
    apply (E (q + 2)).injective
    rw [map_zero, affineOpenCochainEquiv_d, AddEquiv.apply_symm_apply, hz]
  obtain ⟨b, hb⟩ := affine_orderedCech_cocycle_is_boundary Γ(X, W)
    (M.restrict hW.fromSpec) (affineOpenCover f K W hW) q _ hc
  refine ⟨E q b, ?_⟩
  rw [← affineOpenCochainEquiv_d, hb, AddEquiv.apply_symm_apply]

#print axioms fromSpec_isAffineHom
#print axioms affineOpenCover
#print axioms affineOpenCover_image_inter
#print axioms affineOpenCochainEquiv
#print axioms affineOpenCochainEquiv_d
#print axioms affineOpen_cocycle_is_boundary
end AlgebraicGeometry.Scheme.Modules
