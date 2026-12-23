module

public import HodgeLean.Foundations.Library.BaseChange.LineFlatNeighbourhoods
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Localization.SectionLocalization
public import Mathlib.RingTheory.Flat.Localization

@[expose] public section

/-! # Flat sections of a line on every affine open

The basic opens subordinate to geometric frames span the unit ideal.
Actual restriction maps localize sections, so flatness descends from those
framed basic opens to the entire affine chart.
-/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
open Scheme.Modules
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Sections of a quasicoherent line on any affine open are flat over its
original section ring; a single frame on the entire open is unnecessary.
Source: Stacks Project, Tags 01CR and 00HT (locality of flatness). -/
theorem Line.flat_affine_sections {X : Scheme} (L : Line X) [L.module.IsQuasicoherent]
    (U : X.Opens) (hU : IsAffineOpen U) : Module.Flat Γ(X, U) Γ(L.module, U) := by
  let s : Set Γ(X, U) := {r | ∃ V : X.Opens,
    Nonempty (L.module.restrict V.ι ≅ unit V.toScheme) ∧ X.basicOpen r ≤ V}
  have hs : Ideal.span s = ⊤ := by
    apply hU.self_le_iSup_basicOpen_iff.mp
    intro x hx
    obtain ⟨V, hxV, e⟩ := L.trivial x
    obtain ⟨r, hr, hxr⟩ := hU.exists_basicOpen_le ⟨x, hxV⟩ hx
    exact Opens.mem_iSup.mpr ⟨⟨r, V, e, hr⟩, hxr⟩
  let S := Γ(X, U)
  let Sp (r : s) := Γ(X, X.basicOpen r.1)
  let σ (r : s) : S →+* Sp r :=
    (X.presheaf.map (homOfLE (X.basicOpen_le r.1)).op).hom
  let (r : s) : Algebra S (Sp r) := (σ r).toAlgebra
  let Mp (r : s) : ModuleCat (Sp r) := ModuleCat.of (Sp r) Γ(L.module, X.basicOpen r.1)
  let (r : s) : Module S (Mp r) := Module.compHom (Mp r) (σ r)
  have (r : s) : IsScalarTower S (Sp r) (Mp r) :=
    IsScalarTower.of_compHom S (Sp r) (Mp r)
  let l (r : s) : Γ(L.module, U) →ₗ[S] Mp r :=
    (L.module.val.map (homOfLE (X.basicOpen_le r.1)).op).hom
  have (r : s) : IsLocalizedModule.Away r.1 (l r) :=
    isLocalizedModule_basicOpen_of_isQuasicoherent_of_qcqs L.module
      hU.isCompact hU.isQuasiSeparated r.1
  apply Module.flat_of_isLocalized_span S Γ(L.module, U) s hs
    (fun r => Mp r) l
  intro r
  obtain ⟨V, ⟨e⟩, hV⟩ := r.property
  have : IsLocalization.Away r.1 (Sp r) := hU.isLocalization_basicOpen r.1
  letI : Module.Flat S (Sp r) := IsLocalization.flat (Sp r) (Submonoid.powers r.1)
  exact Module.Flat.of_linearEquiv ((frameCoordinate e (X.basicOpen r.1) hV).restrictScalars S)

/-- Every affine section module of a quasicoherent line on a flat family
is flat over the original base ring.
Source: Stacks Project, Tags 01CR, 00HT and 00H9. -/
theorem Line.flat_affine_sections_over_base {R : Type} [CommRing R] {X : Scheme}
    (f : X ⟶ Spec (.of R)) [Flat f] (L : Line X) [L.module.IsQuasicoherent]
    (U : X.Opens) (hU : IsAffineOpen U) :
    Module.Flat R (sectionModuleOverBase f L.module U) := by
  letI := Scheme.TwoAffineOpenCover.algebraOfHom f U
  letI : Module R Γ(L.module, U) := (toOModulePresheaf f L.module).module U
  letI : IsScalarTower R Γ(X, U) Γ(L.module, U) :=
    (toOModulePresheaf f L.module).isScalarTower U
  letI := flat_chartRing f U hU
  letI := L.flat_affine_sections U hU
  exact Module.Flat.trans R Γ(X, U) Γ(L.module, U)

#print axioms Line.flat_affine_sections
#print axioms Line.flat_affine_sections_over_base
end HodgeLean.Foundations.Curves.Picard.LineBundles
