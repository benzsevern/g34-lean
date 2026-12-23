module

public import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceCohomology
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Sheaves.FrameSectionEquivalence

@[expose] public section

/-! # Structure-sheaf finiteness as an instance of coherent finiteness -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits MonoidalCategory
namespace AlgebraicGeometry.Scheme.Modules

/-- The native structure module is quasicoherent on every scheme.
Source: Hartshorne, Algebraic Geometry, II.5, the rank-one free structure module. -/
theorem isQuasicoherent_unit_module (X : Scheme.{u}) :
    SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (𝟙_ X.Modules) := by
  let e : SheafOfModules.free (R := X.ringCatSheaf) PUnit.{u + 1} ≅
      SheafOfModules.unit X.ringCatSheaf :=
    coproductUniqueIso (fun _ : PUnit.{u + 1} => SheafOfModules.unit X.ringCatSheaf)
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e (by infer_instance)

#print axioms isQuasicoherent_unit_module

/-- The native structure module is finite type on every scheme.
Source: Hartshorne, Algebraic Geometry, II.5, the rank-one free structure module. -/
theorem isFiniteType_unit_module (X : Scheme.{u}) :
    SheafOfModules.IsFiniteType (R := X.ringCatSheaf) (𝟙_ X.Modules) := by
  have := isQuasicoherent_unit_module X
  apply isFiniteType_of_finite_affine_sections
  intro U _
  change Module.Finite Γ(X, U) Γ(X, U)
  infer_instance

#print axioms isFiniteType_unit_module
/-- The original structure-section presheaf and the native unit sheaf have
canonically equivalent cochains, using the unit frame. -/
def unitCochainEquiv {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) (K : X.OrderedAffineCover) (q : ℕ) :
    (OModulePresheaf.unit f).cochain K q ≃ₗ[R]
      (toOModulePresheaf f (𝟙_ X.Modules)).cochain K q :=
  LinearEquiv.piCongrRight fun _ =>
    (isFrameOn_unitSection (U := (⊤ : X.Opens)) ⊤).sectionEquivOverBase f le_top le_top

/-- The unit-frame comparison preserves the original Čech differential. -/
theorem unitCochainEquiv_d {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) (K : X.OrderedAffineCover) (q : ℕ)
    (c : (OModulePresheaf.unit f).cochain K q) :
    unitCochainEquiv f K (q + 1) ((OModulePresheaf.unit f).d K q c) =
      (toOModulePresheaf f (𝟙_ X.Modules)).d K q (unitCochainEquiv f K q c) := by
  funext s
  let hs := isFrameOn_unitSection (U := (⊤ : X.Opens)) ⊤
  let e := hs.sectionEquivOverBase f (W := K.inter s) le_top le_top
  change e ((OModulePresheaf.unit f).d K q c s) = _
  rw [OModulePresheaf.d_apply, map_sum]
  rw [OModulePresheaf.d_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul]
  exact congrArg (fun z => ((-1 : ℤ) ^ (j : ℕ)) • z)
    (hs.sectionEquivOverBase_restrict f le_top le_top
      (K.inter_le_inter_face s j) (c (K.face s j))).symm

#print axioms unitCochainEquiv
#print axioms unitCochainEquiv_d
end AlgebraicGeometry.Scheme.Modules
namespace AlgebraicGeometry.ProjSpace
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The existing structure-sheaf standard-cover finiteness assertion for the
identity closed immersion follows from general coherent finiteness.
Source: Hartshorne, Algebraic Geometry, III.5.2. -/
theorem unit_finite_cohomology_of_coherent
    (R : Type u) [CommRing R] [IsNoetherianRing R] (n : ℕ) :
    let X := Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
    Module.Finite R ((OModulePresheaf.unit ((𝟙 X) ≫ π R n)).H0
      (stdCoverPullback (𝟙 X))) ∧
      ∀ q, Module.Finite R ((OModulePresheaf.unit ((𝟙 X) ≫ π R n)).HSucc
        (stdCoverPullback (𝟙 X)) q) := by
  let X := Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
  have := isQuasicoherent_unit_module X
  have := isFiniteType_unit_module X
  obtain ⟨h₀, hq⟩ := coherent_finite_cohomology R n (𝟙_ X.Modules)
  let f := (𝟙 X) ≫ π R n
  let K := stdCoverPullback (𝟙 X)
  constructor
  · have := h₀
    exact Module.Finite.equiv
      (OModulePresheaf.kernelEquivOfCommuting (R := R) _ _
        (unitCochainEquiv f K 0) (unitCochainEquiv f K 1)
        (unitCochainEquiv_d f K 0)).symm
  · intro q
    have := hq q
    exact Module.Finite.equiv
      (OModulePresheaf.quotientKernelEquivOfCommuting (R := R) _ _ _ _
        (unitCochainEquiv f K q) (unitCochainEquiv f K (q + 1))
        (unitCochainEquiv f K (q + 2))
        (unitCochainEquiv_d f K q) (unitCochainEquiv_d f K (q + 1))).symm

#print axioms unit_finite_cohomology_of_coherent
end AlgebraicGeometry.ProjSpace
