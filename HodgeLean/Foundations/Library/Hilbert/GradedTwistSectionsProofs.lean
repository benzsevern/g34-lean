module

public import HodgeLean.Foundations.Library.Hilbert.GradedTwistSectionsDefs

/-! # Proofs for the graded section map

`gradedTwistSectionMap_eq_zero_iff_aux`: the kernel of the graded section map is the
chart-saturated ideal `J ι` in every degree. A form `p` of degree `d` lies in `J ι` exactly when its
ratios `p / x_j ^ d` vanish on the charts (`mem_J_iff`, the ported `mem_J_homogeneous`), and the
pulled-back section of `p` restricts on the chart `ι⁻¹ D₊(x_j)` to the ratio times the pulled-back
frame `x_j ^ d` (`restrict_unit_polynomialTwistingSection`), which is a frame there
(`QuotientTwistComparison.coordinateFrame_isFrameOn`).
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MvPolynomial Opposite
open AlgebraicGeometry.Scheme.Modules
open AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace.ClosedImmCech
  (J testAt)

namespace HodgeLean.Foundations.Library.Hilbert.GradedTwistSectionsProofs

open HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

section Kernel

variable {R : Type u} [CommRing R] {n : ℕ} {Z : Scheme.{u}}
  (ι : Z ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) R)) [IsClosedImmersion ι]

/-- A form of degree `d` lies in `J ι` exactly when all its chart tests vanish (the ported
`ClosedImmCech.mem_J_homogeneous`). -/
theorem mem_J_iff (d : ℕ) (p : homogeneousSubmodule (Fin (n + 1)) R d) :
    (p : MvPolynomial (Fin (n + 1)) R) ∈ J ι ↔ ∀ j, testAt ι d j p = 0 :=
  AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace.ClosedImmCech.mem_J_homogeneous
    ι p.2

/-- On the chart `ι⁻¹ D₊(x_j)`, the pulled-back section of a form `p` of degree `d` is its chart
test times the pulled-back frame `x_j ^ d`. -/
theorem restrict_unit_polynomialTwistingSection (d : ℕ) (j : Fin (n + 1))
    (p : homogeneousSubmodule (Fin (n + 1)) R d) :
    (QuotientTwistComparison.restrictedTwist ι d).presheaf.map
        (homOfLE (le_top : ι ⁻¹ᵁ ProjSpace.standardOpen R n j ≤ ⊤)).op
        (((pullbackPushforwardAdjunction ι).unit.app
          ((ProjSpace.twistingSheaf R n).tensorPow d)).app ⊤
          (ProjSpace.polynomialTwistingSection R n d p)) =
      testAt ι d j p • (QuotientTwistComparison.restrictedTwist ι d).presheaf.map
        (homOfLE (le_top : ι ⁻¹ᵁ ProjSpace.standardOpen R n j ≤ ⊤)).op
        (QuotientTwistComparison.coordinateFrame ι d j) := by
  let L := (ProjSpace.twistingSheaf R n).tensorPow d
  let u := (pullbackPushforwardAdjunction ι).unit.app L
  have nat : ∀ {V W : (Proj (homogeneousSubmodule (Fin (n + 1)) R)).Opens} (i : W ⟶ V)
      (x : Γ(L, V)),
      ((pushforward ι).obj ((Scheme.Modules.pullback ι).obj L)).presheaf.map i.op (u.app V x) =
        u.app W (L.presheaf.map i.op x) :=
    fun i x => (ConcreteCategory.congr_hom (u.mapPresheaf.naturality i.op) x).symm
  have h1 := nat (homOfLE (le_top : ProjSpace.standardOpen R n j ≤ ⊤))
    (ProjSpace.polynomialTwistingSection R n d p)
  rw [ProjSpace.polynomialTwistingSection_restrict, ProjSpace.homogeneousTwistingLocalSection,
    Scheme.Modules.Hom.app_smul] at h1
  have h2 := nat (homOfLE (le_top : ProjSpace.standardOpen R n j ≤ ⊤))
    (tensorPowSection (ProjSpace.twistingCoordinateSection R n j) d)
  rw [← h2] at h1
  exact h1

/-- Proofs for `gradedTwistSectionMap_eq_zero_iff`: a degree-`d` form maps to zero in
`Γ(Z, O_Z(d))` exactly when it lies in the homogeneous ideal `J ι` of the forms whose ratios
`p / x_j ^ d` vanish on every chart `Z ∩ D₊(x_j)`. -/
theorem gradedTwistSectionMap_eq_zero_iff_aux (d : ℕ)
    (p : homogeneousSubmodule (Fin (n + 1)) R d) :
    gradedTwistSectionMap ι d p = 0 ↔ (p : MvPolynomial (Fin (n + 1)) R) ∈ J ι := by
  rw [mem_J_iff ι d p, gradedTwistSectionMap_apply]
  refine (LinearEquiv.map_eq_zero_iff (gradedTwistPushforwardTopEquiv ι (ProjSpace.π R n)
    (QuotientTwistComparison.restrictedTwist ι d))).trans ?_
  let M := QuotientTwistComparison.restrictedTwist ι d
  let x : Γ(M, ⊤) := ((pullbackPushforwardAdjunction ι).unit.app
    ((ProjSpace.twistingSheaf R n).tensorPow d)).app ⊤ (ProjSpace.polynomialTwistingSection R n d p)
  change x = 0 ↔ _
  have hframe : ∀ j, Function.Injective fun g : Γ(Z, ι ⁻¹ᵁ ProjSpace.standardOpen R n j) =>
      g • (M.presheaf.map (homOfLE (le_top : ι ⁻¹ᵁ ProjSpace.standardOpen R n j ≤ ⊤)).op
        (QuotientTwistComparison.coordinateFrame ι d j) : Γ(M, ι ⁻¹ᵁ ProjSpace.standardOpen R n j)) :=
    fun j => (QuotientTwistComparison.coordinateFrame_isFrameOn ι d j le_top le_rfl).1
  constructor
  · intro hx j
    refine hframe j ?_
    change testAt ι d j p • _ = (0 : Γ(Z, ι ⁻¹ᵁ ProjSpace.standardOpen R n j)) • _
    rw [zero_smul, ← restrict_unit_polynomialTwistingSection ι d j p]
    change M.presheaf.map _ x = 0
    rw [hx, map_zero]
  · intro h
    have hV : (⊤ : Z.Opens) ≤ ⨆ i, ι ⁻¹ᵁ ProjSpace.twistingCover R n i := by
      rw [← Scheme.Hom.preimage_iSup, ProjSpace.iSup_twistingCover, Scheme.Hom.preimage_top]
    refine (Scheme.Modules.eq_of_forall_map_homOfLE_eq_and_exists_of_compatible M
      (fun i => ι ⁻¹ᵁ ProjSpace.twistingCover R n i) ⊤ (fun _ => le_top) hV).1 x 0 fun i => ?_
    rw [map_zero]
    refine (restrict_unit_polynomialTwistingSection ι d i.down p).trans ?_
    rw [h i.down, zero_smul]

end Kernel

end HodgeLean.Foundations.Library.Hilbert.GradedTwistSectionsProofs
