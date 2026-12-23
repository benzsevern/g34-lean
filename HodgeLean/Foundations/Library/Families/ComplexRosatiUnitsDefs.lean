module

public import HodgeLean.Foundations.Library.Families.ComplexLatticeRepresentationDefs
public import HodgeLean.Foundations.Library.Families.ThetaAmpleUniformization

/-! # Rosati positivity units: definitions

Definitions for the units R1-R6 and Q4:
* `translate Y x`: the translation `y ↦ x + y` of a complex FLT polarised abelian scheme by a
  complex point `x`, built from the group law `Polarisation.addMor`;
* `translateDiff Y x`: the line `t_x^* L ⊗ L^∨` for the polarisation `L = Y.pol`;
* `slice Y x e`: the morphism `y ↦ (x, e y)` into `A ×_ℂ A`, on which `RosatiCompatible` is read;
* `riemannGram u Q`: the real Gram matrix of the Hermitian form of `Q` on the marked lattice basis.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open NeronModelInfra GoodReductionJacobian CerednikDrinfeld.QM
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

namespace HodgeLean.Foundations.Library.Families.ComplexRosatiUnits

/-- The translation `y ↦ x + y` by a complex point `x` of a complex FLT polarised abelian scheme.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75, `Polarisation.addMor` (checked
against source); Mumford, *Abelian Varieties*, 2nd ed. (1974), §2 (translations), citation not
checked against the text. -/
def translate {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ)
    (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) Y.f) : Y.A ⟶ Y.A :=
  pullback.lift (Y.f ≫ x.1) (𝟙 Y.A)
      (by rw [Category.assoc, x.2, Category.comp_id, Category.id_comp]) ≫
    Polarisation.addMor Y.f Y.L

/-- The translation lies over the base.
Source: FLT port at 6e837e75, `Polarisation.addMor_over` (checked against source). -/
theorem translate_over {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ)
    (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) Y.f) : translate Y x ≫ Y.f = Y.f := by
  rw [translate, Category.assoc, Polarisation.addMor_over, pullback.lift_fst_assoc, Category.assoc,
    x.2, Category.comp_id]

example {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ)
    (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) Y.f) :
    translate Y x = pullback.lift (Y.f ≫ x.1) (𝟙 Y.A)
      (by rw [Category.assoc, x.2, Category.comp_id, Category.id_comp]) ≫
        Polarisation.addMor Y.f Y.L := rfl

/-- The degree-zero line `t_x^* L ⊗ L^∨` of the polarisation `L = Y.pol` and a complex point `x`.
Source: Mumford, *Abelian Varieties*, 2nd ed. (1974), §8 (the map `φ_L`, `x ↦ t_x^* L ⊗ L⁻¹`),
citation not checked against the text; FLT port at 6e837e75, `Scheme.Modules.dual` (checked against
source). -/
def translateDiff {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ)
    (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) Y.f) : Y.A.Modules :=
  (Scheme.Modules.pullback (translate Y x)).obj Y.pol ⊗ Scheme.Modules.dual Y.pol

example {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ)
    (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) Y.f) :
    translateDiff Y x =
      (Scheme.Modules.pullback (translate Y x)).obj Y.pol ⊗ Scheme.Modules.dual Y.pol := rfl

/-- The slice `y ↦ (x, e y)` of `A ×_ℂ A` through a complex point `x`, for `e` over the base.
Source: FLT port at 6e837e75, `Polarisation.sliceAt` (the same lift with `e = 𝟙`; checked against
source). -/
def slice {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ)
    (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) Y.f) (e : Y.A ⟶ Y.A) (he : e ≫ Y.f = Y.f) :
    Y.A ⟶ pullback Y.f Y.f :=
  pullback.lift (Y.f ≫ x.1) e (by rw [Category.assoc, x.2, Category.comp_id, he])

example {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ)
    (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) Y.f) (e : Y.A ⟶ Y.A) (he : e ≫ Y.f = Y.f) :
    slice Y x e he ≫ pullback.snd Y.f Y.f = e :=
  pullback.lift_snd _ _ _

/-- The real Gram matrix `Re H(λᵢ, λₖ)` of the Hermitian form of `Q` on the marked lattice basis
`λᵢ = b5_lattice (Pi.single i 1)` of a marked uniformization.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §2.1 and §4.2 (the
Hermitian form of a Riemann form), citation not checked against the text; `b5_H`. -/
def riemannGram {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (u : MarkedUniformization X) (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)) :
    Matrix (Fin u.rank) (Fin u.rank) ℝ :=
  fun i k ↦ (b5_H (Fin u.rank → ℤ) u.filtration u.weightOne Q
    (b5_lattice (Fin u.rank → ℤ) u.filtration (Pi.single i 1))
    (b5_lattice (Fin u.rank → ℤ) u.filtration (Pi.single k 1))).re

example {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (u : MarkedUniformization X) (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)) (i k : Fin u.rank) :
    riemannGram u Q i k = (b5_H (Fin u.rank → ℤ) u.filtration u.weightOne Q
      (b5_lattice (Fin u.rank → ℤ) u.filtration (Pi.single i 1))
      (b5_lattice (Fin u.rank → ℤ) u.filtration (Pi.single k 1))).re := rfl

end HodgeLean.Foundations.Library.Families.ComplexRosatiUnits

end
