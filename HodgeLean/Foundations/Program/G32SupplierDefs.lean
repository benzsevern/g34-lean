module

public import HodgeLean.Foundations.Program.G32GroupStructure
public import HodgeLean.Foundations.Program.CyclotomicWeilDefs
public import HodgeLean.Adapters.TorusCohomology
public import HodgeLean.Adapters.AbelianHodgeDischarge
public import HodgeLean.Adapters.AbelianHomPullbackDefs

@[expose] public section

noncomputable section

open scoped TensorProduct CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Papers HodgeLean.Foundations
open HodgeLean.Foundations.Symplectic

namespace HodgeLean.Foundations.Program

/-- A supplier `(H′, χ)`: a subgroup and a surjective character onto `ℤ/m`, `m ≥ 3`, written
additively as in `papersExps`.
Source: G32 v0.16, Definition 4.1. -/
structure g32p_Supplier where
  H : Subgroup g32p_G
  m : ℕ
  three_le : 3 ≤ m
  χ : H →* Multiplicative (ZMod m)
  surjective : Function.Surjective χ

instance g32p_Supplier.neZero (S : g32p_Supplier) : NeZero S.m :=
  ⟨by have := S.three_le; omega⟩

/-- The primitive root `ζ_m` of the coefficient field `F = ℚ(μ_m)`.
Source: G32 v0.16, Subsection 4.1 (`F_χ = ℚ(μ_m)`); Mathlib `IsCyclotomicExtension.zeta`. -/
def g32p_zeta (S : g32p_Supplier) : cyc_Field S.m :=
  IsCyclotomicExtension.zeta S.m ℚ (cyc_Field S.m)

/-- The value of the supplier character in `F`: `ζ_m` to the power `χ(h)`.
Source: G32 v0.16, Subsection 4.1 (the action of `F_χ` through `H′/ker χ ≅ ℤ/m`). -/
def g32p_fieldValue (S : g32p_Supplier) (h : S.H) : cyc_Field S.m :=
  g32p_zeta S ^ (Multiplicative.toAdd (S.χ h)).val

/-- The rational primitive part of `H¹(J; ℚ)` for a supplier: classes fixed by `ker χ` and
killed by the `m`-th cyclotomic polynomial of every element mapped to the generator of `ℤ/m`.
Its complexification is the sum of the `χ^t`-eigenspaces, `t ∈ (ℤ/m)ˣ`.
Source: G32 v0.16, Subsection 4.1 (the primitive part `P_χ ⊆ J(C)`). -/
def g32p_primitive {J : Over (Spec ↧ℂ)} [IsIntegral J.left] [Smooth J.hom]
    [IsProjective J.hom] (aut : g32p_G → (J ⟶ J)) (S : g32p_Supplier) :
    Submodule ℚ (HQ J 1) :=
  (⨅ (h : S.H) (_ : S.χ h = 1), LinearMap.eqLocus (homPullback (aut h) 1) LinearMap.id) ⊓
    ⨅ (h : S.H) (_ : S.χ h = Multiplicative.ofAdd 1),
      LinearMap.ker (Polynomial.aeval (homPullback (aut h) 1) (Polynomial.cyclotomic S.m ℚ))

/-- Local finite-dimensional instance for the supplier interface.
Source: `HodgeLean.Adapters.torusCohomology_cupProductOf`. -/
local instance (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] : Module.Finite ℚ (HQ X 1) :=
  (torusCohomology_cupProductOf X).finite

/-- The primitive part `P_χ` of a supplier, as an abelian variety with a retraction to `J`, a
cyclotomic action on `H¹(P_χ; ℚ)` through which `H′` acts by `χ`, and pullback image equal to the
rational primitive part. No algebraicity is recorded.
Source: G32 v0.16, Subsection 4.1 (`P_χ` is the image of `N π_χ`, with `F_χ` acting); Schoen
(1988), §1. -/
structure g32p_Part (J : Over (Spec ↧ℂ)) [GrpObj J] [IsCommMonObj J] [IsIntegral J.left]
    [Smooth J.hom] [IsProjective J.hom] (aut : g32p_G → (J ⟶ J)) (S : g32p_Supplier) where
  /-- The primitive abelian variety. -/
  P : Over (Spec ↧ℂ)
  [grp : GrpObj P]
  [comm : IsCommMonObj P]
  [integral : IsIntegral P.left]
  [smooth : Smooth P.hom]
  [projective : IsProjective P.hom]
  /-- Inclusion into the Jacobian. -/
  incl : P ⟶ J
  /-- The endomorphism `N π_χ` with its target restricted. -/
  proj : J ⟶ P
  incl_hom : IsMonHom incl
  proj_hom : IsMonHom proj
  /-- The retraction degree. -/
  N : ℕ
  N_pos : 0 < N
  retract : incl ≫ proj = 𝟙 P ^ N
  /-- Half the cyclotomic rank `h`. -/
  k : ℕ
  /-- The balanced action of `F = ℚ(μ_m)` on `H¹(P_χ; ℚ)`. -/
  act : letI := (torusCohomology_cupProductOf P).finite
    cyc_Action (abelianVarietyCohomologyOf (finiteBetti_abelian P)
      (spec_bettiDeRhamIso_abelian P) (hodgeDecomposition_of_abelian P)
      (torusCohomology_cupProductOf P)).weight1 S.m k
  /-- `H′` acts on the image through `χ`, by the field values. -/
  equivariant : ∀ h : S.H, homPullback proj 1 ∘ₗ cyc_scalar act.cyc_coordinates
    (g32p_fieldValue S h) = homPullback (aut h) 1 ∘ₗ homPullback proj 1
  /-- The pullback image is the primitive part. -/
  image : LinearMap.range (homPullback proj 1) = g32p_primitive aut S

attribute [instance] g32p_Part.grp g32p_Part.comm g32p_Part.integral g32p_Part.smooth
  g32p_Part.projective

/-- The complex primitive root `exp(2πi/m)`.
Source: G32 v0.16, Subsection 4.1 (complex characters of `ℤ/m`). -/
def g32p_root (m : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)

end HodgeLean.Foundations.Program
