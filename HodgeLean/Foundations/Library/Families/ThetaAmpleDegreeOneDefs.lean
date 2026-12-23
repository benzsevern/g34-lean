module

public import HodgeLean.Foundations.Library.Families.ThetaAppellHumbertClassification
public import HodgeLean.Adapters.LefschetzOneOneAlgebraicAbelian8CurvatureDefs

/-! # Degree-one core of the positive Appell–Humbert classification: definitions

Definitions for the degree-one, very-ample, single-uniformization core of
`PositiveAppellHumbertClassification`:
* `MarkedUniformization.lattice`: the period lattice `Λu` of a marked uniformization inside its
  cover coordinates, and `MarkedUniformization.latticePoint`;
* `MarkedUniformization.cocycleSectionsOn` and `HasCocycleCoordinates`: coordinates of an analytic
  line on the cover for an arbitrary factor `e`, with the conversion
  `HasCharacterFactorCoordinates.equivCocycle` from the character-factor form;
* `MarkedUniformization.IsSectionAtlas`: a projective atlas of the cover whose local lifts are
  the coordinate ratios of a projective presentation by sections;
* `PositiveAppellHumbertClassification.DegreeOneCore`: the core statement as a proposition.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open HodgeLean.Foundations.Analytic HodgeLean.Foundations.AutomorphyLineBundle
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObj
open HodgeLean.Adapters
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

namespace MarkedUniformization

variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- The complex dimension of the cover of a marked uniformization. Source: Birkenhake–Lange,
*Complex Abelian Varieties*, 2nd ed. (2004), §1.1 (citation not checked against the text). -/
abbrev dim (u : MarkedUniformization X) : ℕ :=
  Module.finrank ℂ ((ℂ ⊗[ℤ] (Fin u.rank → ℤ)) ⧸ u.filtration)

example (u : MarkedUniformization X) :
    (b5_V (Fin u.rank → ℤ) u.filtration) = (Fin u.dim → ℂ) := rfl

/-- The period lattice `Λu` of a marked uniformization in its cover coordinates. Source:
Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1 (citation not checked against
the text). -/
abbrev lattice (u : MarkedUniformization X) : Submodule ℤ (b5_V (Fin u.rank → ℤ) u.filtration) :=
  LinearMap.range (b5_lattice (Fin u.rank → ℤ) u.filtration)

/-- The lattice vector of a marked integral vector. Source: Birkenhake–Lange, *Complex Abelian
Varieties*, 2nd ed. (2004), §1.1 (citation not checked against the text). -/
def latticePoint (u : MarkedUniformization X) (l : Fin u.rank → ℤ) : u.lattice :=
  ⟨b5_lattice (Fin u.rank → ℤ) u.filtration l, LinearMap.mem_range_self _ l⟩

/-- The value of a lattice point is the lattice vector.
Source: definition of `latticePoint`. -/
theorem coe_latticePoint (u : MarkedUniformization X) (l : Fin u.rank → ℤ) :
    (u.latticePoint l : b5_V (Fin u.rank → ℤ) u.filtration) =
      b5_lattice (Fin u.rank → ℤ) u.filtration l := rfl

example (u : MarkedUniformization X) : (u.latticePoint 0 : b5_V (Fin u.rank → ℤ) u.filtration) = 0 :=
  map_zero _

/-- Holomorphic functions on the cover of an open that transform by the factor `e` under the lattice.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §§2.1 and 3.1 (citation not
checked against the text). -/
def cocycleSectionsOn (u : MarkedUniformization X)
    (e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ)
    (U : Opens (ComplexPoint X)) : Submodule ℂ (u.domain 0 U → ℂ) where
  carrier := {s | s ∈ holomorphicOn (u.domain 0 U) ∧ ∀ l z, s (u.shift l z) = e l z.val * s z}
  zero_mem' := ⟨(holomorphicOn _).zero_mem, fun _ _ ↦ (mul_zero _).symm⟩
  add_mem' := fun hs ht ↦ ⟨(holomorphicOn _).add_mem hs.1 ht.1, fun l z ↦ by
    simp only [Pi.add_apply, hs.2 l z, ht.2 l z, mul_add]⟩
  smul_mem' := fun c _ hs ↦ ⟨(holomorphicOn _).smul_mem c hs.1, fun l z ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, hs.2 l z, mul_left_comm]⟩

example (u : MarkedUniformization X)
    (e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ) (U : Opens (ComplexPoint X)) :
    (0 : u.domain 0 U → ℂ) ∈ u.cocycleSectionsOn e U :=
  (u.cocycleSectionsOn e U).zero_mem

/-- The factor of `characterSectionsOn`: the `k`-th power of the canonical factor of `Q`, twisted
by the character `k • χ`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Thm. 2.2.3 and Lem. 2.4.7
(citation not checked against the text). -/
def characterFactor (u : MarkedUniformization X) (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
    (χ : AddChar (Fin u.rank → ℤ) ℂ) (k : ℕ) (l : Fin u.rank → ℤ)
    (z : b5_V (Fin u.rank → ℤ) u.filtration) : ℂ :=
  (k • χ) l * b5_factor (Fin u.rank → ℤ) u.filtration u.weightOne Q l z ^ k

example (u : MarkedUniformization X) (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
    (χ : AddChar (Fin u.rank → ℤ) ℂ) (l : Fin u.rank → ℤ) (z : b5_V (Fin u.rank → ℤ) u.filtration) :
    u.characterFactor Q χ 0 l z = 1 := by
  simp only [characterFactor, zero_nsmul, AddChar.zero_apply, pow_zero, mul_one]

/-- The character sections are the cocycle sections of the character factor.
Source: definitions of `characterSectionsOn` and `cocycleSectionsOn`. -/
theorem characterSectionsOn_eq (u : MarkedUniformization X)
    (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)) (χ : AddChar (Fin u.rank → ℤ) ℂ) (k : ℕ)
    (U : Opens (ComplexPoint X)) :
    u.characterSectionsOn Q χ k U = u.cocycleSectionsOn (u.characterFactor Q χ k) U := rfl

/-- A projective atlas of the cover whose lift in the chart `i p` is the vector of coordinate ratios
`σ k / σ (i p)` of the presentation `𝔓`, read through the cover. Source: Griffiths–Harris,
*Principles of Algebraic Geometry* (1978), Ch. 0 §§2 and 4 (homogeneous coordinates of a projective
embedding; citation not checked against the text); Birkenhake–Lange, *Complex Abelian Varieties*,
2nd ed. (2004), §4.5 (citation not checked against the text). -/
structure IsSectionAtlas (u : MarkedUniformization X) {M : X.left.Modules} {N : ℕ}
    (𝔓 : M.ProjPresentation X.hom N) (A : bh8_ProjectiveAtlas u.dim u.lattice)
    (i : b5_V (Fin u.rank → ℤ) u.filtration → Fin (N + 1)) : Prop where
  N_eq : A.N = N
  mem_chart : ∀ p z, z ∈ A.U p → u.cover z ∈ Point.overOpen (𝔓.toProj ⁻¹ᵁ
    Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) (MvPolynomial.X (i p)))
  eval : ∀ p z, z ∈ A.U p → ∀ k : Fin (N + 1),
    A.s p z (Fin.cast (congrArg (· + 1) N_eq.symm) k) =
      Point.evaluate (𝔓.toProj ⁻¹ᵁ
          Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) (MvPolynomial.X (i p)))
        (𝔓.toProj.app _ (Proj.awayToSection _ (MvPolynomial.X (i p)) (ProjSpace.ratio ℂ N (i p) k)))
        (u.cover z)

example (u : MarkedUniformization X) {M : X.left.Modules} {N : ℕ}
    (𝔓 : M.ProjPresentation X.hom N) (A : bh8_ProjectiveAtlas u.dim u.lattice)
    (i : b5_V (Fin u.rank → ℤ) u.filtration → Fin (N + 1)) (h : u.IsSectionAtlas 𝔓 A i) :
    A.N = N := h.N_eq

/-- The preimage of the `i`-th standard chart `D₊(xᵢ)` under a projective presentation.
Source: Hartshorne, *Algebraic Geometry* (1977), II.7.1 (morphism to `ℙᴺ` given by sections;
citation not checked against the text). -/
abbrev chartOpen {M : X.left.Modules} {N : ℕ} (𝔓 : M.ProjPresentation X.hom N)
    (i : Fin (N + 1)) : X.left.Opens :=
  𝔓.toProj ⁻¹ᵁ
    Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) (MvPolynomial.X i)

/-- The coordinate ratio `xₖ / xᵢ` pulled back to the chart `chartOpen 𝔓 i`.
Source: Hartshorne, *Algebraic Geometry* (1977), II.7.1 (citation not checked against the text). -/
abbrev chartRatio {M : X.left.Modules} {N : ℕ} (𝔓 : M.ProjPresentation X.hom N)
    (i k : Fin (N + 1)) : Γ(X.left, chartOpen 𝔓 i) :=
  𝔓.toProj.app _ (Proj.awayToSection _ (MvPolynomial.X i) (ProjSpace.ratio ℂ N i k))

/-- The points of the cover lying over the chart `chartOpen 𝔓 i`.
Source: definition of `Point.overOpen`. -/
def chartDomain (u : MarkedUniformization X) {M : X.left.Modules} {N : ℕ}
    (𝔓 : M.ProjPresentation X.hom N) (i : Fin (N + 1)) :
    Set (b5_V (Fin u.rank → ℤ) u.filtration) :=
  u.cover ⁻¹' Point.overOpen (chartOpen 𝔓 i)

/-- The affine coordinates of the chart `chartOpen 𝔓 i`, read through the cover: the `k`-th entry is
the ratio `σ k / σ i` at the image point. Source: Griffiths–Harris, *Principles of Algebraic
Geometry* (1978), Ch. 0 §4 (citation not checked against the text). -/
def chartLift (u : MarkedUniformization X) {M : X.left.Modules} {N : ℕ}
    (𝔓 : M.ProjPresentation X.hom N) (i : Fin (N + 1))
    (z : b5_V (Fin u.rank → ℤ) u.filtration) : Fin (N + 1) → ℂ :=
  fun k ↦ Point.evaluate (chartOpen 𝔓 i) (chartRatio 𝔓 i k) (u.cover z)

example (u : MarkedUniformization X) {M : X.left.Modules} {N : ℕ}
    (𝔓 : M.ProjPresentation X.hom N) (i : Fin (N + 1))
    (z : b5_V (Fin u.rank → ℤ) u.filtration) :
    u.chartLift 𝔓 i z i = Point.evaluate (chartOpen 𝔓 i) (chartRatio 𝔓 i i) (u.cover z) := rfl

end MarkedUniformization

/-- Coordinates of the analytic line of `M` on the cover of every open, for the factor `e`,
compatible with restriction and with multiplication by holomorphic functions.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Thm. 2.2.3 and §2.1
(citation not checked against the text). -/
structure HasCocycleCoordinates (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (M : X.left.Modules) (u : MarkedUniformization X)
    (e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ) where
  sections : ∀ U : Opens (ComplexPoint X), ((analytifyModules X).obj M).val.obj (op U) ≃+
    u.cocycleSectionsOn e U
  restrict : ∀ {U V : Opens (ComplexPoint X)} (h : V ≤ U)
    (s : ((analytifyModules X).obj M).val.obj (op U)) (z : u.domain 0 V),
    (sections V (((analytifyModules X).obj M).val.map (homOfLE h).op s)).val z =
      (sections U s).val ⟨z.val, h z.2⟩
  smul : ∀ (U : Opens (ComplexPoint X)) (g : (analyticRing X).obj.obj (op U))
    (s : ((analytifyModules X).obj M).val.obj (op U)) (z : u.domain 0 U),
    (sections U (g • s)).val z =
      (show (f4_analytification X).atlas.holSubring (U : Set (ComplexPoint X)) from g).val
        ⟨u.cover (z.val + 0), z.2⟩ * (sections U s).val z

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (M : X.left.Modules) (u : MarkedUniformization X)
    (e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ)
    (h : HasCocycleCoordinates X M u e) : h.sections ⊤ 0 = 0 := map_zero _

/-- Character-factor coordinates are cocycle coordinates for the character factor, and conversely.
Source: definitions of `HasCharacterFactorCoordinates` and `HasCocycleCoordinates`. -/
def HasCharacterFactorCoordinates.equivCocycle {X : Over (Spec ↧ℂ)} [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (M : X.left.Modules) (u : MarkedUniformization X)
    (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)) (χ : AddChar (Fin u.rank → ℤ) ℂ) (k : ℕ) :
    HasCharacterFactorCoordinates X M u Q χ k ≃
      HasCocycleCoordinates X M u (u.characterFactor Q χ k) where
  toFun h := { sections := h.sections, restrict := h.restrict, smul := h.smul }
  invFun h := { sections := h.sections, restrict := h.restrict, smul := h.smul }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The conversion keeps the coordinates.
Source: definition of `HasCharacterFactorCoordinates.equivCocycle`. -/
theorem HasCharacterFactorCoordinates.equivCocycle_sections {X : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (M : X.left.Modules)
    (u : MarkedUniformization X) (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
    (χ : AddChar (Fin u.rank → ℤ) ℂ) (k : ℕ) (h : HasCharacterFactorCoordinates X M u Q χ k)
    (U : Opens (ComplexPoint X)) (s : ((analytifyModules X).obj M).val.obj (op U)) :
    ((HasCharacterFactorCoordinates.equivCocycle M u Q χ k h).sections U s).val =
      (h.sections U s).val := rfl

example {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (M : X.left.Modules) (u : MarkedUniformization X) (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
    (χ : AddChar (Fin u.rank → ℤ) ℂ) (k : ℕ) (h : HasCharacterFactorCoordinates X M u Q χ k) :
    (HasCharacterFactorCoordinates.equivCocycle M u Q χ k).symm
      (HasCharacterFactorCoordinates.equivCocycle M u Q χ k h) = h :=
  Equiv.symm_apply_apply _ h

/-- **The degree-one core of the positive Appell–Humbert classification.** For an invertible sheaf
embedding a smooth projective integral complex variety by its own sections, and any marked
uniformization, there are a Riemann form `Q` and a unitary character `χ` such that the analytic line
has character-factor coordinates for `(Q, χ)` in degree one. This is the part of
`PositiveAppellHumbertClassification` with `k = 1` in `IsAmpleBySections` and without the cube.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Thm. 2.2.3 and Prop. 4.5.2
(citation not checked against the text); Mumford, *Abelian Varieties*, 2nd ed. (1974), §2 (citation
not checked against the text). -/
def PositiveAppellHumbertClassification.DegreeOneCore : Prop :=
  ∀ (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (L : X.left.Modules), Scheme.Modules.IsInvertible L →
    Scheme.Modules.ClosedImmersionBySections L X.hom →
    ∀ (u : MarkedUniformization X),
      ∃ (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)) (χ : AddChar (Fin u.rank → ℤ) ℂ),
        b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q ∧ (∀ l, ‖χ l‖ = 1) ∧
        Nonempty (HasCharacterFactorCoordinates X L u Q χ 1)

example (h : PositiveAppellHumbertClassification.DegreeOneCore) (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (L : X.left.Modules)
    (hL : Scheme.Modules.IsInvertible L) (hE : Scheme.Modules.ClosedImmersionBySections L X.hom)
    (u : MarkedUniformization X) :
    ∃ (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)) (χ : AddChar (Fin u.rank → ℤ) ℂ),
      b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q ∧ (∀ l, ‖χ l‖ = 1) ∧
      Nonempty (HasCharacterFactorCoordinates X L u Q χ 1) :=
  h X L hL hE u

end HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
