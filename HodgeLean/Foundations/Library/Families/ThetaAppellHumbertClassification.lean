module

public import HodgeLean.Foundations.Library.Families.ThetaAmpleUniformization
public import HodgeLean.Foundations.LefschetzOneOne.GagaAnalytifyGlobalSections
public import HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObjDefs
public import HodgeLean.Foundations.Program.TorusAlgebraizationB52TwistedSections

/-! # Factor coordinates for a given ample line and its tensor cube -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open HodgeLean.Foundations.Analytic HodgeLean.Foundations.AutomorphyLineBundle
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObj
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

namespace MarkedUniformization

variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- The cover of an analytic open after translating the uniformizing map.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §§1.1 and 2.4 (checked against source). -/
abbrev domain (u : MarkedUniformization X) (a : b5_V (Fin u.rank → ℤ) u.filtration)
    (U : Opens (ComplexPoint X)) : Set (b5_V (Fin u.rank → ℤ) u.filtration) :=
  (fun z ↦ u.cover (z + a)) ⁻¹' (U : Set (ComplexPoint X))

/-- A lattice shift preserves the domain of a section under the translated cover.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 1.1.1 (checked against source). -/
def shift (u : MarkedUniformization X) {a : b5_V (Fin u.rank → ℤ) u.filtration}
    {U : Opens (ComplexPoint X)} (l : Fin u.rank → ℤ) (z : u.domain a U) : u.domain a U :=
  ⟨z.val + b5_lattice (Fin u.rank → ℤ) u.filtration l, by
    have hp := (u.fibres (z.val + a) (z.val + b5_lattice (Fin u.rank → ℤ) u.filtration l + a)).mpr
      ⟨l, add_right_comm _ _ _⟩
    change u.cover (z.val + b5_lattice (Fin u.rank → ℤ) u.filtration l + a) ∈ U
    rw [← hp]
    exact z.2⟩

/-- Holomorphic sections of the indicated tensor power in factor coordinates over a translated open.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §§2.1 and 3.1 (checked against source). -/
def factorSectionsOn (u : MarkedUniformization X)
    (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)) (k : ℕ)
    (a : b5_V (Fin u.rank → ℤ) u.filtration) (U : Opens (ComplexPoint X)) :
    Submodule ℂ (u.domain a U → ℂ) where
  carrier := { s | s ∈ holomorphicOn (u.domain a U) ∧
    ∀ l z, s (u.shift l z) = b5_factor (Fin u.rank → ℤ) u.filtration u.weightOne Q l z.val ^ k * s z }
  zero_mem' := ⟨(holomorphicOn _).zero_mem, fun _ _ ↦ (mul_zero _).symm⟩
  add_mem' := fun {s t} hs ht ↦ ⟨(holomorphicOn _).add_mem hs.1 ht.1, fun l z ↦ by
    simp only [Pi.add_apply, hs.2 l z, ht.2 l z, mul_add]⟩
  smul_mem' := fun c s hs ↦ ⟨(holomorphicOn _).smul_mem c hs.1, fun l z ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, hs.2 l z, mul_left_comm]⟩

example (u : MarkedUniformization X) (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)) (k : ℕ)
    (a : b5_V (Fin u.rank → ℤ) u.filtration) (U : Opens (ComplexPoint X)) :
    (0 : u.domain a U → ℂ) ∈ u.factorSectionsOn Q k a U :=
  (u.factorSectionsOn Q k a U).zero_mem

end MarkedUniformization

/-- The actual analytic line has factor coordinates on every open, compatible with restriction
and multiplication by holomorphic functions.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Thm. 2.2.3 and §2.1 (checked against source). -/
structure HasFactorCoordinates (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (L : X.left.Modules) (u : MarkedUniformization X)
    (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)) (k : ℕ)
    (a : b5_V (Fin u.rank → ℤ) u.filtration) where
  sections : ∀ U : Opens (ComplexPoint X), ((analytifyModules X).obj L).val.obj (op U) ≃+
    u.factorSectionsOn Q k a U
  restrict : ∀ {U V : Opens (ComplexPoint X)} (h : V ≤ U)
    (s : ((analytifyModules X).obj L).val.obj (op U)) (z : u.domain a V),
    (sections V (((analytifyModules X).obj L).val.map (homOfLE h).op s)).val z =
      (sections U s).val ⟨z.val, h z.2⟩
  smul : ∀ (U : Opens (ComplexPoint X)) (g : (analyticRing X).obj.obj (op U))
    (s : ((analytifyModules X).obj L).val.obj (op U)) (z : u.domain a U),
    (sections U (g • s)).val z =
      (show (f4_analytification X).atlas.holSubring (U : Set (ComplexPoint X)) from g).val
        ⟨u.cover (z.val + a), z.2⟩ * (sections U s).val z

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (L : X.left.Modules) (u : MarkedUniformization X) (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
    (k : ℕ) (a : b5_V (Fin u.rank → ℤ) u.filtration) (h : HasFactorCoordinates X L u Q k a) :
    h.sections ⊤ 0 = 0 := map_zero _

namespace MarkedUniformization

variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- Sections of the power of a factor with a unitary character twist, on the original cover.
The character of the power is the corresponding power of the first character.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §2.2 and Lemma 2.4.7
(checked against source). -/
def characterSectionsOn (u : MarkedUniformization X)
    (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)) (χ : AddChar (Fin u.rank → ℤ) ℂ) (k : ℕ)
    (U : Opens (ComplexPoint X)) : Submodule ℂ (u.domain 0 U → ℂ) where
  carrier := {s | s ∈ holomorphicOn (u.domain 0 U) ∧
    ∀ l z, s (u.shift l z) =
      ((k • χ) l * b5_factor (Fin u.rank → ℤ) u.filtration u.weightOne Q l z.val ^ k) * s z}
  zero_mem' := ⟨(holomorphicOn _).zero_mem, fun _ _ ↦ (mul_zero _).symm⟩
  add_mem' := fun hs ht ↦ ⟨(holomorphicOn _).add_mem hs.1 ht.1, fun l z ↦ by
    simp only [Pi.add_apply, hs.2 l z, ht.2 l z, mul_add]⟩
  smul_mem' := fun c _ hs ↦ ⟨(holomorphicOn _).smul_mem c hs.1, fun l z ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, hs.2 l z, mul_left_comm]⟩

end MarkedUniformization

/-- The inverse Appell–Humbert comparison in the original cover coordinates on every open.
Here `χ` is the ratio of the actual semicharacter to the canonical semicharacter for `Q`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Thm. 2.2.3 and
Lem. 2.4.7 (checked against source). -/
structure HasCharacterFactorCoordinates (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (L : X.left.Modules) (u : MarkedUniformization X)
    (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)) (χ : AddChar (Fin u.rank → ℤ) ℂ) (k : ℕ) where
  sections : ∀ U : Opens (ComplexPoint X), ((analytifyModules X).obj L).val.obj (op U) ≃+
    u.characterSectionsOn Q χ k U
  restrict : ∀ {U V : Opens (ComplexPoint X)} (h : V ≤ U)
    (s : ((analytifyModules X).obj L).val.obj (op U)) (z : u.domain 0 V),
    (sections V (((analytifyModules X).obj L).val.map (homOfLE h).op s)).val z =
      (sections U s).val ⟨z.val, h z.2⟩
  smul : ∀ (U : Opens (ComplexPoint X)) (g : (analyticRing X).obj.obj (op U))
    (s : ((analytifyModules X).obj L).val.obj (op U)) (z : u.domain 0 U),
    (sections U (g • s)).val z =
      (show (f4_analytification X).atlas.holSubring (U : Set (ComplexPoint X)) from g).val
        ⟨u.cover (z.val + 0), z.2⟩ * (sections U s).val z

/-- Inverse Appell–Humbert for the analytification of an ample line on a marked complex abelian
variety. The positive form specifies the canonical factor. The unitary character specifies the
actual semicharacter relative to that factor, and tensoring cubes the same factor.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Thm. 2.2.3,
Lem. 2.4.7 and Prop. 4.5.2 (checked against source). -/
def PositiveAppellHumbertClassification : Prop :=
  ∀ (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (L : X.left.Modules), Scheme.Modules.IsInvertible L → IsAmpleBySections L X.hom →
    ∀ (u : MarkedUniformization X),
      ∃ (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)) (χ : AddChar (Fin u.rank → ℤ) ℂ),
        b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q ∧ (∀ l, ‖χ l‖ = 1) ∧
        Nonempty (HasCharacterFactorCoordinates X L u Q χ 1) ∧
        Nonempty (HasCharacterFactorCoordinates X (L.tensorPow 3) u Q χ 3)

end HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

#print axioms HodgeLean.Foundations.Library.Families.ThetaAmpleComparison.PositiveAppellHumbertClassification
