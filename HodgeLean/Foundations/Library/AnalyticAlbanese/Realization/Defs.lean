module

public import HodgeLean.Foundations.Library.AnalyticAlbanese.Defs
public import HodgeLean.Adapters.AbelianHomPullback
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-! # Cross-variety rational lattice constructions

The transpose acts on covectors; integral matrices act on actual lattice vectors.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations.Program
open scoped TensorProduct CategoryTheory.MonObj
namespace HodgeLean.Foundations.AnalyticAlbanese.Realization

/-- The integral map between the two coordinate lattices.
Source: Birkenhake–Lange, Complex Abelian Varieties, §1.2. -/
def integralMap {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℤ) :
    (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ) := Matrix.toLin' B

example : integralMap (1 : Matrix (Fin 2) (Fin 2) ℤ) (fun _ ↦ 3) 0 = 3 := by
  simp [integralMap]

/-- Rational pullback has the opposite direction to the lattice map.
Source: Birkenhake–Lange, §1.2 (rational representation). -/
def dualPullback {m n : ℕ} (T : Matrix (Fin n) (Fin m) ℚ) :
    (Fin n → ℚ) →ₗ[ℚ] (Fin m → ℚ) := Matrix.toLin' T.transpose

example : dualPullback (1 : Matrix (Fin 2) (Fin 2) ℚ) (fun _ ↦ 3) 0 = 3 := by
  simp [dualPullback]

/-- Extend covector coordinates over an integral basis, with rational coefficients.
Source: Hatcher, Algebraic Topology, §3.1 (degree-one universal coefficients). -/
def latticeFunctional {r : ℕ} {Λ : Type} [AddCommGroup Λ] [Module ℤ Λ]
    (b : Module.Basis (Fin r) ℤ Λ) : (Fin r → ℚ) →ₗ[ℚ] (Λ →+ ℚ) where
  toFun v := (b.constr ℚ v).toAddMonoidHom
  map_add' v w := by ext l; exact congrArg (fun f : Λ →ₗ[ℤ] ℚ ↦ f l) (map_add (b.constr ℚ) v w)
  map_smul' c v := by ext l; exact congrArg (fun f : Λ →ₗ[ℤ] ℚ ↦ f l) (map_smul (b.constr ℚ) c v)

example {r : ℕ} {Λ : Type} [AddCommGroup Λ] [Module ℤ Λ]
    (b : Module.Basis (Fin r) ℤ Λ) (v : Fin r → ℚ) (i : Fin r) :
    latticeFunctional b v (b i) = v i := b.constr_basis ℚ v i

variable (X Y : Over (Spec ↧ℂ)) [GrpObj X] [GrpObj Y]
  [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
  [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]

/-- The specified rational map on H¹, constructed through the actual S12 periods.
Source: Birkenhake–Lange, §1.2; `abelianPeriodEquiv`. -/
def periodAction (T : Matrix (Fin (2 * dim Y.left)) (Fin (2 * dim X.left)) ℚ) :
    HQ Y 1 →ₗ[ℚ] HQ X 1 :=
  (abelianPeriodEquiv X).symm.toLinearMap ∘ₗ
    latticeFunctional (abelianLatticeBasis X) ∘ₗ dualPullback T ∘ₗ
      LinearMap.pi (fun i ↦ (LinearMap.proj (abelianLatticeBasis Y i)).comp (abelianPeriod Y))

example (T : Matrix (Fin (2 * dim Y.left)) (Fin (2 * dim X.left)) ℚ)
    (x : HQ Y 1) :
    abelianPeriodEquiv X (periodAction X Y T x) =
      latticeFunctional (abelianLatticeBasis X)
        (dualPullback T (fun i ↦ abelianPeriod Y x (abelianLatticeBasis Y i))) := by
  exact (abelianPeriodEquiv X).apply_symm_apply _

/-- Transport an integral matrix through the two fixed S12 integral bases.
Source: Birkenhake–Lange, §1.1–1.2. -/
def periodLatticeMap (B : Matrix (Fin (2 * dim Y.left)) (Fin (2 * dim X.left)) ℤ) :
    abelianPeriodLattice X →ₗ[ℤ] abelianPeriodLattice Y :=
  (abelianLatticeBasis Y).equivFun.symm.toLinearMap ∘ₗ integralMap B ∘ₗ
    (abelianLatticeBasis X).equivFun.toLinearMap

example (B : Matrix (Fin (2 * dim Y.left)) (Fin (2 * dim X.left)) ℤ) :
    periodLatticeMap X Y B 0 = 0 := map_zero _

example (i : Fin (2 * dim X.left)) :
    periodLatticeMap X X (1 : Matrix (Fin (2 * dim X.left))
      (Fin (2 * dim X.left)) ℤ) (abelianLatticeBasis X i) =
        abelianLatticeBasis X i ∧ abelianLatticeBasis X i ≠ 0 := by
  constructor
  · simp [periodLatticeMap, integralMap]
  · exact (abelianLatticeBasis X).ne_zero i

end HodgeLean.Foundations.AnalyticAlbanese.Realization
