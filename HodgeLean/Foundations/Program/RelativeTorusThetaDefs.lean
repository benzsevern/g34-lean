module

public import HodgeLean.Foundations.Program.RelativeTorusProjection
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective

@[expose] public section

noncomputable section

open AlgebraicGeometry.ComplexProjectiveSpace Manifold
open scoped BigOperators ContDiff LinearAlgebra.Projectivization TensorProduct

namespace HodgeLean.Foundations.Program

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type} [TopologicalSpace B] [ChartedSpace E B]

/-- The projection of a normalized complex coordinate to the original torus.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §1.1, period matrices. -/
def b2_thetaCover {g : ℕ} (L : b2_LatticeLocalSystem B)
    (F : ∀ b, Submodule ℂ (L.cFiber b)) (U : TopologicalSpace.Opens B)
    (coord : ∀ b : U, ((L.cFiber b) ⧸ F b) ≃ₗ[ℂ] (Fin g → ℂ)) :
    U × (Fin g → ℂ) → b2_totalSpace L F :=
  fun p ↦ ⟨p.1, QuotientAddGroup.mk ((coord p.1).symm p.2)⟩

example {g : ℕ} (L : b2_LatticeLocalSystem B) (F : ∀ b, Submodule ℂ (L.cFiber b))
    (U : TopologicalSpace.Opens B)
    (coord : ∀ b : U, ((L.cFiber b) ⧸ F b) ≃ₗ[ℂ] (Fin g → ℂ))
    (p : U × (Fin g → ℂ)) :
    b2_proj L F (b2_thetaCover L F U coord p) = p.1 := rfl

/-- Normalized periods in the convention `Dℤᵍ + Ωℤᵍ`. The integral marking
identifies the period columns with the given lattice, and its cross pairing
records the polarization type.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §4.2, Riemann relations. -/
structure b2_NormalizedThetaPeriods (L : b2_LatticeLocalSystem B)
    (F : ∀ b, Submodule ℂ (L.cFiber b)) (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (g : ℕ) (U : TopologicalSpace.Opens B) where
  degree : Fin g → ℕ
  degree_pos : ∀ i, 0 < degree i
  omega : U → Matrix (Fin g) (Fin g) ℂ
  omega_holomorphic : ∀ i j, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (fun b ↦ omega b i j)
  symmetric : ∀ b i j, omega b i j = omega b j i
  positive : ∀ (b : U) (x : Fin g → ℝ), x ≠ 0 →
    0 < ∑ i, ∑ j, x i * (omega b i j).im * x j
  coord : ∀ b : U, ((L.cFiber b) ⧸ F b) ≃ₗ[ℂ] (Fin g → ℂ)
  marking : ∀ b : U, ((Fin g → ℤ) × (Fin g → ℤ)) ≃ₗ[ℤ] L.fiber b
  periods : ∀ (b : U) (m n : Fin g → ℤ) (i : Fin g),
    coord b (b2_latticeMap (L.fiber b) (F b) (marking b (m, n))) i =
      (degree i : ℂ) * (m i : ℂ) + ∑ j, omega b i j * (n j : ℂ)
  pairing : ∀ (b : U) (m n m' n' : Fin g → ℤ),
    Q b (marking b (m, n)) (marking b (m', n')) =
      ∑ i, (degree i : ℤ) * (m i * n' i - n i * m' i)

example {g : ℕ} {L : b2_LatticeLocalSystem B} {F : ∀ b, Submodule ℂ (L.cFiber b)}
    {Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b)} {U : TopologicalSpace.Opens B}
    (P : b2_NormalizedThetaPeriods (E := E) L F Q g U) (i : Fin g) :
    0 < P.degree i := P.degree_pos i

/-- Level-three theta series indexed by the Fourier characters of `3D`.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., Ch. 3, theta functions in
normalized period coordinates. -/
def b2_levelThreeTheta {g : ℕ} (d : Fin g → ℕ)
    (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (a : ∀ i, Fin (3 * d i)) : ℂ :=
  ∑' n : Fin g → ℤ,
    let x := fun i ↦ (n i : ℂ) + ((a i).val : ℂ) / (3 * (d i : ℂ))
    Complex.exp (3 * Real.pi * Complex.I *
      ((∑ i, ∑ j, x i * Ω i j * x j) + 2 * ∑ i, x i * z i))

example {g : ℕ} (d : Fin g → ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (a : ∀ i, Fin (3 * d i)) :
    b2_levelThreeTheta d Ω 0 a =
      ∑' n : Fin g → ℤ,
        let x := fun i ↦ (n i : ℂ) + ((a i).val : ℂ) / (3 * (d i : ℂ))
        Complex.exp (3 * Real.pi * Complex.I *
          ((∑ i, ∑ j, x i * Ω i j * x j) + 2 * ∑ i, x i * (0 : Fin g → ℂ) i)) := rfl

namespace RelativeTorusThetaProofs

/-- The exponent of one theta summand, as a linear map of the period and point.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., Ch. 3. -/
def levelThreeThetaExponent {g : ℕ} (x : Fin g → ℂ) :
    ((Fin g → Fin g → ℂ) × (Fin g → ℂ)) →L[ℂ] ℂ :=
  let evalRow (i : Fin g) :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g ↦ Fin g → ℂ) i
  let evalEntry (i : Fin g) :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g ↦ ℂ) i
  let fstMap := ContinuousLinearMap.fst ℂ (Fin g → Fin g → ℂ) (Fin g → ℂ)
  let sndMap := ContinuousLinearMap.snd ℂ (Fin g → Fin g → ℂ) (Fin g → ℂ)
  (3 * Real.pi * Complex.I : ℂ) •
    ((∑ i, ∑ j, (x i * x j) • ((evalEntry j).comp ((evalRow i).comp fstMap))) +
      (2 : ℂ) • ∑ i, x i • ((evalEntry i).comp sndMap))

example {g : ℕ} (x : Fin g → ℂ)
    (q : (Fin g → Fin g → ℂ) × (Fin g → ℂ)) :
    levelThreeThetaExponent x q = 3 * Real.pi * Complex.I *
      ((∑ i, ∑ j, x i * q.1 i j * x j) + 2 * ∑ i, x i * q.2 i) := by
  simp only [levelThreeThetaExponent, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.add_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  congr 1
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ mul_right_comm (x i) (x j) (q.1 i j)

end RelativeTorusThetaProofs

/-- The local projective chart data consumed by the relative projectivity interface.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., Theorem 4.5.1 and the
affine charts of projective space. -/
def b2_ThetaLocalCoordinates {g : ℕ} (L : b2_LatticeLocalSystem B)
    (F : ∀ b, Submodule ℂ (L.cFiber b)) (hw : ∀ b, b2_IsWeightOne (L.fiber b) (F b))
    [ChartedSpace (E × (Fin g → ℂ)) (b2_totalSpace L F)]
    (U : TopologicalSpace.Opens B) (N : ℕ)
    (j : ↥(U.comap ⟨b2_proj L F, (b2_proj_isProperMap (E := E) L F hw).continuous⟩) →
      Projectivization ℂ (CoordinateSpace N)) : Prop :=
  let T := ↥(U.comap ⟨b2_proj L F,
    (b2_proj_isProperMap (E := E) L F hw).continuous⟩)
  Continuous j ∧
    (∀ ⦃x y : T⦄, b2_proj L F x.1 = b2_proj L F y.1 → j x = j y → x = y) ∧
    ∀ p : T, ∃ (V : TopologicalSpace.Opens (b2_totalSpace L F)) (_ : p.1 ∈ V)
      (hV : ∀ x : V, b2_proj L F x.1 ∈ U)
      (i : Fin (N + 1)) (s : b2_totalSpace L F → CoordinateSpace N),
      (∀ x : V, s x.1 i = 1) ∧
      (∀ x : V, ∃ hn : s x.1 ≠ 0, Projectivization.mk ℂ (s x.1) hn = j ⟨x.1, hV x⟩) ∧
      let f := fun x : b2_totalSpace L F ↦ (b2_proj L F x, s x)
      ContMDiffOn 𝓘(ℂ, E × (Fin g → ℂ)) (𝓘(ℂ, E).prod 𝓘(ℂ, CoordinateSpace N)) ω f V ∧
      ∀ x : V, Function.Injective
        (mfderivWithin 𝓘(ℂ, E × (Fin g → ℂ)) (𝓘(ℂ, E).prod 𝓘(ℂ, CoordinateSpace N)) f V x.1)

example {g : ℕ} (L : b2_LatticeLocalSystem B)
    (F : ∀ b, Submodule ℂ (L.cFiber b)) (hw : ∀ b, b2_IsWeightOne (L.fiber b) (F b))
    [ChartedSpace (E × (Fin g → ℂ)) (b2_totalSpace L F)]
    (U : TopologicalSpace.Opens B) (N : ℕ)
    (j : ↥(U.comap ⟨b2_proj L F, (b2_proj_isProperMap (E := E) L F hw).continuous⟩) →
      Projectivization ℂ (CoordinateSpace N))
    (h : b2_ThetaLocalCoordinates (E := E) (g := g) L F hw U N j) : Continuous j := h.1

end HodgeLean.Foundations.Program
