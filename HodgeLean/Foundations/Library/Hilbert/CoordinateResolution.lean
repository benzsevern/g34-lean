module

public import HodgeLean.Foundations.Library.Hilbert.WordNaturality
public import HodgeLean.Foundations.Library.Hilbert.NextToTop
public import HodgeLean.Foundations.Library.Hilbert.CechExactSequence

@[expose] public section

/-! # Higher coordinate relations on the native Čech cochains -/
noncomputable section
open ProjSpaceCech
namespace HodgeLean.Foundations.Library.Hilbert

namespace CoordinateWords
variable {ι σ : Type} {V : σ → Type}
variable [∀ s, AddCommGroup (V s)] [∀ s, Module ℂ (V s)]

/-- Evaluate every word coefficient at one chart. -/
def evaluate (s : σ) (k : ℕ) :
    CoordinateWords ι (∀ s, V s) k →ₗ[ℂ] CoordinateWords ι (V s) k :=
  CoordinateWords.map (ι := ι) (LinearMap.proj s) k

/-- Assemble word coefficients independently over charts. -/
def assemble : (k : ℕ) →
    (∀ s, CoordinateWords ι (V s) k) →ₗ[ℂ] CoordinateWords ι (∀ s, V s) k
  | 0 => LinearMap.id
  | k + 1 => LinearMap.pi fun j => (assemble k).comp
      (LinearMap.pi fun s =>
        (LinearMap.proj (R := ℂ) (φ := fun _ : ι => CoordinateWords ι (V s) k) j).comp
          (LinearMap.proj (R := ℂ) (φ := fun s : σ => CoordinateWords ι (V s) (k + 1)) s))

@[simp] theorem evaluate_assemble (k : ℕ) (a : ∀ s, CoordinateWords ι (V s) k) (s : σ) :
    evaluate (ι := ι) (V := V) s k (assemble (ι := ι) (V := V) k a) = a s := by
  induction k with
  | zero => rfl
  | succ k ih => exact funext fun j => ih (fun s => a s j)

@[simp] theorem assemble_evaluate (k : ℕ) (a : CoordinateWords ι (∀ s, V s) k) :
    assemble (ι := ι) (V := V) k (fun s => evaluate (ι := ι) (V := V) s k a) = a := by
  induction k with
  | zero => rfl
  | succ k ih => exact funext fun j => ih (a j)

theorem evaluate_ext (k : ℕ) {a b : CoordinateWords ι (∀ s, V s) k}
    (h : ∀ s, evaluate (ι := ι) (V := V) s k a = evaluate (ι := ι) (V := V) s k b) : a = b := by
  rw [← assemble_evaluate k a, ← assemble_evaluate k b]
  exact congrArg _ (funext h)
end CoordinateWords

/-- The coordinate multiplication on cochains between adjacent twists. -/
abbrev coordinateCochain {n : ℕ} (D : GradedModule ℂ n) (i : ℕ) (t : ℤ)
    (j : Fin (n + 1)) :=
  GradedModule.Hom.cochainMap (coordinateTwistHom D t j) i

theorem coordinateCochain_commute {n : ℕ} (D : GradedModule ℂ n) (i : ℕ)
    (t : ℤ) (j l : Fin (n + 1)) :
    (coordinateCochain D i (t + 1) j).comp (coordinateCochain D i t l) =
      (coordinateCochain D i (t + 1) l).comp (coordinateCochain D i t j) := by
  apply LinearMap.ext
  intro a
  funext s
  exact coordinateSection_commute D t _ j l (a s)
end HodgeLean.Foundations.Library.Hilbert
