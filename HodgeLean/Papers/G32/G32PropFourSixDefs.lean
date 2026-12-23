module

public import HodgeLean.Foundations.Program.G32AssemblyInterfaces
public import HodgeLean.Foundations.Program.CyclotomicWeilDefs
public import HodgeLean.Foundations.Program.PrymTheoremAOpenSupply
public import HodgeLean.Foundations.Program.PrymFamilyB4Defs
public import HodgeLean.Papers.PapersG32Certificates
public import HodgeLean.Papers.PapersSupply
import HodgeLean.Papers.PrymFamilyCharacterProofs
public import HodgeLean.Adapters.PWTheorem42NoPull

@[expose] public section


/-! # Carriers for G32 Proposition 4.6 as an assembly

The G32 group and its natural representation, cyclic suppliers and their exponents, the
geometric realization of one fibre inside the Jacobian of its cover, Schoen's supplier input,
and Milne's invariance input on the powers of that Jacobian. The two literature inputs are
structures of propositions; no field asserts algebraicity of the Weil classes of the fibre, a
character identity, or a contraction.
-/

noncomputable section

open scoped TensorProduct CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Papers HodgeLean.Foundations
open HodgeLean.Foundations.Symplectic

namespace HodgeLean.Foundations.Program

/-! ## Numerical accounting -/

/-- The cyclotomic determinant degree and the quadratic determinant degree on a
primitive supplier with cyclotomic rank `h`. The second coordinate is the dimension
of the primitive abelian variety, hence its quadratic middle determinant degree
when the restricted action is of Weil type. This is numerical accounting only;
no realization or field action is supplied by this definition.
Source: G32 v0.16, Section 4.1 (the spaces `V_t` and `W_F`) and Proposition 4.6,
proof, paragraph Degrees; `HodgeLean.RealDefs.weilClassOf`.
-/
def g32p_supplierDegrees (m h : ℕ) : ℕ × ℕ :=
  (h, Nat.totient m * h / 2)

example : g32p_supplierDegrees 3 10 = (10, 10) := by decide

example : g32p_supplierDegrees 6 226 = (226, 226) := by decide

example : g32p_supplierDegrees 12 42120 = (42120, 84240) := by decide

example : g32p_supplierDegrees 15 67392 = (67392, 269568) := by decide

example : (g32p_supplierDegrees 12 42120).1 ≠
    (g32p_supplierDegrees 12 42120).2 := by decide

example : (g32p_supplierDegrees 15 67392).1 ≠
    (g32p_supplierDegrees 15 67392).2 := by decide

/-! ## The group and its representations -/

/-- Nondegeneracy check: the natural representation has multiplicity `m_ρ = 6`, the rank of the
sixfolds, rather than zero.
Source: G32 v0.16, proof of Lemma 3.6 ("`m_ρ = -8 + 12 + 2 = 6`"); `g32h_multCW_classRep_aux`. -/
example : g32p_cwMult g32p_rho = 6 := by
  have h := g32h_multCW_classRep_aux g32h_omega g32h_omega_sq_add
  unfold g32h_multCW at h
  unfold g32p_cwMult
  have hd : Module.finrank ℂ g32p_rho = 4 := by
    change Module.finrank ℂ (Fin 4 → ℂ) = 4
    simp
  have key : ∀ M : Matrix (Fin 4) (Fin 4) ℂ,
      Module.finrank ℂ (LinearMap.range (Matrix.toLin' M - 1)) = (M - 1).rank := by
    intro M
    have hM : Matrix.toLin' M - 1 = Matrix.toLin' (M - 1) := by
      rw [map_sub, Matrix.toLin'_one, Module.End.one_eq_id]
    rw [hM]
    rfl
  have hr : ∀ j, Module.finrank ℂ (LinearMap.range (g32p_rho.ρ (g32p_classDatum j) - 1)) =
      (g32h_classRep g32h_omega j - 1).rank := fun j => key _
  rw [hd]
  simp only [hr]
  push_cast
  linarith

/-- A representation is self-dual when its character is real.
Source: G32 v0.16, Subsection 4.2 (orthogonal, quaternionic and non-self-dual `τ`). -/
def g32p_SelfDual (τ : FDRep ℂ g32p_G) : Prop :=
  ∀ g, star (τ.character g) = τ.character g

example (τ : FDRep ℂ g32p_G) (h : g32p_SelfDual τ) (g : g32p_G) :
    star (τ.character g) = τ.character g := h g

/-- A quaternionic representation: self-dual with Frobenius–Schur indicator `-1`.
Source: G32 v0.16, Subsection 4.2; Serre, *Linear representations of finite groups*, §13.2,
Proposition 39. -/
def g32p_Quaternionic (τ : FDRep ℂ g32p_G) : Prop :=
  g32p_SelfDual τ ∧ ∑ g, τ.character (g * g) = -(Fintype.card g32p_G : ℂ)

example (τ : FDRep ℂ g32p_G) (h : g32p_Quaternionic τ) : g32p_SelfDual τ := h.1

/-! ## Suppliers -/

/-- A supplier of order three on the whole group, provided a surjective character exists. -/
example (χ : (⊤ : Subgroup g32p_G) →* Multiplicative (ZMod 3)) (hχ : Function.Surjective χ) :
    g32p_Supplier := ⟨⊤, 3, le_rfl, χ, hχ⟩

/-- A part has a positive cyclotomic rank. -/
example {J : Over (Spec ↧ℂ)} [GrpObj J] [IsCommMonObj J] [IsIntegral J.left] [Smooth J.hom]
    [IsProjective J.hom] {aut : g32p_G → (J ⟶ J)} {S : g32p_Supplier} (P : g32p_Part J aut S) : 0 < 2 * P.k :=
  Nat.mul_pos (by norm_num) P.act.cyc_positive

/-- Nondegeneracy check: `-1` lies in `S(J)`, so invariance is a genuine condition; it kills every
class of odd degree.
Source: Milne (1999), §1 (`S(A)` contains the scalars `±1`). -/
example (J : Over (Spec ↧ℂ)) [GrpObj J] [IsCommMonObj J] [IsIntegral J.left]
    [Smooth J.hom] [IsProjective J.hom] (pol : HQ J 2) : -1 ∈ g32p_lefschetz J pol := by
  have h2 : exteriorPower.map 2 (-1 : Module.End ℂ (ℂ ⊗[ℚ] HQ J 1)) = LinearMap.id := by
    apply exteriorPower.linearMap_ext
    ext v
    simp only [LinearMap.compAlternatingMap_apply, exteriorPower.map_apply_ιMulti,
      LinearMap.id_apply]
    have hv : (⇑(-1 : Module.End ℂ (ℂ ⊗[ℚ] HQ J 1)) ∘ v) = fun i => (-1 : ℂ) • v i := by
      funext i
      simp
    rw [hv, AlternatingMap.map_smul_univ]
    simp
  refine ⟨isUnit_one.neg, fun f _ => LinearMap.ext fun x => by simp, ?_⟩
  rw [h2, LinearMap.id_apply]

end HodgeLean.Foundations.Program
