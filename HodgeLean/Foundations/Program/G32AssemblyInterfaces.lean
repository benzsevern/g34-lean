module

public import HodgeLean.Adapters.AbelianHodgeDischarge
public import HodgeLean.Adapters.AbelianHomPullbackDefs
public import HodgeLean.Adapters.CupProductOf
public import HodgeLean.Adapters.PWTheorem42NoPull
public import HodgeLean.Adapters.TorusCohomology
public import HodgeLean.Blocks.Weil.RationalKernel
public import HodgeLean.Foundations.ComplexSheafSingular
public import HodgeLean.Foundations.Program.CyclotomicWeilDefs
public import HodgeLean.Foundations.Program.G32GroupDefs
public import HodgeLean.Foundations.Program.G32SupplierDefs
public import HodgeLean.Foundations.Program.LefschetzPowerInvariantsDefs
public import HodgeLean.Foundations.Program.PrymFamilyB4Defs
public import HodgeLean.Foundations.Program.PrymTheoremAOpenSupply
public import HodgeLean.Foundations.Symplectic
public import HodgeLean.Papers.G32MatrixResults
public import HodgeLean.Papers.PapersArithmeticDefs
public import HodgeLean.Papers.PapersSupply
public import HodgeLean.Papers.PapersSupplyDefs
public import HodgeLean.Papers.PrymFamilyInterfaces
public import HodgeLean.Papers.WeilIsogenyInterfaces
public import HodgeLean.RealDefs.F1569
public import HodgeLean.RealDefs.Operations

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

/-- The natural representation `ρ` of `G` on `ℂ⁴`, by the matrices themselves.
Source: G32 v0.16, Subsection 3.3 ("its natural representation `ρ` on `V_ρ = K⁴`"). -/
def g32p_rho : FDRep ℂ g32p_G :=
  FDRep.of ((Matrix.toLinAlgEquiv' : Matrix (Fin 4) (Fin 4) ℂ ≃ₐ[ℂ] _).toMonoidHom.comp
    b4b_toMatrix)

/-- The thirteen representatives of the class datum, as elements of `G`: `r₁` six times, `r₂`
six times and `x²` once.
Source: G32 v0.16, Definition 3.5; `g32h_classRep`. -/
def g32p_classDatum (j : Fin 13) : g32p_G :=
  ⟨g32h_classRep g32h_omega j, by
    unfold g32h_classRep
    split_ifs
    · exact Submonoid.subset_closure (by simp)
    · exact Submonoid.subset_closure (by simp)
    · exact Submonoid.mul_mem _ (Submonoid.subset_closure (by simp))
        (Submonoid.subset_closure (by simp))⟩

/-- The class datum as a list, the format of `papersExpsList`.
Source: G32 v0.16, Definition 3.5. -/
def g32p_classList : List g32p_G := List.ofFn g32p_classDatum

/-- The Chevalley–Weil multiplicity `m_τ = -2 d + Σ_j c_τ(g_j)` of a representation over the
class datum, with `c_τ(g) = rk(τ(g) - 1)`. For a nontrivial irreducible `τ` this is the
multiplicity of `τ` in `H¹(C, ℂ)` of every cover with this class datum.
Source: G32 v0.16, Proposition 3.1 (first formula) and Definition 3.5. -/
def g32p_cwMult (τ : FDRep ℂ g32p_G) : ℤ :=
  -2 * (Module.finrank ℂ τ : ℤ) +
    ∑ j : Fin 13, (Module.finrank ℂ (LinearMap.range (τ.ρ (g32p_classDatum j) - 1)) : ℤ)

/-- The exponents of a supplier over the class datum, in `1, …, m - 1`.
Source: G32 v0.16, Subsection 4.1 (branch points of `C/ker χ → C/H′` and their exponents);
`papersExpsList`. -/
def g32p_exponents (S : g32p_Supplier) : List ℕ :=
  papersExpsList S.H S.χ g32p_classList

/-- The case where Schoen's Sublemma 2.9 applies: every exponent `α` has a prime `p ∣ m` with
`p ∤ α`. Otherwise (for instance `m = 12` with every exponent `6`, rows 13–15) the prime it
chooses does not exist, and G32 Lemma 4.3 replaces that step.
Source: Schoen (1988), Sublemma 2.9, p. 19; G32 v0.16, Lemma 4.3 and the paragraph before it. -/
def g32p_PrimeAvailable (S : g32p_Supplier) : Prop :=
  ∀ a ∈ g32p_exponents S, ∃ p, p.Prime ∧ p ∣ S.m ∧ ¬ p ∣ a

/-- The multiplicity `⟨χ_{H¹}, χ_τ⟩` of a complex representation `τ` in `H¹(J; ℂ)`, for `G`
acting on `J` through `aut`, computed from the traces of the pullbacks.
Source: Serre, *Linear representations of finite groups*, §2.3, Theorem 4. -/
def g32p_multiplicity {J : Over (Spec ↧ℂ)} [IsIntegral J.left] [Smooth J.hom]
    [IsProjective J.hom] (aut : g32p_G → (J ⟶ J)) (τ : FDRep ℂ g32p_G) : ℂ :=
  (Fintype.card g32p_G : ℂ)⁻¹ *
    ∑ g, ((LinearMap.trace ℚ (HQ J 1) (homPullback (aut g) 1) : ℚ) : ℂ) * star (τ.character g)

/-- The projector onto the sum of the `ρ`- and `ρ̄`-isotypic parts of `H¹(J; ℂ)`:
`(4/|G|) Σ_g (χ_ρ(g) + χ̄_ρ(g)) g^*`.
Source: Serre, *Linear representations of finite groups*, §2.6, Theorem 8. -/
def g32p_rhoProjector {J : Over (Spec ↧ℂ)} [IsIntegral J.left] [Smooth J.hom]
    [IsProjective J.hom] (aut : g32p_G → (J ⟶ J)) : Module.End ℂ (ℂ ⊗[ℚ] HQ J 1) :=
  ((4 : ℂ) / Fintype.card g32p_G) • ∑ g,
    ((b4b_toMatrix g).trace + star (b4b_toMatrix g).trace) •
      (homPullback (aut g) 1).baseChange ℂ

/-- An admissible supplier for a cover: simple exponents over the class datum and a nonzero
primitive part, which is `h > 0`.
Source: G32 v0.16, Subsection 4.1 ("admissible if `h > 0` and `α` is simple"). -/
def g32p_Admissible {J : Over (Spec ↧ℂ)} [IsIntegral J.left] [Smooth J.hom]
    [IsProjective J.hom] (aut : g32p_G → (J ⟶ J)) (S : g32p_Supplier) : Prop :=
  IsSimpleExps S.m (g32p_exponents S) ∧ g32p_primitive aut S ≠ ⊥

attribute [instance] g32p_Part.grp g32p_Part.comm g32p_Part.integral g32p_Part.smooth
  g32p_Part.projective

/-- **The realization of a fibre `A` as `A_ρ(C)` inside the Jacobian of a `G₃₂`-cover with the
class datum.** The Jacobian `J`, the action of `G` by group automorphisms, Chevalley–Weil
multiplicities, an invariant polarization, the factor `A` as the image of an element
of `ℤ[G]` in the `ρ`-block with a central element `λI` inducing the Weil action, and the
primitive part of every admissible supplier. No field asserts algebraicity, a character identity
or a contraction.
Source: G32 v0.16, Subsection 3.2 (Definition 3.2 and Lemma 3.3), Proposition 3.1, Lemma 3.6,
Subsection 4.1; Birkenhake–Lange, *Complex Abelian Varieties*, §11.2 (Jacobians) and Ch. 12. -/
structure g32p_Cover (A : g32t_Sixfold) where
  /-- The Jacobian `J(C)`. -/
  J : Over (Spec ↧ℂ)
  [grp : GrpObj J]
  [comm : IsCommMonObj J]
  [integral : IsIntegral J.left]
  [smooth : Smooth J.hom]
  [projective : IsProjective J.hom]
  /-- The action of `G`. -/
  aut : g32p_G → (J ⟶ J)
  aut_hom : ∀ g, IsMonHom (aut g)
  aut_one : aut 1 = 𝟙 J
  aut_mul : ∀ g h, aut (g * h) = aut g ≫ aut h
  /-- Chevalley–Weil: each nontrivial irreducible `τ` occurs with multiplicity `m_τ`. -/
  mult : ∀ τ : FDRep ℂ g32p_G, Simple τ → (∃ g, τ.ρ g ≠ 1) →
    g32p_multiplicity aut τ = g32p_cwMult τ
  /-- An invariant polarization (the theta polarization). -/
  pol : HQ J 2
  pol_nondeg : IsNondegenerate (polarizationVec (torusCohomology_cupProductOf J) pol)
  pol_pos : PolarizationPositive (finiteBetti_abelian J) (spec_bettiDeRhamIso_abelian J)
    (hodgeDecomposition_of_abelian J) (torusCohomology_cupProductOf J) pol_nondeg
  pol_inv : ∀ g, homPullback (aut g) 2 pol = pol
  /-- The factor `A_ρ(C)`. -/
  inclA : A.X ⟶ J
  projA : J ⟶ A.X
  inclA_hom : IsMonHom inclA
  projA_hom : IsMonHom projA
  NA : ℕ
  NA_pos : 0 < NA
  retractA : inclA ≫ projA = 𝟙 A.X ^ NA
  /-- `projA ≫ inclA` is `N₀ e` for an element `e` of `ℚ[G]`. -/
  groupRing : ∃ c : g32p_G → ℤ, projA ≫ inclA = ∏ g, aut g ^ c g
  /-- The image of `H¹(A)` lies in the `ρ`- and `ρ̄`-isotypic parts. -/
  rhoBlock : ∀ x, g32p_rhoProjector aut ((1 : ℂ) ⊗ₜ[ℚ] homPullback projA 1 x) =
    (1 : ℂ) ⊗ₜ[ℚ] homPullback projA 1 x
  dimA : Module.finrank ℚ (HQ A.X 1) = 12
  /-- A central scalar `λI` with `λ` a primitive cube root of unity (`ωI` or `ω²I`). -/
  centre : g32p_G
  centre_eq : ∃ c : ℂ, c ^ 2 + c + 1 = 0 ∧ b4b_toMatrix centre = c • 1
  /-- The Weil action of `√-3` is induced by `1 + 2 λI`. -/
  weil : ∀ x, homPullback projA 1 (A.W.J x) =
    homPullback projA 1 x + (2 : ℚ) • homPullback (aut centre) 1 (homPullback projA 1 x)
  /-- The primitive part of every admissible supplier. -/
  part : ∀ S, g32p_Admissible aut S → g32p_Part J aut S

attribute [instance] g32p_Cover.grp g32p_Cover.comm g32p_Cover.integral g32p_Cover.smooth
  g32p_Cover.projective

/-- **Schoen's supplier conclusion**, for the primitive parts of the admissible suppliers of a
cover: every cyclotomic determinant class is algebraic. The first field is Schoen's theorem where
his Sublemma 2.9 applies; the second is the remaining case (rows 13–15 among the fifty-one),
where that step is replaced by G32 Lemma 4.3.
Source: C. Schoen, *Hodge classes on self-products of a variety with an automorphism*, Compositio
Math. 65 (1988), 3–32, Theorem 2.0 and Corollary 3.1; G32 v0.16, Lemmas 4.2 and 4.3. -/
structure g32p_SchoenSupplier {A : g32t_Sixfold} (X : g32p_Cover A) : Prop where
  schoen : ∀ S (hS : g32p_Admissible X.aut S), g32p_PrimeAvailable S →
    cyc_Algebraic (cupProductOf (X.part S hS).P) (X.part S hS).act.cyc_coordinates
  withoutPrime : ∀ S (hS : g32p_Admissible X.aut S), ¬ g32p_PrimeAvailable S →
    cyc_Algebraic (cupProductOf (X.part S hS).P) (X.part S hS).act.cyc_coordinates

/-- The cup images of `⋀ⁿ S` for a complex subspace `S ⊆ H¹(X; ℂ)`, in `H^n(X; ℂ)`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, Lemma 1.3.1; G32 v0.16, Section 2 (the
Weil lines `det V`). -/
def g32p_wedgeClasses (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (S : Submodule ℂ (ℂ ⊗[ℚ] HQ X 1)) (n : ℕ) :
    Submodule ℂ (ℂ ⊗[ℚ] HQ X n) :=
  letI := (torusCohomology_cupProductOf X).finite
  (LinearMap.range (exteriorPower.map n S.subtype)).map
    (((cupProductOf X).cupWedgeMap n).baseChange ℂ ∘ₗ
      (HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv n).symm.toLinearMap)

end HodgeLean.Foundations.Program
