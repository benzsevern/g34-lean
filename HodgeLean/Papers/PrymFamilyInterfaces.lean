module

public import HodgeLean.Adapters.AbelianHodgeDischarge
public import HodgeLean.Adapters.TorusCohomology
public import HodgeLean.Foundations.ComplexFractionalAngle
public import HodgeLean.Foundations.ComplexSheafSingular
public import HodgeLean.Foundations.DualForm
public import HodgeLean.Foundations.Program.G32GroupDefs
public import HodgeLean.Foundations.Symplectic
public import HodgeLean.Papers.G32CocycleDefs
public import HodgeLean.Papers.WeilIsogenyInterfaces
public import HodgeLean.Papers.WeilModuliInterfaces
public import HodgeLean.RealDefs.AbelianVariety
public import HodgeLean.RealDefs.F1569

@[expose] public section




/-! # G32 Theorem A, stage 2: the Hurwitz family and its Prym factor (definitions)

Stage 2 of the premise-first route to G32 v0.16 Theorem A supplies the fields `S`, `fiber` and
`fiber_polarized` of `g32m_StageFields`: the paper's family of `G₃₂`-covers of `ℙ¹` and the
`ρ`-isotypic factor `A_ρ(C)` of each Jacobian. This file records:

* the finite data the repository can carry: the class datum `g32h_classRep` (six reflections of
  class `𝓡₁`, six of class `𝓡₂`, one element of class `𝓘`), the matrix group `g32h_G` generated
  by the printed `r₁, r₂, x, y`, conjugacy in it, and the Nielsen class `g32h_Nielsen`;
* the two Chevalley–Weil counts of G32 Proposition 3.1 for the natural representation `ρ`
  (`g32h_multCW`, through ranks of `ρ(g) - 1`, and `g32h_holoCW`, through ages), and the
  centralizer dimension `g32h_centralizerDim` that enters Katz's rigidity count;
* the dimensions `g32h_h10`, `g32h_h01` of the two Hodge pieces of the `i√3`-eigenspace on `H¹`
  of a bundled sixfold;
* `g32h_PrymFamily`: the named premise holding the index set, the monodromy tuple and the fibre
  `A_ρ(C)` of each cover, with Chevalley–Weil and G32 Lemma 3.3 recorded as link fields;
* `g32h_RemainingFields`: the five fields of `g32m_StageFields` that stages 3–6 supply.

Nothing here asserts Theorem A, a discriminant, algebraicity or dominance.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open scoped CategoryTheory.MonObj Manifold ContDiff
open HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.WeilPower
open HodgeLean.Foundations.Symplectic HodgeLean.Foundations.HermitianForm HodgeLean.Adapters

namespace HodgeLean.Papers

/-! ## The finite data -/

/-- **The class datum**: representatives of the thirteen local monodromy classes, the printed
reflection `r₁` (class `𝓡₁`, nontrivial eigenvalue `ω`) at positions `0, …, 5`, the printed
reflection `r₂` (class `𝓡₂`, nontrivial eigenvalue `ω²`) at positions `6, …, 11`, and `x²`
(class `𝓘`, eigenvalues `(1, 1, -1, -1)`) at position `12`.
Source: G32 v0.16, Definition 3.5 (the class datum) and Subsection 3.3 (`𝓡₁`, `𝓡₂` are the
classes of `r₁`, `r₂`; `𝓘` is the class of `x²`); Appendix A (the matrices). -/
def g32h_classRep {K : Type*} [Field K] (w : K) (j : Fin 13) : Matrix (Fin 4) (Fin 4) K :=
  if (j : ℕ) < 6 then g32R1 w else if (j : ℕ) < 12 then g32R2 w else g32X w * g32X w

/-- **Conjugacy in `G`**: `g = h c h⁻¹` for some `h ∈ G`, with the inverse `h'` also in `G`.
Source: G32 v0.16, Subsection 3.1 (conjugacy classes `𝓒_j` of `G`). -/
def g32h_ConjIn (c g : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  ∃ h ∈ g32h_G, ∃ h' ∈ g32h_G, h * h' = 1 ∧ g = h * c * h'

/-- **The Nielsen class of the class datum**: thirteen elements of `G`, each conjugate in `G` to
the representative of its class, the classes forming the class datum in some order (six in `𝓡₁`,
six in `𝓡₂`, one in `𝓘`), with product `g₁ ⋯ g₁₃ = 1`, and generating `G`. By the Riemann
existence theorem a connected Galois `G`-cover of `ℙ¹` branched over thirteen ordered points with
these local classes is such a tuple up to simultaneous conjugation (G32 Subsection 3.1).
Source: G32 v0.16, Subsection 3.1 (the Nielsen class) and Definition 3.5 (the class datum);
Fried–Völklein, *The inverse Galois problem and rational points on moduli spaces*, Math. Ann. 290
(1991), §1. -/
def g32h_Nielsen (g : Fin 13 → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  (∃ σ : Equiv.Perm (Fin 13), ∀ j, g32h_ConjIn (g32h_classRep g32h_omega (σ j)) (g j)) ∧
    (List.ofFn g).prod = 1 ∧ Submonoid.closure (Set.range g) = g32h_G

/-- **The Chevalley–Weil multiplicity for `ρ`**: `m_ρ = -2 d + Σ_j c_ρ(g_j)` with `d = 4` and
`c_ρ(g) = rk(ρ(g) - 1)`, for the natural representation `ρ` (the matrices themselves). For a
`G`-cover with monodromy tuple `g` and `ρ` nontrivial irreducible, this is the multiplicity of
`ρ` in `H¹(C, ℂ)`.
Source: G32 v0.16, Proposition 3.1 (first formula). -/
def g32h_multCW {K : Type*} [Field K] {n : ℕ} (g : Fin n → Matrix (Fin 4) (Fin 4) K) : ℤ :=
  -2 * 4 + ∑ j, ((g j - 1).rank : ℤ)

/-- **The age** `age(M) = Σ_k α_k` of a `4 × 4` complex matrix, over its eigenvalues
`e^{2πiα_k}` counted with multiplicity (the roots of its characteristic polynomial).
Source: G32 v0.16, Subsection 3.1 (`age τ(g)`). -/
def g32h_age (M : Matrix (Fin 4) (Fin 4) ℂ) : ℝ :=
  (M.charpoly.roots.map g32h_angle).sum

/-- **The Chevalley–Weil holomorphic count for `ρ`**:
`dim Hom_G(ρ, H⁰(C, K_C)) = Σ_j age ρ(g_j⁻¹) - d`, `d = 4`.
Source: G32 v0.16, Proposition 3.1 (second formula); Frediani–Ghigi–Penegini, *Shimura
varieties in the Torelli locus via Galois coverings*, IMRN 2015, Theorem 2.10. -/
def g32h_holoCW {n : ℕ} (g : Fin n → Matrix (Fin 4) (Fin 4) ℂ) : ℝ :=
  ∑ j, g32h_age (g j)⁻¹ - 4

/-- **`dim (V_s ∩ H^{1,0})`** for a bundled sixfold: the `(1,0)`-part of the `i√3`-eigenspace
of its Weil action on `H¹(X(ℂ); ℂ)`.
Source: G32 v0.16, Definition 2.1 (multiplicities of the embeddings of `K`); the vocabulary of
`IsWeilType` and `isWeilType_iff_finrank_eq`. -/
def g32h_h10 (P : g32t_Sixfold) : ℕ :=
  letI := (torusCohomology_cupProductOf P.X).finite
  Module.finrank ℂ ↥(P.W.Vs ⊓ (abelianVarietyCohomologyOf (finiteBetti_abelian P.X)
    (spec_bettiDeRhamIso_abelian P.X) (hodgeDecomposition_of_abelian P.X)
    (torusCohomology_cupProductOf P.X)).weight1.H (1, 0))

/-- **`dim (V_s ∩ H^{0,1})`** for a bundled sixfold.
Source: as for `g32h_h10`. -/
def g32h_h01 (P : g32t_Sixfold) : ℕ :=
  letI := (torusCohomology_cupProductOf P.X).finite
  Module.finrank ℂ ↥(P.W.Vs ⊓ (abelianVarietyCohomologyOf (finiteBetti_abelian P.X)
    (spec_bettiDeRhamIso_abelian P.X) (hodgeDecomposition_of_abelian P.X)
    (torusCohomology_cupProductOf P.X)).weight1.H (0, 1))

/-- **The `G₃₂` Hurwitz family and its Prym factor (premise).** An index set `S` (in the paper,
the component `Hur°` of the Hurwitz space of the class datum), and for each `s : S`

* `tuple s`: the monodromy tuple of the cover `C_s → ℙ¹`, in the Nielsen class
  (`tuple_nielsen`);
* `fiber s`: the bundled sixfold `A_ρ(C_s) = im(N₀ e : J(C_s) → J(C_s))`, with the action `ι` of
  the centre `K` of `ℚ[G] ε_ρ` as its Weil action and the restricted polarization `E` as `pol`.

With the following facts, each the conclusion of a cited theorem applied to `tuple s`:

* `dim_eq`: `dim A_ρ(C_s) = m_ρ`, the Chevalley–Weil multiplicity of `tuple s` (G32
  Proposition 3.1 and Lemma 3.3);
* `hodge`: the two Hodge pieces of the `i√3`-eigenspace of `H¹(A_ρ(C_s))` have dimensions
  `p_ρ = dim Hom_G(ρ, H⁰(K_C))` and `m_ρ - p_ρ`, in one of the two orders (which order depends on
  the choice of the embedding `K → ℂ` and on `H¹` against `H₁`), with `p_ρ` the Chevalley–Weil
  holomorphic count of `tuple s` (G32 Proposition 3.1 and Lemma 3.3; FGP, Theorem 2.10);
* `nondegenerate`, `rosati`, `positive`: the restricted polarization `E` is nondegenerate, `ι(K)`
  is Rosati-stable acting by complex conjugation, and `E` is positive (G32 Lemma 3.3 and
  Definition 3.2).

Weil type and `dim = 6` are not fields: they follow from `dim_eq`, `hodge` and the finite counts
`m_ρ = 6`, `p_ρ = 3` on the Nielsen class. No field states a discriminant, algebraicity
or dominance. The construction of `A_ρ(C)` from a Jacobian, and the relation between `tuple s`
and `fiber s` beyond the counts, are not recorded: the repository has no Hurwitz spaces,
Jacobians or Prym–Tyurin factors. This structure is a premise; nothing derives it.
Source: G32 v0.16, Subsections 3.1–3.3, Proposition 3.1, Definition 3.2, Lemma 3.3,
Definition 3.5 and Lemma 3.6 (`Hur°`, `A_ρ(C)` is a polarized sixfold of Weil type); Chevalley–Weil
in the form of Frediani–Ghigi–Penegini, *Shimura varieties in the Torelli locus via Galois
coverings*, IMRN 2015, Theorem 2.10; Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed.,
Ch. 12 (Prym–Tyurin factors). -/
structure g32h_PrymFamily where
  /-- The index set (the Hurwitz component `Hur°`). -/
  S : Type
  /-- The monodromy tuple of each cover. -/
  tuple : S → Fin 13 → Matrix (Fin 4) (Fin 4) ℂ
  /-- Each monodromy tuple lies in the Nielsen class of the class datum. -/
  tuple_nielsen : ∀ s, g32h_Nielsen (tuple s)
  /-- The `ρ`-isotypic factor `A_ρ(C_s)`. -/
  fiber : S → g32t_Sixfold
  /-- Chevalley–Weil: `dim A_ρ(C_s) = m_ρ`. -/
  dim_eq : ∀ s, (dim (fiber s).X.left : ℤ) = g32h_multCW (tuple s)
  /-- Chevalley–Weil: the Hodge numbers of the `i√3`-eigenspace are `(p_ρ, m_ρ - p_ρ)` up to
  order. -/
  hodge : ∀ s,
    ((g32h_h10 (fiber s) : ℝ) = g32h_holoCW (tuple s) ∧
        (g32h_h01 (fiber s) : ℝ) = g32h_multCW (tuple s) - g32h_holoCW (tuple s)) ∨
      ((g32h_h01 (fiber s) : ℝ) = g32h_holoCW (tuple s) ∧
        (g32h_h10 (fiber s) : ℝ) = g32h_multCW (tuple s) - g32h_holoCW (tuple s))
  /-- The restricted polarization is nondegenerate. -/
  nondegenerate : ∀ s,
    IsNondegenerate (polarizationVec (torusCohomology_cupProductOf (fiber s).X) (fiber s).pol)
  /-- `ι(K)` is Rosati-stable. -/
  rosati : ∀ s, letI := (torusCohomology_cupProductOf (fiber s).X).finite
    IsRosatiSkew (polarizationVec (torusCohomology_cupProductOf (fiber s).X) (fiber s).pol)
      (fiber s).W.J
  /-- The restricted polarization is positive. -/
  positive : ∀ s, PolarizationPositive (finiteBetti_abelian (fiber s).X)
    (spec_bettiDeRhamIso_abelian (fiber s).X) (hodgeDecomposition_of_abelian (fiber s).X)
    (torusCohomology_cupProductOf (fiber s).X) (nondegenerate s)

end HodgeLean.Papers
