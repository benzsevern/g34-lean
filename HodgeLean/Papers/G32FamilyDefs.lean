module

public import HodgeLean.Papers.G32ModuliDefs
public import HodgeLean.Papers.PapersG32CertificatesDefs
public import HodgeLean.Foundations.ComplexFractionalAngle
public import HodgeLean.Foundations.Program.G32GroupDefs
public import HodgeLean.Foundations.Program.G32RootOfUnity
public import HodgeLean.Papers.PrymFamilyInterfaces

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

example : g32h_omega ≠ 1 := by
  intro h
  have := g32h_omega_sq_add
  rw [h] at this
  norm_num at this

example {K : Type*} [Field K] (w : K) : g32h_classRep w 12 = g32X w * g32X w := rfl

example {K : Type*} [Field K] (w : K) : g32h_classRep w 7 = g32R2 w := rfl

example : g32X g32h_omega ∈ g32h_G := Submonoid.subset_closure (by simp)

example (c : Matrix (Fin 4) (Fin 4) ℂ) : g32h_ConjIn c c :=
  ⟨1, one_mem _, 1, one_mem _, by simp, by simp⟩

/-- A Nielsen tuple lies in `G`. -/
example (g : Fin 13 → Matrix (Fin 4) (Fin 4) ℂ) (hg : g32h_Nielsen g) (j : Fin 13) :
    g j ∈ g32h_G := by
  rw [← hg.2.2]
  exact Submonoid.subset_closure ⟨j, rfl⟩

example {K : Type*} [Field K] : g32h_multCW (fun _ : Fin 0 => (1 : Matrix (Fin 4) (Fin 4) K)) =
    -8 := by
  simp [g32h_multCW]

example : g32h_angle 1 = 0 := by
  simp [g32h_angle]

example (M : Matrix (Fin 4) (Fin 4) ℂ) :
    g32h_age M = (M.charpoly.roots.map g32h_angle).sum :=
  rfl

example : g32h_holoCW (fun _ : Fin 0 => (1 : Matrix (Fin 4) (Fin 4) ℂ)) = -4 := by
  simp [g32h_holoCW]

/-- **The centralizer dimension** of a `4 × 4` matrix `M`: the dimension of
`{A | A M = M A}`. The conjugacy class of `M` in `GL₄` has dimension `16` minus this.
Source: Katz, *Rigid Local Systems*, Ann. of Math. Stud. 139 (1996), §1.1; G32 v0.16,
Subsection 5.2 (the class dimensions `6 + 6 + 10 + 8`). -/
def g32h_centralizerDim {K : Type*} [Field K] (M : Matrix (Fin 4) (Fin 4) K) : ℕ :=
  Module.finrank K (LinearMap.ker (LinearMap.mulRight K M - LinearMap.mulLeft K M))

example {K : Type*} [Field K] (M A : Matrix (Fin 4) (Fin 4) K) (h : A * M = M * A) :
    A ∈ LinearMap.ker (LinearMap.mulRight K M - LinearMap.mulLeft K M) := by
  simp [h]

/-! ## Hodge numbers of the `i√3`-eigenspace -/

/-- Equal Hodge numbers of `V_s` are Weil type. -/
example (P : g32t_Sixfold) (h : g32h_h10 P = g32h_h01 P) :
    letI := (torusCohomology_cupProductOf P.X).finite; P.W.IsWeilType :=
  (isWeilType_iff_finrank_eq _ _ _ _ P.W).2 h

/-! ## The premise -/

/-- A Prym family indexes its fibres by Nielsen tuples. -/
example (P : g32h_PrymFamily) (s : P.S) : g32h_Nielsen (P.tuple s) := P.tuple_nielsen s

/-- **The fields of `g32m_StageFields` that stages 3–6 supply** over a Prym family `P`: the
discriminant (stage 5), algebraicity of the Weil classes (stage 3), dominance (stage 4), Hilbert
spreading and isogeny transport (stage 6). Each has the type of the field of `g32m_StageFields`
with the same name, with `S := P.S` and `fiber := P.fiber`; `fiber_disc` is stated for every
proof of `g32t_PolarizedWeil`, which by proof irrelevance is the same condition.
Source: G32 v0.16, Proposition 4.6, Corollary 5.11, Proposition 6.3, Lemma 7.1, Lemma 2.2; the
fields of `g32m_StageFields`. -/
structure g32h_RemainingFields (F : g32m_UniversalFamily) (P : g32h_PrymFamily) where
  /-- Stage 5: each fibre has Hermitian discriminant `[-2]`. -/
  fiber_disc : ∀ s (h : g32t_PolarizedWeil (P.fiber s)), g32t_disc h = classNegTwo
  /-- Stage 3: the Weil classes of each fibre are algebraic. -/
  fiber_alg : ∀ s, g32t_WeilAlg (P.fiber s)
  /-- Stage 4: dominance. -/
  dominant : ∃ U : Set g32m_Domain, IsOpen U ∧ U.Nonempty ∧
    ∀ m ∈ U, ∃ s, g32t_KIsog (P.fiber s) (F.univ m)
  /-- Hilbert spreading. -/
  spread : ∃ C : Set (Set g32m_Domain), C.Countable ∧
    (∀ Z ∈ C, IsClosedAnalytic (Fin 9 → ℂ) Z) ∧ {m | g32t_WeilAlg (F.univ m)} = ⋃₀ C
  /-- Isogeny transport. -/
  transport : ∀ P Q, g32t_KIsog P Q → (g32t_WeilAlg P ↔ g32t_WeilAlg Q)

/-- The remaining fields give a fibre. -/
example (F : g32m_UniversalFamily) (P : g32h_PrymFamily) (R : g32h_RemainingFields F P) :
    Nonempty P.S :=
  let ⟨_, _, ⟨m, hm⟩, h⟩ := R.dominant
  let ⟨s, _⟩ := h m hm
  ⟨s⟩

end HodgeLean.Papers
