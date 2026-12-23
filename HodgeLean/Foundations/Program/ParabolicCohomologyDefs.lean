module

public import HodgeLean.Foundations.Library.ParabolicCohomology.Defs
public import HodgeLean.Foundations.Program.PrymFamilyB4Defs
public import HodgeLean.Papers.G32CocycleDefs

@[expose] public section


/-! # Definitions for PC stages H2 and H6: parabolic cocycles of a monodromy tuple

The generic parameter model of the parabolic cohomology of a tuple `T₁, …, T_r` of matrices with
product one, and the cup-product formula of G32 Lemma 6.2 with its descended pairing, now live in
`HodgeLean.Foundations.Library.ParabolicCohomology`. The old `pc_*` names remain here as deprecated
reducible aliases of the new names, so existing users keep compiling. Each aliased definition `pc_X`
also has `pc_X_unfold`, its old defining equation in the old names: `rw [pc_X]` uses it (through the
`eqns` attribute), and `simp only [pc_X_unfold]` gives what `simp only [pc_X]` gave before the move
(`simp only [pc_X]` now unfolds to the new name).

This file keeps the G32-specific part: the G32 root tuple, six explicit parameter tuples for it,
and the same root and tuples over `K = ℚ(√−3)` with a complex embedding of `K`.

Nothing here identifies the quotient with the cohomology of a punctured sphere or of a cover
(stages H3–H5).
-/

noncomputable section

open Matrix

namespace HodgeLean.Foundations.Program

/-! ## Deprecated aliases of the generic definitions -/

section Deprecated

set_option linter.deprecated false

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.prefixProduct`. -/
@[deprecated (since := "2026-12-08"), reducible]
alias pc_Q :=
    HodgeLean.Foundations.Library.ParabolicCohomology.prefixProduct

/-- The defining equation of `pc_Q` in the old names (used by `rw [pc_Q]`). -/
theorem pc_Q_unfold {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) (i : Fin r) :
    pc_Q T i =
      (((List.finRange r).filter fun j => j < i).map T).prod := rfl

attribute [eqns pc_Q_unfold] pc_Q

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.loopValue`. -/
@[deprecated (since := "2026-12-08"), reducible]
alias pc_c :=
    HodgeLean.Foundations.Library.ParabolicCohomology.loopValue

/-- The defining equation of `pc_c` in the old names (used by `rw [pc_c]`). -/
theorem pc_c_unfold {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) (a : Fin r → ι → K) (i : Fin r) :
    pc_c T a i =
      (1 - T i) *ᵥ a i := rfl

attribute [eqns pc_c_unfold] pc_c

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.partialSum`. -/
@[deprecated (since := "2026-12-08"), reducible]
alias pc_F :=
    HodgeLean.Foundations.Library.ParabolicCohomology.partialSum

/-- The defining equation of `pc_F` in the old names (used by `rw [pc_F]`). -/
theorem pc_F_unfold {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) (a : Fin r → ι → K) (i : Fin r) :
    pc_F T a i =
      ∑ j ∈ Finset.univ.filter (· < i), pc_Q T j *ᵥ pc_c T a j := rfl

attribute [eqns pc_F_unfold] pc_F

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.productRelation`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.productRelation
    (since := "2026-12-08")]
abbrev pc_relation {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) : (Fin r → ι → K) →ₗ[K] (ι → K) :=
  HodgeLean.Foundations.Library.ParabolicCohomology.productRelation T

/-- The defining equation of `pc_relation` in the old names (used by `rw [pc_relation]`). -/
theorem pc_relation_unfold {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) :
    pc_relation T =
      { toFun := fun a => ∑ i, pc_Q T i *ᵥ pc_c T a i
        map_add' := (HodgeLean.Foundations.Library.ParabolicCohomology.productRelation T).map_add
        map_smul' :=
          (HodgeLean.Foundations.Library.ParabolicCohomology.productRelation T).map_smul } := rfl

attribute [eqns pc_relation_unfold] pc_relation

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.cocycleParameters`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.cocycleParameters
    (since := "2026-12-08")]
abbrev pc_Z {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) : Submodule K (Fin r → ι → K) :=
  HodgeLean.Foundations.Library.ParabolicCohomology.cocycleParameters T

/-- The defining equation of `pc_Z` in the old names (used by `rw [pc_Z]`). -/
theorem pc_Z_unfold {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) :
    pc_Z T =
      LinearMap.ker (pc_relation T) := rfl

attribute [eqns pc_Z_unfold] pc_Z

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.coboundaryParameters`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.coboundaryParameters
    (since := "2026-12-08")]
abbrev pc_coboundaries {K : Type*} [Field K] (ι : Type*) [Fintype ι] (r : ℕ) :
    Submodule K (Fin r → ι → K) :=
  HodgeLean.Foundations.Library.ParabolicCohomology.coboundaryParameters (K := K) ι r

/-- The defining equation of `pc_coboundaries` in the old names (used by `rw [pc_coboundaries]`). -/
theorem pc_coboundaries_unfold {K : Type*} [Field K] (ι : Type*) [Fintype ι] (r : ℕ) :
    pc_coboundaries (K := K) ι r =
      LinearMap.range
        (LinearMap.pi fun _ : Fin r => (LinearMap.id : (ι → K) →ₗ[K] (ι → K))) := rfl

attribute [eqns pc_coboundaries_unfold] pc_coboundaries

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.localFixedSpace`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.localFixedSpace
    (since := "2026-12-08")]
abbrev pc_localFixed {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) (i : Fin r) : Submodule K (ι → K) :=
  HodgeLean.Foundations.Library.ParabolicCohomology.localFixedSpace T i

/-- The defining equation of `pc_localFixed` in the old names (used by `rw [pc_localFixed]`). -/
theorem pc_localFixed_unfold {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) (i : Fin r) :
    pc_localFixed T i =
      LinearMap.ker (Matrix.toLin' (T i - 1)) := rfl

attribute [eqns pc_localFixed_unfold] pc_localFixed

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.localParameters`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.localParameters
    (since := "2026-12-08")]
abbrev pc_localPart {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) : Submodule K (Fin r → ι → K) :=
  HodgeLean.Foundations.Library.ParabolicCohomology.localParameters T

/-- The defining equation of `pc_localPart` in the old names (used by `rw [pc_localPart]`). -/
theorem pc_localPart_unfold {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) :
    pc_localPart T =
      Submodule.pi Set.univ fun i => pc_localFixed T i := rfl

attribute [eqns pc_localPart_unfold] pc_localPart

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.trivialParameters`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.trivialParameters
    (since := "2026-12-08")]
abbrev pc_trivialPart {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) : Submodule K (Fin r → ι → K) :=
  HodgeLean.Foundations.Library.ParabolicCohomology.trivialParameters T

/-- The defining equation of `pc_trivialPart` in the old names (used by `rw [pc_trivialPart]`). -/
theorem pc_trivialPart_unfold {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) :
    pc_trivialPart T =
      pc_coboundaries ι r ⊔ pc_localPart T := rfl

attribute [eqns pc_trivialPart_unfold] pc_trivialPart

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.parabolicCocycleSpace`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.parabolicCocycleSpace
    (since := "2026-12-08")]
abbrev pc_Vpar {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) : Type _ :=
  HodgeLean.Foundations.Library.ParabolicCohomology.parabolicCocycleSpace T

/-- The defining equation of `pc_Vpar` in the old names (used by `rw [pc_Vpar]`). -/
theorem pc_Vpar_unfold {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) :
    pc_Vpar T =
      (pc_Z T ⧸ (pc_trivialPart T).comap (pc_Z T).subtype) := rfl

attribute [eqns pc_Vpar_unfold] pc_Vpar

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.commonFixedSpace`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.commonFixedSpace
    (since := "2026-12-08")]
abbrev pc_fixed {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) : Submodule K (ι → K) :=
  HodgeLean.Foundations.Library.ParabolicCohomology.commonFixedSpace T

/-- The defining equation of `pc_fixed` in the old names (used by `rw [pc_fixed]`). -/
theorem pc_fixed_unfold {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) :
    pc_fixed T =
      ⨅ i, pc_localFixed T i := rfl

attribute [eqns pc_fixed_unfold] pc_fixed

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.commonFixedSpaceTranspose`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.commonFixedSpaceTranspose
    (since := "2026-12-08")]
abbrev pc_fixedTranspose {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) : Submodule K (ι → K) :=
  HodgeLean.Foundations.Library.ParabolicCohomology.commonFixedSpaceTranspose T

/-- The defining equation of `pc_fixedTranspose` in the old names
(used by `rw [pc_fixedTranspose]`). -/
theorem pc_fixedTranspose_unfold {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) :
    pc_fixedTranspose T =
      ⨅ i, LinearMap.ker (Matrix.toLin' ((T i)ᵀ - 1)) := rfl

attribute [eqns pc_fixedTranspose_unfold] pc_fixedTranspose

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.cupPairing`. -/
@[deprecated (since := "2026-12-08"), reducible]
alias pc_S :=
    HodgeLean.Foundations.Library.ParabolicCohomology.cupPairing

/-- The defining equation of `pc_S` in the old names (used by `rw [pc_S]`). -/
theorem pc_S_unfold {K : Type*} [Field K] [StarRing K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) (H : Matrix ι ι K) (a b : Fin r → ι → K) :
    pc_S T H a b =
      ∑ i, star ((pc_Q T i)⁻¹ *ᵥ pc_F T a i + a i) ⬝ᵥ (H *ᵥ pc_c T b i) := rfl

attribute [eqns pc_S_unfold] pc_S

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.cupPairingInvFree`. -/
@[deprecated (since := "2026-12-08"), reducible]
alias pc_SInvFree :=
    HodgeLean.Foundations.Library.ParabolicCohomology.cupPairingInvFree

/-- The defining equation of `pc_SInvFree` in the old names (used by `rw [pc_SInvFree]`). -/
theorem pc_SInvFree_unfold {K : Type*} [Field K] [StarRing K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) (H : Matrix ι ι K) (a b : Fin r → ι → K) :
    pc_SInvFree T H a b =
      ∑ i, star (pc_F T a i + pc_Q T i *ᵥ a i) ⬝ᵥ
        (H *ᵥ (pc_Q T i *ᵥ pc_c T b i)) := rfl

attribute [eqns pc_SInvFree_unfold] pc_SInvFree

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.cupPairingForm`. -/
@[deprecated (since := "2026-12-08"), reducible]
alias pc_SForm :=
    HodgeLean.Foundations.Library.ParabolicCohomology.cupPairingForm

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.parabolicLift`. -/
@[deprecated (since := "2026-12-08"), reducible]
alias pc_lift :=
    HodgeLean.Foundations.Library.ParabolicCohomology.parabolicLift

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.parabolicPairing`. -/
@[deprecated (since := "2026-12-08"), reducible]
alias pc_SPar :=
    HodgeLean.Foundations.Library.ParabolicCohomology.parabolicPairing

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.monodromyTuple`. -/
@[deprecated (since := "2026-12-08"), reducible]
alias pc_tuple :=
    HodgeLean.Foundations.Library.ParabolicCohomology.monodromyTuple

/-- The defining equation of `pc_tuple` in the old names (used by `rw [pc_tuple]`). -/
theorem pc_tuple_unfold {G : Type*} [Monoid G] {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ℕ}
    (σ : G →* Matrix ι ι K) (g : Fin r → G) :
    pc_tuple σ g =
      fun i => σ (g i) := rfl

attribute [eqns pc_tuple_unfold] pc_tuple

/-- Deprecated name of
`HodgeLean.Foundations.Library.ParabolicCohomology.representationInvariants`. -/
@[deprecated HodgeLean.Foundations.Library.ParabolicCohomology.representationInvariants
    (since := "2026-12-08")]
abbrev pc_invariants {G : Type*} [Monoid G] {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (σ : G →* Matrix ι ι K) : Submodule K (ι → K) :=
  HodgeLean.Foundations.Library.ParabolicCohomology.representationInvariants σ

/-- The defining equation of `pc_invariants` in the old names (used by `rw [pc_invariants]`). -/
theorem pc_invariants_unfold {G : Type*} [Monoid G] {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι]
    (σ : G →* Matrix ι ι K) :
    pc_invariants σ =
      ⨅ x : G, LinearMap.ker (Matrix.toLin' (σ x - 1)) := rfl

attribute [eqns pc_invariants_unfold] pc_invariants

/-- The rank-24 instance: with the standard form, `pc_S` is the `g32CocycleS`. -/
example (ω : ℂ) (k : Fin 4) (a b : HodgeLean.Papers.G32CocycleParam) :
    pc_S (HodgeLean.Papers.g32CocycleTuple ω k) 1 a b = HodgeLean.Papers.g32CocycleS ω k a b := by
  simp only [pc_S_unfold, Matrix.one_mulVec]
  rfl

/-- The rank-24 instance: `pc_Z` is the `G32InCocycleSpace`. -/
example (ω : ℂ) (k : Fin 4) (a : HodgeLean.Papers.G32CocycleParam) :
    a ∈ pc_Z (HodgeLean.Papers.g32CocycleTuple ω k) ↔ HodgeLean.Papers.G32InCocycleSpace ω k a :=
  Iff.rfl

end Deprecated

/-- The G32 root tuple: the thirteen matrices `b4b_toMatrix (b4b_root j)` on `ℂ⁴`, that is, the
defining reflection representation of `b4b_Group` along the root (B4b's matrix tuple at the
root).
Source: `b4b_root`, `b4b_tuple`; G32 v0.16, Definition 3.5 and Appendix A. -/
def hp_rootTuple : Fin 13 → Matrix (Fin 4) (Fin 4) ℂ :=
  b4b_tuple b4b_root ⟨b4b_root, Relation.EqvGen.refl _⟩

example : hp_rootTuple 0 = HodgeLean.Papers.g32R1 HodgeLean.Papers.g32h_omega := rfl

/-- The six parameter tuples of the H6 certificate, over any field, in terms of an element `ω` (a
primitive cube root of unity in the intended use). The entries were computed by exact arithmetic
over `ℚ(ω)`: a basis of `Z` modulo the trivial part, followed by a change of basis matching the
printed Gram matrix, followed by reduction modulo `Π_i ker(1 − T_i)` to one or two nonzero
coordinates per slot. Source: G32 v0.16, Lemma 6.2 and Proposition 6.3. -/
def hp_certOver {K : Type*} [Field K] (ω : K) : Fin 6 → Fin 13 → Fin 4 → K :=
  ![![![(2/3 - 2/3 * ω), 0, 0, 0],
      0,
      0,
      0,
      ![(-2/3 + 2/3 * ω), 0, 0, 0],
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      ![0, 0, 0, (-2/3 - 1/3 * ω)]],
    ![![(-1/6 + 2/3 * ω), 0, 0, 0],
      ![(1/6 + 1/3 * ω), 0, 0, 0],
      ![(1/3 + 2/3 * ω), 0, 0, 0],
      0,
      ![(2/3 - 2/3 * ω), 0, 0, 0],
      0,
      ![(-2/3 - 1/3 * ω), 0, 0, 0],
      0,
      0,
      0,
      0,
      0,
      ![0, 0, 0, (1/2 + 1/2 * ω)]],
    ![0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      ![0, (-1/3 + 1/3 * ω), 0, 0],
      0,
      ![0, (-2/3 - 1/3 * ω), 0, 0],
      0,
      0],
    ![![(-1/3 - 2/3 * ω), 0, 0, 0],
      0,
      ![(1/2 + 1/2 * ω), 0, 0, 0],
      ![(1/2 - 1/2 * ω), 0, 0, 0],
      ![(4/3 + 2/3 * ω), 0, 0, 0],
      0,
      ![(-1 - ω), 0, 0, 0],
      0,
      0,
      0,
      0,
      0,
      ![0, 0, 0, (-1/6 + 2/3 * ω)]],
    ![![(-5/6 - 1/2 * ω), 0, 0, 0],
      ![(1/6 + 1/2 * ω), 0, 0, 0],
      ![(7/6 + 7/6 * ω), 0, 0, 0],
      ![(3/2 + 1/2 * ω), 0, 0, 0],
      ![(2 + 4/3 * ω), 0, 0, 0],
      0,
      ![(-2/3 - ω), 0, 0, 0],
      0,
      0,
      0,
      0,
      0,
      ![0, 0, 0, (-1/6 + 5/6 * ω)]],
    ![![1, 0, 0, 0],
      ![1, 0, 0, 0],
      ![(-1 - ω), 0, 0, 0],
      ![(-1 - ω), 0, 0, 0],
      0,
      0,
      0,
      0,
      ![0, (-1/3 - 2/3 * ω), 0, 0],
      ![0, 0, 0, (-2/3 - 2/3 * ω)],
      ![0, (-1/3 + 1/3 * ω), 0, 0],
      0,
      ![0, 0, 0, (-1/3 - 2/3 * ω)]]]

example {K : Type*} [Field K] (ω : K) : hp_certOver ω 5 0 0 = 1 := rfl

/-- The six certificate tuples at `ω = g32h_omega`, as parameters for `hp_rootTuple`.
Source: `hp_certOver`; G32 v0.16, Lemma 6.2. -/
def hp_cert : Fin 6 → Fin 13 → Fin 4 → ℂ := hp_certOver HodgeLean.Papers.g32h_omega

example : hp_cert 2 8 1 = -1/3 + 1/3 * HodgeLean.Papers.g32h_omega := rfl

/-! ## The root and the certificate over `K = ℚ(√−3)` -/

/-- The field `K = ℚ(√−3)` of `g32d_ParabolicPolarization`, with `omega² = −3`.
Source: `g32d_ParabolicPolarization` (`G32DiscDefs.lean`); G32 v0.16, §1 (`K = ℚ(√−3)`). -/
abbrev hp_K : Type := QuadraticAlgebra ℚ (-3) 0

example : (QuadraticAlgebra.omega : hp_K) * QuadraticAlgebra.omega = -3 := by
  ext <;> simp <;> rfl

/-- The primitive cube root of unity `ζ = (−1 + √−3)/2` of `K`, as in
`g32d_ParabolicPolarization`.
Source: `g32d_ParabolicPolarization` (`ζ := (-1 + QuadraticAlgebra.omega) / 2`). -/
def pc_zeta : hp_K := (-1 + QuadraticAlgebra.omega) / 2

example : pc_zeta = (-1 + QuadraticAlgebra.omega) / 2 := rfl

/-- The complex embedding of `K` sending `√−3` to `i·√3` (so `ζ` goes to `e^{2πi/3}`).
Source: `QuadraticAlgebra.lift`; `g32h_omega = exp(2πi/3)`. -/
def hp_embed : hp_K →+* ℂ :=
  (QuadraticAlgebra.lift ⟨Complex.I * (Real.sqrt 3 : ℂ), by
    rw [mul_mul_mul_comm, Complex.I_mul_I, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num)]
    simp⟩ : hp_K →ₐ[ℚ] ℂ).toRingHom

example : hp_embed QuadraticAlgebra.omega = Complex.I * (Real.sqrt 3 : ℂ) := by
  simp [hp_embed]

/-- The four printed generators `r₁, r₂, x, y` over any field, in terms of `ω`.
Source: G32 v0.16, Appendix A; `b4b_generators`. -/
def hp_genOver {K : Type*} [Field K] (ω : K) : Fin 4 → Matrix (Fin 4) (Fin 4) K :=
  ![HodgeLean.Papers.g32R1 ω, HodgeLean.Papers.g32R2 ω, HodgeLean.Papers.g32X ω,
    HodgeLean.Papers.g32Y ω]

example {K : Type*} [Field K] (ω : K) : hp_genOver ω 2 = HodgeLean.Papers.g32X ω := rfl

/-- The conjugate `h r₁ h⁻¹` of the first reflection by the product `h` of a word in the printed
generators, over any field (matrix inverse).
Source: G32 v0.16, Appendix A and Definition 3.5; `b4b_reflection`. -/
def hp_reflOver {K : Type*} [Field K] (ω : K) (w : List (Fin 4)) : Matrix (Fin 4) (Fin 4) K :=
  let h := (w.map (hp_genOver ω)).prod
  h * HodgeLean.Papers.g32R1 ω * h⁻¹

example {K : Type*} [Field K] (ω : K) : hp_reflOver ω [] = HodgeLean.Papers.g32R1 ω := by
  simp [hp_reflOver]

/-- The thirteen entries of `b4b_root` written over any field, with group inverses replaced by
matrix inverses: the same words in the printed generators, in the same order.
Source: `b4b_root`; G32 v0.16, Definition 3.5 and Appendix A. -/
def hp_rootTupleOver {K : Type*} [Field K] (ω : K) : Fin 13 → Matrix (Fin 4) (Fin 4) K :=
  ![HodgeLean.Papers.g32R1 ω, (HodgeLean.Papers.g32R1 ω)⁻¹,
    (HodgeLean.Papers.g32R2 ω)⁻¹, HodgeLean.Papers.g32R2 ω,
    hp_reflOver ω [2], (hp_reflOver ω [2])⁻¹,
    hp_reflOver ω [3], (hp_reflOver ω [3])⁻¹,
    hp_reflOver ω [1, 3, 1], (hp_reflOver ω [0, 0, 2])⁻¹,
    hp_reflOver ω [3, 2], (hp_reflOver ω [3, 2, 1])⁻¹,
    HodgeLean.Papers.g32X ω ^ 2]

example {K : Type*} [Field K] (ω : K) : hp_rootTupleOver ω 12 = HodgeLean.Papers.g32X ω ^ 2 := rfl

/-- The G32 root tuple over `K = ℚ(√−3)`, at `ζ = (−1 + √−3)/2`.
Source: `hp_rootTupleOver`; `g32d_ParabolicPolarization`. -/
def hp_rootTupleK : Fin 13 → Matrix (Fin 4) (Fin 4) hp_K := hp_rootTupleOver pc_zeta

example : hp_rootTupleK 0 = HodgeLean.Papers.g32R1 pc_zeta := rfl

/-- The six certificate tuples over `K`, at `ζ`, as parameters for `hp_rootTupleK`.
Source: `hp_certOver`; G32 v0.16, Lemma 6.2. -/
def hp_certK : Fin 6 → Fin 13 → Fin 4 → hp_K := hp_certOver pc_zeta

example : hp_certK 5 0 0 = 1 := rfl

end HodgeLean.Foundations.Program
