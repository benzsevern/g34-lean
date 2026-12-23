module

public import Mathlib

@[expose] public section

/-! # Parabolic cocycles of a tuple of matrices: definitions

The parameter model of the parabolic cohomology of a tuple `T₁, …, T_r` of matrices over a field
`K`, with coefficients in the column-vector space `ι → K` on which `Tᵢ` acts on the left (the
local system of the tuple itself: neither its dual nor its conjugate). For a standard generating
system `ℓ₁, …, ℓ_r` of the fundamental group of a punctured sphere with `ℓ₁ ⋯ ℓ_r = 1`, a
cocycle with values in this local system is given by vectors `a_i`, with value
`c_i = (1 − T_i) a_i` on `ℓ_i` (G34 v1.5, paragraph before Lemma `lem:cocycle`, l.400 of the
TeX; G32 v0.16, before Lemma 6.2). This module
holds the parameter space, its trivial part and the quotient `parabolicCocycleSpace`, the
common and local fixed spaces, the cup-product formula of G32 Lemma 6.2 and its descended
pairing, and the monodromy tuple of a representation.

Nothing here identifies the quotient with the cohomology of a punctured sphere or of a cover. These
definitions moved here unchanged from `HodgeLean.Foundations.Program.ParabolicCohomologyDefs`, where
the old `pc_*` names remain as deprecated aliases.
-/

noncomputable section

open Matrix

namespace HodgeLean.Foundations.Library.ParabolicCohomology

/-- `Q_i = T₁ ⋯ T_{i−1}` (index `i` of `Fin r` is the `(i+1)`-st puncture, so `Q` at `0` is `1`).
Source: G32 v0.16, before Lemma 6.2 ("Put `Q_i = T₁ ⋯ T_{i−1}`"). -/
def prefixProduct {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) (i : Fin r) : Matrix ι ι K :=
  (((List.finRange r).filter fun j => j < i).map T).prod

example {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin (r + 1) → Matrix ι ι K) : prefixProduct T 0 = 1 := by
  simp [prefixProduct]

/-- `c_i = (1 − T_i) a_i`, the value on the loop `ℓ_i` of the cocycle with parameters `a`.
Source: G32 v0.16, before Lemma 6.2. -/
def loopValue {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) (a : Fin r → ι → K) (i : Fin r) : ι → K :=
  (1 - T i) *ᵥ a i

example {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (a : Fin r → ι → K) (i : Fin r) : loopValue (fun _ => 1) a i = 0 := by
  simp [loopValue]

/-- `F_i = Σ_{j<i} Q_j c_j`.
Source: G32 v0.16, before Lemma 6.2. -/
def partialSum {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) (a : Fin r → ι → K) (i : Fin r) : ι → K :=
  ∑ j ∈ Finset.univ.filter (· < i), prefixProduct T j *ᵥ loopValue T a j

example {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin (r + 1) → Matrix ι ι K) (a : Fin (r + 1) → ι → K) : partialSum T a 0 = 0 := by
  simp [partialSum]

/-- The product relation `a ↦ Σ_i Q_i (1 − T_i) a_i`, the value of the cocycle on
`ℓ₁ ⋯ ℓ_r`.
Source: G32 v0.16, before Lemma 6.2 ("`Σ_i Q_i(1 − T_i)a_i = 0`"). -/
def productRelation {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) : (Fin r → ι → K) →ₗ[K] (ι → K) where
  toFun a := ∑ i, prefixProduct T i *ᵥ loopValue T a i
  map_add' a b := by
    simp only [loopValue, Pi.add_apply, Matrix.mulVec_add, Finset.sum_add_distrib]
  map_smul' t a := by
    simp only [loopValue, Pi.smul_apply, Matrix.mulVec_smul, Finset.smul_sum, RingHom.id_apply]

example {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) (a : Fin r → ι → K) :
    productRelation T a = ∑ i, prefixProduct T i *ᵥ loopValue T a i := rfl

/-- The parameter space `Z`: the tuples `(a_i)` with `Σ_i Q_i (1 − T_i) a_i = 0`.
Source: G32 v0.16, before Lemma 6.2 and proof of Proposition 6.3. -/
def cocycleParameters {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) : Submodule K (Fin r → ι → K) :=
  LinearMap.ker (productRelation T)

example {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) : (0 : Fin r → ι → K) ∈ cocycleParameters T :=
  Submodule.zero_mem _

/-- The constant tuples `(v, …, v)`: the parameters of the coboundary of `v`, whose value on
`ℓ_i` is `(1 − T_i) v`.
Source: G32 v0.16, Lemma 6.2 ("vanishes on coboundaries"); Brown, *Cohomology of Groups*,
Chapter IV, §2 (coboundaries). -/
def coboundaryParameters {K : Type*} [Field K] (ι : Type*) [Fintype ι] (r : ℕ) :
    Submodule K (Fin r → ι → K) :=
  LinearMap.range (LinearMap.pi fun _ : Fin r => (LinearMap.id : (ι → K) →ₗ[K] (ι → K)))

example {K : Type*} [Field K] (ι : Type*) [Fintype ι] (r : ℕ) (v : ι → K) :
    (fun _ : Fin r => v) ∈ coboundaryParameters (K := K) ι r :=
  ⟨v, rfl⟩

/-- The fixed space `ker(T_i − 1)` of one local monodromy.
Source: G32 v0.16, Proposition 3.1 (`c_τ(g) = rk(τ(g) − 1)`) and Lemma 6.2. -/
def localFixedSpace {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) (i : Fin r) : Submodule K (ι → K) :=
  LinearMap.ker (Matrix.toLin' (T i - 1))

example {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (i : Fin r) : localFixedSpace (fun _ : Fin r => (1 : Matrix ι ι K)) i = ⊤ := by
  simp [localFixedSpace]

/-- The tuples with every `a_i ∈ ker(1 − T_i)`; they give the zero cocycle.
Source: G32 v0.16, Lemma 6.2 ("determined by the cocycle modulo `ker(1 − T_i)`"). -/
def localParameters {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) : Submodule K (Fin r → ι → K) :=
  Submodule.pi Set.univ fun i => localFixedSpace T i

example {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) : (0 : Fin r → ι → K) ∈ localParameters T :=
  Submodule.zero_mem _

/-- The subspace killed in passing from parameters to classes: coboundaries plus the tuples
in `Π_i ker(1 − T_i)`.
Source: G32 v0.16, proof of Proposition 6.3 ("its radical … is spanned by the tuples coming
from coboundaries and the tuples with every `a_i ∈ ker(1 − T_i)`"). -/
def trivialParameters {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) : Submodule K (Fin r → ι → K) :=
  coboundaryParameters ι r ⊔ localParameters T

example {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) : localParameters T ≤ trivialParameters T :=
  le_sup_right

/-- The parameter model of parabolic cohomology, `Z / (Z ∩ (coboundaries + Π_i ker(1 − T_i)))`.
Under product one the intersection is the whole second space
(`HodgeLean.Foundations.Program.pc_trivialPart_le_Z`).
Source: G32 v0.16, Lemma 6.2 and Proposition 3.1; Brown, Chapter IV, §2. -/
abbrev parabolicCocycleSpace {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) : Type _ :=
  cocycleParameters T ⧸ (trivialParameters T).comap (cocycleParameters T).subtype

example {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) : Module K (parabolicCocycleSpace T) := inferInstance

/-- The common fixed space `⋂_i ker(T_i − 1)` (for a generating tuple, the invariants `V^G`).
Source: G32 v0.16, Proposition 3.1 (`H⁰(U₀, 𝕍)`). -/
def commonFixedSpace {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) : Submodule K (ι → K) :=
  ⨅ i, localFixedSpace T i

example {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) (i : Fin r) : commonFixedSpace T ≤ localFixedSpace T i :=
  iInf_le _ i

/-- The common fixed space `⋂_i ker(T_iᵀ − 1)` of the transposes (row vectors fixed by every
`T_i`, the invariants of the dual).
Source: G32 v0.16, Proposition 3.1 (`H⁰(U₀, 𝕍^∨)`). -/
def commonFixedSpaceTranspose {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) : Submodule K (ι → K) :=
  ⨅ i, LinearMap.ker (Matrix.toLin' ((T i)ᵀ - 1))

example {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] :
    commonFixedSpaceTranspose (fun _ : Fin 0 => (1 : Matrix ι ι K)) = ⊤ := by
  simp [commonFixedSpaceTranspose]

/-- The cup product of Lemma 6.2 with fibre pairing `h(x, y) = star x ⬝ᵥ (H *ᵥ y)`,
conjugate-linear in the first variable:
`S(a, b) = Σ_i h(Q_i⁻¹ F^a_i + a_i, c^b_i)`.
Source: G32 v0.16, Lemma 6.2 (`lem:cocycle`). -/
def cupPairing {K : Type*} [Field K] [StarRing K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) (H : Matrix ι ι K) (a b : Fin r → ι → K) : K :=
  ∑ i, star ((prefixProduct T i)⁻¹ *ᵥ partialSum T a i + a i) ⬝ᵥ (H *ᵥ loopValue T b i)

/-- The same pairing written without inverses, `Σ_i h(F^a_i + Q_i a_i, Q_i c^b_i)`; it agrees
with `cupPairing` when the form is invariant (`HodgeLean.Foundations.Program.pc_S_eq_invFree`).
Source: G32 v0.16, Lemma 6.2, with `h(Q⁻¹x, y) = h(x, Qy)` for a `Q`-invariant form. -/
def cupPairingInvFree {K : Type*} [Field K] [StarRing K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} (T : Fin r → Matrix ι ι K) (H : Matrix ι ι K) (a b : Fin r → ι → K) : K :=
  ∑ i, star (partialSum T a i + prefixProduct T i *ᵥ a i) ⬝ᵥ
    (H *ᵥ (prefixProduct T i *ᵥ loopValue T b i))

example {K : Type*} [Field K] [StarRing K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) (H : Matrix ι ι K) (a : Fin r → ι → K) :
    cupPairingInvFree T H a 0 = 0 := by
  simp [cupPairingInvFree, loopValue]

/-- The pairing `cupPairing` as a sesquilinear map, conjugate-linear in the first variable.
Source: G32 v0.16, Lemma 6.2 (`lem:cocycle`); `cupPairing`. -/
def cupPairingForm {K : Type*} [Field K] [StarRing K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ}
    (T : Fin r → Matrix ι ι K) (H : Matrix ι ι K) :
    (Fin r → ι → K) →ₗ⋆[K] (Fin r → ι → K) →ₗ[K] K :=
  LinearMap.mk₂'ₛₗ (starRingEnd K) (RingHom.id K) (cupPairing T H)
    (fun a a' b => by
      simp only [cupPairing, partialSum, loopValue, Pi.add_apply, Matrix.mulVec_add,
        Finset.sum_add_distrib,
        star_add, add_dotProduct]
      abel)
    (fun t a b => by
      have hF : ∀ i, partialSum T (t • a) i = t • partialSum T a i := fun i => by
        simp only [partialSum, loopValue, Pi.smul_apply, Matrix.mulVec_smul, Finset.smul_sum]
      simp only [cupPairing, hF, Pi.smul_apply, Matrix.mulVec_smul, ← smul_add, star_smul,
        smul_dotProduct, starRingEnd_apply, smul_eq_mul, Finset.mul_sum])
    (fun a b b' => by
      simp only [cupPairing, loopValue, Pi.add_apply, Matrix.mulVec_add, dotProduct_add,
        Finset.sum_add_distrib])
    (fun t a b => by
      simp only [cupPairing, loopValue, Pi.smul_apply, Matrix.mulVec_smul, dotProduct_smul,
        RingHom.id_apply, smul_eq_mul, Finset.mul_sum])

example {K : Type*} [Field K] [StarRing K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) (H : Matrix ι ι K) (a b : Fin r → ι → K) :
    cupPairingForm T H a b = cupPairing T H a b := rfl

/-- A linear section `V_par → Z` of the quotient map: the inverse of the quotient map restricted
to a chosen complement of `Z ∩ trivial part` in `Z`.
Source: linear algebra over a field (`Submodule.exists_isCompl`,
`Submodule.quotientEquivOfIsCompl`). -/
def parabolicLift {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) : parabolicCocycleSpace T →ₗ[K] cocycleParameters T :=
  let p := (trivialParameters T).comap (cocycleParameters T).subtype
  (Classical.choose (Submodule.exists_isCompl p)).subtype ∘ₗ
    (Submodule.quotientEquivOfIsCompl p _
      (Classical.choose_spec (Submodule.exists_isCompl p))).toLinearMap

/-- `parabolicLift` is a section of the quotient map: its value maps back to the class it lifts. -/
theorem parabolicLift_mk {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) (x : parabolicCocycleSpace T) :
    Submodule.Quotient.mk (parabolicLift T x) = x :=
  Submodule.mk_quotientEquivOfIsCompl_apply
    (Classical.choose_spec (Submodule.exists_isCompl _)) x

/-- The descended pairing on `V_par`: `cupPairing` evaluated on the representatives chosen by
`parabolicLift`. Under product one and a Hermitian invariant form it does not depend on the
representatives (`HodgeLean.Foundations.Program.pc_SPar_mk`). For a non-invariant form it is still
defined, and it is
sesquilinear by construction.
Source: G32 v0.16, Lemma 6.2 ("vanishes on coboundaries") and proof of Proposition 6.3 (the
form on the quotient by the radical). -/
def parabolicPairing {K : Type*} [Field K] [StarRing K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ}
    (T : Fin r → Matrix ι ι K) (H : Matrix ι ι K) :
    parabolicCocycleSpace T →ₗ⋆[K] parabolicCocycleSpace T →ₗ[K] K :=
  ((cupPairingForm T H).comp ((cocycleParameters T).subtype ∘ₗ parabolicLift T)).compl₂
    ((cocycleParameters T).subtype ∘ₗ parabolicLift T)

example {K : Type*} [Field K] [StarRing K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (T : Fin r → Matrix ι ι K) (H : Matrix ι ι K) (x y : parabolicCocycleSpace T) :
    parabolicPairing T H x y = cupPairing T H (parabolicLift T x) (parabolicLift T y) := rfl

/-- The monodromy tuple `T_i = σ(g_i)` of a representation `σ` and a tuple `g` of group
elements (a Nielsen tuple when `g₁ ⋯ g_r = 1` and the `g_i` generate). The coefficients are
`σ` itself, acting on column vectors.
Source: G32 v0.16, §3.1 (Nielsen classes) and Proposition 3.1. -/
def monodromyTuple {G : Type*} [Monoid G] {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ℕ} (σ : G →* Matrix ι ι K) (g : Fin r → G) :
    Fin r → Matrix ι ι K :=
  fun i => σ (g i)

example {G : Type*} [Monoid G] {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (σ : G →* Matrix ι ι K) :
    monodromyTuple σ (fun _ : Fin 2 => (1 : G)) 0 = 1 :=
  σ.map_one

/-- The invariants `V^G = ⋂_{x ∈ G} ker(σ(x) − 1)` of a representation.
Source: G32 v0.16, Proposition 3.1 (`H⁰(U₀, 𝕍)`). -/
def representationInvariants {G : Type*} [Monoid G] {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (σ : G →* Matrix ι ι K) : Submodule K (ι → K) :=
  ⨅ x : G, LinearMap.ker (Matrix.toLin' (σ x - 1))

example {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] :
    representationInvariants (1 : Unit →* Matrix ι ι K) = ⊤ := by
  simp [representationInvariants]


end HodgeLean.Foundations.Library.ParabolicCohomology
