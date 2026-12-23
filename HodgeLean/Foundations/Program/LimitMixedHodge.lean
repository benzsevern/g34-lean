module

public import HodgeLean.Foundations.Program.LimitMixedHodgeProofs
public import HodgeLean.Foundations.Program.MonodromyLinear

@[expose] public section

/-!
# Degenerations over the punctured disc: monodromy, the weight filtration and the limit mixed
Hodge structure

Track E1, prefix `e1_`. The object is a polarized variation of Hodge structure over the punctured
disc `Δ*` in D1's sense (`d1_PolarizedVHS ℂ e1_punctured`), studied on the universal cover
`ℍ → Δ*`, `z ↦ e^{2πiz}`. Everything named here is constructed from the variation in
`LimitMixedHodgeDefs`: the monodromy `T` (transport around the generator of `π₁(Δ*)`), the
logarithm `N` of its unipotent part, the weight filtration `W(N)` by an explicit formula, the
lifted and untwisted period maps, and the limit Hodge filtration `F_∞` as the limit of the
untwisted period map when it exists.

The statements that use Mathlib only (`exp ∘ log = id` on unipotents, the multiplicative Jordan
decomposition, skewness of `N`, existence, uniqueness and the weight-one shape of the monodromy
weight filtration, Kronecker's step, the Tate logarithm and the hyperbolic degenerate case) are
in `MonodromyLinear`.

What is claimed here, as implications from the hypotheses of each statement:
* the level bound `N^{k+1} = 0` for a mixed Hodge structure `(W(N), F)`, and uniqueness of
  limits of subspaces;
* the Tate limit mixed Hodge structure as a satisfiable instance and a filtration that is not a
  limit mixed Hodge structure as a degenerate case;
* the Tate variation: an effective weight-one polarized variation over `Δ*` with a Tate frame
  (monodromy `[[1, 1], [0, 1]]`), whose monodromy logarithm is nonzero, which has an integral
  lattice, and whose limit filtration is `e1_tateFiltration`. It is the nontrivial instance of
  the weight-one statements; the constant elliptic variation (`N = 0`) used in their examples
  is a trivial consistency witness;
* for a variation over `Δ*`: equivariance of the lifted and untwisted period maps, and, for
  an effective weight-one variation with an integral lattice, Borel's lemma, the monodromy theorem
  with `(T^m - 1)^2 = 0`, existence of `F_∞`, the exponential nilpotent orbit estimate, the shape
  and isotropy of `F_∞`, the limit mixed Hodge structure, `N² = 0`, and `F¹_∞ ∩ (im N)_ℂ = 0`.

What is not claimed: the nilpotent orbit theorem, the limit mixed Hodge structure and the
`SL₂`-orbit theorem in weights other than one; several-variable degenerations (Cattani--Kaplan--
Schmid); the derivative normal form of `g34b_BoundaryPeriodMap.limit`; any geometric family.
-/
noncomputable section

open CategoryTheory Manifold Filter Topology
open scoped TensorProduct ContDiff UpperHalfPlane

namespace HodgeLean.Foundations.Program

open HodgeBlocks

section Rational
variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- **The level bound.** If `(W(N), F)` is a mixed Hodge structure, with `W(N)` centred at any
`w`, and `F^a = V_ℂ`, `F^{a+k+1} = 0`, then `N^{k+1} = 0`: every nonzero `Gr^W_n` carries a Hodge
structure with Hodge numbers in `[a, a + k]`, so `2a ≤ n ≤ 2a + 2k`, while `N^ℓ ≠ 0` forces
`Gr^W_{w+ℓ} ≠ 0` and `Gr^W_{w-ℓ} ≠ 0`.
Source: Schmid, Invent. Math. 22 (1973), Theorem 6.16 and its corollaries; Deligne, *Théorie de
Hodge II*, §2.3. -/
theorem e1_level_of_isMixedHodge {N : Module.End ℚ V} (hN : IsNilpotent N) {w a : ℤ} {k : ℕ}
    {F : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)} (h : e1_IsMixedHodge (e1_weightFiltration N w) F)
    (ha : F a = ⊤) (hk : F (a + k + 1) = ⊥) :
    N ^ (k + 1) = 0 :=
  e1_level_of_isMixedHodge_aux hN h ha hk

example (h : e1_IsMixedHodge (e1_weightFiltration e1_tateN 1) e1_tateFiltration)
    (ha : e1_tateFiltration 0 = ⊤) (hk : e1_tateFiltration (0 + (1 : ℕ) + 1) = ⊥)
    (hN : IsNilpotent e1_tateN) : e1_tateN ^ (1 + 1) = 0 :=
  e1_level_of_isMixedHodge hN h ha hk

end Rational

section Limits
variable {X H : Type*} [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]

/-- Limits of subspaces are unique: the Grassmannian is Hausdorff.
Source: Griffiths--Harris, *Principles of Algebraic Geometry*, ch. 1, §5. -/
theorem e1_subspaceTendsto_unique {G : X → Submodule ℂ H} {l : Filter X} [l.NeBot]
    {A B : Submodule ℂ H} (hA : e1_SubspaceTendsto G l A) (hB : e1_SubspaceTendsto G l B) :
    A = B :=
  e1_subspaceTendsto_unique_aux hA hB

example {l : Filter ℕ} [l.NeBot] {A : Submodule ℂ ℂ}
    (hA : e1_SubspaceTendsto (fun _ ↦ (⊥ : Submodule ℂ ℂ)) l A)
    (hB : e1_SubspaceTendsto (fun _ ↦ (⊥ : Submodule ℂ ℂ)) l ⊥) : A = ⊥ :=
  e1_subspaceTendsto_unique hA hB

end Limits

section Tate

/-- **Satisfiable instance.** The limit mixed Hodge structure of the Tate curve:
`(ℚ², W(N), F_∞)` with `W_0 = W_1 = ℚ e₁`, `W_2 = ℚ²` and `F¹_∞ = ℂ e₂`; `Gr_0` has type
`(0, 0)` and `Gr_2` type `(1, 1)`.
Source: Carlson--Müller-Stach--Peters, *Period Mappings and Period Domains*, ch. 13; Deligne,
*Théorie de Hodge II*, Définition 2.3.1. -/
theorem e1_tate_isMixedHodge :
    e1_IsMixedHodge (e1_weightFiltration e1_tateN 1) e1_tateFiltration :=
  e1_tate_isMixedHodge_aux

example : Monotone (e1_weightFiltration e1_tateN 1) :=
  e1_tate_isMixedHodge.mono

/-- **Degenerate case.** With `F¹ = ℂ e₁ ⊆ (W_0)_ℂ` the pair is not a mixed Hodge structure:
`F¹` would induce all of `Gr_0`, which is then not of type `(0, 0)`.
Source: Deligne, *Théorie de Hodge II*, Définition 2.3.1. -/
theorem e1_tate_not_isMixedHodge :
    ¬ e1_IsMixedHodge (e1_weightFiltration e1_tateN 1) e1_tateBadFiltration :=
  e1_tate_not_isMixedHodge_aux

example : e1_tateBadFiltration ≠ e1_tateFiltration := fun h ↦
  e1_tate_not_isMixedHodge (h ▸ e1_tate_isMixedHodge)

end Tate

section Disc
variable (V : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ)

/-- The monodromy preserves the polarization.
Source: Schmid, Invent. Math. 22 (1973), §4 (`T ∈ G_ℤ`); Griffiths, Publ. Math. IHES 38 (1970),
§1. -/
theorem e1_monodromy_isometry :
    ∀ x y, V.Q (e1_cover z₀) (e1_T V z₀ x) (e1_T V z₀ y) = V.Q (e1_cover z₀) x y :=
  e1_monodromy_isometry_aux V z₀

example (z₀ : ℍ) (x y : e1_constEllipticVHS.L.fiber (e1_cover z₀)) :
    e1_constEllipticVHS.Q (e1_cover z₀) (e1_T e1_constEllipticVHS z₀ x)
      (e1_T e1_constEllipticVHS z₀ y) = e1_constEllipticVHS.Q (e1_cover z₀) x y :=
  e1_monodromy_isometry e1_constEllipticVHS z₀ x y

/-- **Equivariance of the lifted period map.** `Φ(z + 1) = T⁻¹ Φ(z)`: a path from `z + 1` to `z₀`
is homotopic to the translate of a path from `z` to `z₀` followed by the inverse of the lift of
the generator.
Source: Schmid, Invent. Math. 22 (1973), §4; Griffiths, Bull. AMS 76 (1970), §10. -/
theorem e1_periodMap_vadd (z : ℍ) (p : ℤ) :
    e1_periodMap V z₀ ((1 : ℝ) +ᵥ z) p =
      (e1_periodMap V z₀ z p).map ((e1_monodromy V z₀).symm.toLinearMap.baseChange ℂ) :=
  e1_periodMap_vadd_aux V z₀ z p

example (z₀ z : ℍ) :
    e1_periodMap e1_constEllipticVHS z₀ ((1 : ℝ) +ᵥ z) 1 =
      (e1_periodMap e1_constEllipticVHS z₀ z 1).map
        ((e1_monodromy e1_constEllipticVHS z₀).symm.toLinearMap.baseChange ℂ) :=
  e1_periodMap_vadd e1_constEllipticVHS z₀ z 1

/-- **The untwisted map under translation.** `Ψ(z + 1) = exp(N) T⁻¹ Ψ(z) = T_s⁻¹ Ψ(z)`, since `N`
is nilpotent and commutes with `T`.
Source: Schmid, Invent. Math. 22 (1973), (4.9); Cattani--Kaplan--Schmid, Ann. of Math. 123
(1986), §1. -/
theorem e1_untwisted_vadd (z : ℍ) (p : ℤ) :
    e1_untwisted V z₀ ((1 : ℝ) +ᵥ z) p =
      (e1_untwisted V z₀ z p).map
        ((e1_expNil (e1_N V z₀) * (e1_monodromy V z₀).symm.toLinearMap).baseChange ℂ) :=
  e1_untwisted_vadd_aux V z₀ z p

example (z₀ z : ℍ) :
    e1_untwisted e1_constEllipticVHS z₀ ((1 : ℝ) +ᵥ z) 0 =
      (e1_untwisted e1_constEllipticVHS z₀ z 0).map
        ((e1_expNil (e1_N e1_constEllipticVHS z₀) *
          (e1_monodromy e1_constEllipticVHS z₀).symm.toLinearMap).baseChange ℂ) :=
  e1_untwisted_vadd e1_constEllipticVHS z₀ z 0

/-- For unipotent monodromy the untwisted period map is invariant under `z ↦ z + 1`, so it
descends to `Δ*`.
Source: Schmid, Invent. Math. 22 (1973), (4.9). -/
theorem e1_untwisted_periodic (hT : IsNilpotent (e1_T V z₀ - 1)) (z : ℍ) (p : ℤ) :
    e1_untwisted V z₀ ((1 : ℝ) +ᵥ z) p = e1_untwisted V z₀ z p :=
  e1_untwisted_periodic_aux V z₀ hT z p

example (z₀ z : ℍ) :
    e1_untwisted e1_constEllipticVHS z₀ ((1 : ℝ) +ᵥ z) 1 =
      e1_untwisted e1_constEllipticVHS z₀ z 1 :=
  e1_untwisted_periodic e1_constEllipticVHS z₀
    (by rw [show e1_T e1_constEllipticVHS z₀ = 1 from rfl, sub_self]; exact IsNilpotent.zero) z 1

/-- **Borel's lemma in weight one.** For an effective weight-one variation every eigenvalue of
the monodromy has absolute value `1`. Direct route: the lifted period map is a holomorphic map
`ℍ → 𝔥_g` to Siegel space, equivariant for `T ∈ Sp_{2g}(ℝ)`; the Schwarz--Pick lemma for the
bounded symmetric domain `𝔥_g` gives `d(Φ(z), T⁻¹Φ(z)) ≤ d_ℍ(z, z + 1) → 0`.
Source: Borel, *Some metric properties of arithmetic quotients of symmetric spaces and an
extension theorem*, J. Differential Geom. 6 (1972), §3; Schmid, Invent. Math. 22 (1973),
Lemma 4.5. -/
theorem e1_monodromy_eigenvalue_norm_weightOne (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    {Λ : Submodule ℤ (V.L.fiber (e1_cover z₀))} (hΛ : e1_IsIntegralLattice (e1_T V z₀) Λ) :
    ∀ μ : ℂ, Module.End.HasEigenvalue ((e1_T V z₀).baseChange ℂ) μ → ‖μ‖ = 1 :=
  e1_monodromy_eigenvalue_norm_weightOne_aux V z₀ hw h0 hΛ

example (z₀ : ℍ) (μ : ℂ)
    (h : Module.End.HasEigenvalue ((e1_T e1_constEllipticVHS z₀).baseChange ℂ) μ) : ‖μ‖ = 1 :=
  e1_monodromy_eigenvalue_norm_weightOne e1_constEllipticVHS z₀ rfl
    e1_constEllipticVHS_F_zero (e1_isIntegralLattice_one 2) μ h

/-- **The monodromy theorem in weight one.** For an effective weight-one polarized variation over
`Δ*` with an integral lattice, `(T^m - 1)^2 = 0` for some `m > 0`. Route: eigenvalues of
absolute value `1` (`e1_monodromy_eigenvalue_norm_weightOne`), Kronecker
(`e1_quasiUnipotent_of_lattice`), then `N² = 0` (`e1_monodromyLog_sq_weightOne`) and
`e1_pow_sub_one_pow_eq_zero`.
Source: Schmid, Invent. Math. 22 (1973), Lemma 4.5 and Theorem 6.1; Grothendieck, SGA 7 I,
Exposé IX, §3 (semistable reduction of abelian varieties, `(T^m - 1)^2 = 0`). -/
theorem e1_monodromy_quasiUnipotent_weightOne (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    {Λ : Submodule ℤ (V.L.fiber (e1_cover z₀))} (hΛ : e1_IsIntegralLattice (e1_T V z₀) Λ) :
    ∃ m : ℕ, 0 < m ∧ (e1_T V z₀ ^ m - 1) ^ 2 = 0 :=
  e1_monodromy_quasiUnipotent_weightOne_aux V z₀ hw h0 hΛ

example (z₀ : ℍ) : ∃ m : ℕ, 0 < m ∧ (e1_T e1_constEllipticVHS z₀ ^ m - 1) ^ 2 = 0 :=
  e1_monodromy_quasiUnipotent_weightOne e1_constEllipticVHS z₀ rfl
    e1_constEllipticVHS_F_zero (e1_isIntegralLattice_one 2)

/-- **The limit Hodge filtration exists in weight one** (the nilpotent orbit theorem, direct
proof). For an effective weight-one polarized variation over `Δ*` with an integral lattice,
`Ψ(z)^p` converges to `F^p_∞` as `Im z → ∞`, for every `p`. Route: after the base change
`t = s^m`, `Ψ` descends to a holomorphic map from `Δ*_s` to the Lagrangian Grassmannian; in a
Siegel chart adapted to `W(N)` the period matrix is `Ω(z) = z B + Ω₀(s)` with `B` symmetric
rational, and `Ω₀` is bounded near `s = 0`, so it extends over `0` (Riemann).
Source: Schmid, Invent. Math. 22 (1973), Theorem 4.9; Carlson--Müller-Stach--Peters, *Period
Mappings and Period Domains*, ch. 13; Namikawa, *Toroidal Compactification of Siegel Spaces*,
LNM 812 (1980), §5. -/
theorem e1_limitHodge_tendsto_weightOne (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    {Λ : Submodule ℤ (V.L.fiber (e1_cover z₀))} (hΛ : e1_IsIntegralLattice (e1_T V z₀) Λ) :
    ∀ p, e1_SubspaceTendsto (fun z ↦ e1_untwisted V z₀ z p) UpperHalfPlane.atImInfty
      (e1_limitHodge V z₀ p) :=
  e1_limitHodge_tendsto_weightOne_aux V z₀ hw h0 hΛ

example (z₀ : ℍ) : e1_SubspaceTendsto (fun z ↦ e1_untwisted e1_constEllipticVHS z₀ z 1)
    UpperHalfPlane.atImInfty (e1_limitHodge e1_constEllipticVHS z₀ 1) :=
  e1_limitHodge_tendsto_weightOne e1_constEllipticVHS z₀ rfl
    e1_constEllipticVHS_F_zero (e1_isIntegralLattice_one 2) 1

/-- **The nilpotent orbit estimate in weight one.** The untwisted period map approaches `F¹_∞`
exponentially: for some `m > 0` and `C`, frames of `Ψ(z)^1` lie within `C e^{-2π Im z / m}` of a
frame of `F¹_∞` for `Im z` large, since `Ψ(z) = ψ(e^{2πiz/m})` with `ψ` holomorphic at `0`.
Source: Schmid, Invent. Math. 22 (1973), Theorem 4.12; Cattani--Kaplan--Schmid, Ann. of Math.
123 (1986), §1. -/
theorem e1_untwisted_approx_weightOne (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    {Λ : Submodule ℤ (V.L.fiber (e1_cover z₀))} (hΛ : e1_IsIntegralLattice (e1_T V z₀) Λ) :
    ∃ (m : ℕ) (C : ℝ), 0 < m ∧ e1_SubspaceApprox (fun z ↦ e1_untwisted V z₀ z 1)
      UpperHalfPlane.atImInfty (e1_limitHodge V z₀ 1)
      (fun z ↦ C * Real.exp (-2 * Real.pi * z.im / m)) :=
  e1_untwisted_approx_weightOne_aux V z₀ hw h0 hΛ

example (z₀ : ℍ) : ∃ (m : ℕ) (C : ℝ), 0 < m ∧
    e1_SubspaceApprox (fun z ↦ e1_untwisted e1_constEllipticVHS z₀ z 1)
      UpperHalfPlane.atImInfty (e1_limitHodge e1_constEllipticVHS z₀ 1)
      (fun z ↦ C * Real.exp (-2 * Real.pi * z.im / m)) :=
  e1_untwisted_approx_weightOne e1_constEllipticVHS z₀ rfl
    e1_constEllipticVHS_F_zero (e1_isIntegralLattice_one 2)

/-- In weight one the limit filtration is `F⁰_∞ = ⊤ ⊇ F¹_∞ ⊇ F²_∞ = 0`, with `dim F¹_∞ = dim F¹`.
Source: Schmid, Invent. Math. 22 (1973), Theorem 4.9; Griffiths--Harris, ch. 1, §5. -/
theorem e1_limitHodge_shape_weightOne (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    {Λ : Submodule ℤ (V.L.fiber (e1_cover z₀))} (hΛ : e1_IsIntegralLattice (e1_T V z₀) Λ) :
    (∀ p ≤ 0, e1_limitHodge V z₀ p = ⊤) ∧ (∀ p, 2 ≤ p → e1_limitHodge V z₀ p = ⊥) ∧
      Module.finrank ℂ (e1_limitHodge V z₀ 1) = Module.finrank ℂ (V.F 1 (e1_cover z₀)) :=
  e1_limitHodge_shape_weightOne_aux V z₀ hw h0 hΛ

example (z₀ : ℍ) : e1_limitHodge e1_constEllipticVHS z₀ 0 = ⊤ :=
  (e1_limitHodge_shape_weightOne e1_constEllipticVHS z₀ rfl
    e1_constEllipticVHS_F_zero (e1_isIntegralLattice_one 2)).1 0 le_rfl

/-- In weight one `F¹_∞` is isotropic for the polarization (the first Riemann relation passes to
the limit, as `exp(zN)` preserves `Q`).
Source: Schmid, Invent. Math. 22 (1973), §4 (`F_∞ ∈ Ď`); Cattani--Kaplan--Schmid, Ann. of
Math. 123 (1986), §1. -/
theorem e1_limitHodge_isotropic_weightOne (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    {Λ : Submodule ℤ (V.L.fiber (e1_cover z₀))} (hΛ : e1_IsIntegralLattice (e1_T V z₀) Λ) :
    ∀ x ∈ e1_limitHodge V z₀ 1, ∀ y ∈ e1_limitHodge V z₀ 1,
      (V.Q (e1_cover z₀)).baseChange ℂ x y = 0 :=
  e1_limitHodge_isotropic_weightOne_aux V z₀ hw h0 hΛ

example (z₀ : ℍ) (x y : e1_constEllipticVHS.L.cFiber (e1_cover z₀))
    (hx : x ∈ e1_limitHodge e1_constEllipticVHS z₀ 1)
    (hy : y ∈ e1_limitHodge e1_constEllipticVHS z₀ 1) :
    (e1_constEllipticVHS.Q (e1_cover z₀)).baseChange ℂ x y = 0 :=
  e1_limitHodge_isotropic_weightOne e1_constEllipticVHS z₀ rfl
    e1_constEllipticVHS_F_zero (e1_isIntegralLattice_one 2) x hx y hy

/-- **The limit mixed Hodge structure in weight one.** `(H, W(N), F_∞)` with `W(N)` centred at
`1` is a mixed Hodge structure.
Source: Schmid, Invent. Math. 22 (1973), Theorem 6.16; Steenbrink, *Limits of Hodge
structures*, Invent. Math. 31 (1976); Carlson--Müller-Stach--Peters, ch. 13. -/
theorem e1_limitMHS_weightOne (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    {Λ : Submodule ℤ (V.L.fiber (e1_cover z₀))} (hΛ : e1_IsIntegralLattice (e1_T V z₀) Λ) :
    e1_IsMixedHodge (e1_weightFiltration (e1_N V z₀) 1) (e1_limitHodge V z₀) :=
  e1_limitMHS_weightOne_aux V z₀ hw h0 hΛ

example (z₀ : ℍ) :
    e1_IsMixedHodge (e1_weightFiltration (e1_N e1_constEllipticVHS z₀) 1)
      (e1_limitHodge e1_constEllipticVHS z₀) :=
  e1_limitMHS_weightOne e1_constEllipticVHS z₀ rfl
    e1_constEllipticVHS_F_zero (e1_isIntegralLattice_one 2)

/-- In weight one `N² = 0`, from the limit mixed Hodge structure (`e1_limitMHS_weightOne`) and
the level bound (`e1_level_of_isMixedHodge` with `a = 0`, `k = 1`).
Source: Schmid, Invent. Math. 22 (1973), Theorem 6.16; Grothendieck, SGA 7 I, Exposé IX, §3. -/
theorem e1_monodromyLog_sq_weightOne (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    {Λ : Submodule ℤ (V.L.fiber (e1_cover z₀))} (hΛ : e1_IsIntegralLattice (e1_T V z₀) Λ) :
    e1_N V z₀ ^ 2 = 0 :=
  e1_monodromyLog_sq_weightOne_aux V z₀ hw h0 hΛ

example (z₀ : ℍ) : e1_N e1_constEllipticVHS z₀ ^ 2 = 0 :=
  e1_monodromyLog_sq_weightOne e1_constEllipticVHS z₀ rfl
    e1_constEllipticVHS_F_zero (e1_isIntegralLattice_one 2)

/-- In weight one `F¹_∞ ∩ (im N)_ℂ = 0`: `im N = W_0 = Gr_0` has type `(0, 0)`. This is the
one-variable form of the field `g34b_BoundaryPeriodMap.hodgeTate`.
Source: Schmid, Invent. Math. 22 (1973), Theorem 6.16; Cattani--Kaplan--Schmid, Ann. of Math.
123 (1986), §2. -/
theorem e1_limitHodge_inf_range_weightOne (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    {Λ : Submodule ℤ (V.L.fiber (e1_cover z₀))} (hΛ : e1_IsIntegralLattice (e1_T V z₀) Λ) :
    e1_limitHodge V z₀ 1 ⊓ LinearMap.range ((e1_N V z₀).baseChange ℂ) = ⊥ :=
  e1_limitHodge_inf_range_weightOne_aux V z₀ hw h0 hΛ

example (z₀ : ℍ) :
    e1_limitHodge e1_constEllipticVHS z₀ 1 ⊓
      LinearMap.range ((e1_N e1_constEllipticVHS z₀).baseChange ℂ) = ⊥ :=
  e1_limitHodge_inf_range_weightOne e1_constEllipticVHS z₀ rfl
    e1_constEllipticVHS_F_zero (e1_isIntegralLattice_one 2)

end Disc

section TateVariation

/-- **The Tate variation.** There is an effective weight-one polarized variation over `Δ*`
which, at every reference point `z₀`, has a Tate frame: a rational isomorphism of the fibre
with `ℚ²` carrying the monodromy to `[[1, 1], [0, 1]]` and the lifted period map to
`Φ(z)¹ = ℂ·(-z, 1)`. It is the variation `H¹` of the Tate curve `ℂ*/q^ℤ`, `q = e^{2πiz}`: the
local system on `Δ*` with this monodromy, and `F¹_t = ℂ·(-log t / 2πi, 1)` in a flat frame,
which is well defined because the transport around the generator is `T`.
Source: Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, ch. V (the Tate
curve); Carlson--Müller-Stach--Peters, *Period Mappings and Period Domains*, ch. 1 and ch. 13;
Deligne, *Équations différentielles à points singuliers réguliers*, LNM 163, I.1 (local systems
as representations of `π₁`). -/
theorem e1_tateVHS_exists :
    ∃ V : d1_PolarizedVHS ℂ e1_punctured, V.weight = 1 ∧ (∀ b, V.F 0 b = ⊤) ∧
      ∀ z₀ : ℍ, ∃ e : V.L.fiber (e1_cover z₀) ≃ₗ[ℚ] (Fin 2 → ℚ), e1_IsTateFrame V z₀ e :=
  e1_tateVHS_exists_aux

example : ∃ V : d1_PolarizedVHS ℂ e1_punctured, V.weight = 1 :=
  let ⟨V, hw, _⟩ := e1_tateVHS_exists
  ⟨V, hw⟩

variable (V : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ)
  (e : V.L.fiber (e1_cover z₀) ≃ₗ[ℚ] (Fin 2 → ℚ))

/-- In a Tate frame the monodromy logarithm is `[[0, 1], [0, 0]]`, and in particular `N ≠ 0`:
the logarithm commutes with conjugation, and `e1_tate_monodromyLog`.
Source: Carlson--Müller-Stach--Peters, *Period Mappings and Period Domains*, ch. 1; Schmid,
Invent. Math. 22 (1973), §4. -/
theorem e1_tateFrame_monodromyLog (h : e1_IsTateFrame V z₀ e) :
    e.conj (e1_N V z₀) = e1_tateN ∧ e1_N V z₀ ≠ 0 :=
  e1_tateFrame_monodromyLog_aux V z₀ e h

example : ∃ (V : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ), e1_N V z₀ ≠ 0 := by
  obtain ⟨V, -, -, hV⟩ := e1_tateVHS_exists
  obtain ⟨e, he⟩ := hV UpperHalfPlane.I
  exact ⟨V, UpperHalfPlane.I, (e1_tateFrame_monodromyLog V UpperHalfPlane.I e he).2⟩

/-- In a Tate frame the pullback of `ℤ²` is an integral lattice for the monodromy, since
`[[1, 1], [0, 1]]` preserves `ℤ²`.
Source: Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, ch. V; Schmid,
Invent. Math. 22 (1973), §4. -/
theorem e1_tateFrame_lattice (h : e1_IsTateFrame V z₀ e) :
    e1_IsIntegralLattice (e1_T V z₀)
      ((e1_stdLattice 2).comap (e.toLinearMap.restrictScalars ℤ)) :=
  e1_tateFrame_lattice_aux V z₀ e h

/-- **The Tate limit filtration.** For an effective weight-one variation with a Tate frame, the
limit Hodge filtration is, in the frame, `e1_tateFiltration`: `F⁰_∞ = ℂ²`, `F¹_∞ = ℂ e₂`,
`F²_∞ = 0`. Indeed `exp(zN)(-z, 1) = (0, 1)`, so the untwisted period map is constant.
Source: Carlson--Müller-Stach--Peters, *Period Mappings and Period Domains*, ch. 13; Schmid,
Invent. Math. 22 (1973), (4.9). -/
theorem e1_tateFrame_limitHodge (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    (h : e1_IsTateFrame V z₀ e) (p : ℤ) :
    (e1_limitHodge V z₀ p).map (LinearEquiv.baseChange ℚ ℂ _ _ e).toLinearMap =
      e1_tateFiltration p :=
  e1_tateFrame_limitHodge_aux V z₀ e hw h0 h p

/- The weight-one route applies to a variation with nonzero monodromy logarithm. -/
example : ∃ (V : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ), e1_N V z₀ ≠ 0 ∧
    e1_IsMixedHodge (e1_weightFiltration (e1_N V z₀) 1) (e1_limitHodge V z₀) := by
  obtain ⟨V, hw, h0, hV⟩ := e1_tateVHS_exists
  obtain ⟨e, he⟩ := hV UpperHalfPlane.I
  exact ⟨V, UpperHalfPlane.I, (e1_tateFrame_monodromyLog V UpperHalfPlane.I e he).2,
    e1_limitMHS_weightOne V UpperHalfPlane.I hw h0 (e1_tateFrame_lattice V UpperHalfPlane.I e he)⟩

example (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤) (h : e1_IsTateFrame V z₀ e) :
    (e1_limitHodge V z₀ 1).map (LinearEquiv.baseChange ℚ ℂ _ _ e).toLinearMap =
      ℂ ∙ ((1 : ℂ) ⊗ₜ[ℚ] Pi.single 1 1) := by
  rw [e1_tateFrame_limitHodge V z₀ e hw h0 h]
  simp [e1_tateFiltration]

end TateVariation

end HodgeLean.Foundations.Program
