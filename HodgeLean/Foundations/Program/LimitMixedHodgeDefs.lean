module

public import HodgeLean.Foundations.Program.GaussManinTori
public import HodgeLean.Foundations.Program.MonodromyLinearDefs

@[expose] public section

/-!
# Degenerations over the punctured disc: definitions

Track E1. A polarized variation of Hodge structure over the punctured disc
`Δ* = {0 < |t| < 1}` (D1's `d1_PolarizedVHS ℂ e1_punctured`) is studied through its universal
cover `ℍ → Δ*`, `z ↦ e^{2πiz}` (`e1_cover`). Everything below is constructed from the variation:

* the **monodromy** `T` (`e1_monodromy`) is parallel transport around the image of a path from
  `z₀` to `z₀ + 1`, the counterclockwise generator of `π₁(Δ*, e^{2πiz₀})`;
* the **logarithm** of its unipotent part (`e1_monodromyLog`) is `(1/m) log(T^m)` for the least
  `m > 0` with `T^m` unipotent, and `0` when there is none; `exp` and `log` are the finite
  sums `e1_expNil`, `e1_logUnipotent`;
* the **weight filtration** of a nilpotent `N` centred at `w` (`e1_weightFiltration`) is given
  by the explicit formula `W_k = Σ_{j ≥ w-k} ker N^{k-w+j+1} ∩ im N^j`;
* these linear-algebra definitions, `e1_IsIntegralLattice` and the matrices `e1_tateT`,
  `e1_tateN`, `e1_hyperbolicT` use Mathlib only and are in `MonodromyLinearDefs`;
* the **multivalued period map** (`e1_periodMap`) transports the Hodge filtration at `e(z)` to
  the reference fibre at `e(z₀)` along the image of a path in `ℍ`; the **untwisted period map**
  (`e1_untwisted`) applies `exp(zN)`; the **limit Hodge filtration** (`e1_limitHodge`) is its
  limit as `Im z → ∞` when that limit exists, the limit of subspaces being convergence of frames
  (`e1_SubspaceTendsto`);
* a **mixed Hodge structure** (`e1_IsMixedHodge`) is an increasing filtration `W` of the rational
  space and a decreasing filtration `F` of its complexification inducing on each `Gr^W_k` a
  Hodge filtration of weight `k` (D1's `d1_IsHodgeFiltration`). The repository has no earlier
  mixed Hodge structure API.

The Tate-curve data (`e1_tateT`, `e1_tateN`, `e1_tateFiltration`) and a hyperbolic integral
symplectic matrix (`e1_hyperbolicT`) are the satisfiable and the degenerate linear-algebra
instances. `e1_constEllipticVHS` is a weight-one polarized variation over `Δ*` with an integral
lattice and trivial monodromy (`N = 0`): a trivial consistency witness for the standing
hypotheses of the weight-one statements, not a degeneration. `e1_IsTateFrame` describes the
nontrivial Tate variation (monodromy `[[1, 1], [0, 1]]`, `N ≠ 0`) through a rational frame of the
reference fibre; its existence is a statement.
-/

noncomputable section

open CategoryTheory Manifold Filter Topology
open scoped TensorProduct ContDiff UpperHalfPlane

namespace HodgeLean.Foundations.Program

open HodgeBlocks

section Mixed

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

/-- The graded piece `Gr^W_k = W_k / W_{k-1}` of an increasing filtration, as a quotient of
`W_k`.
Source: Deligne, *Théorie de Hodge II*, Publ. Math. IHES 40 (1971), §1.1. -/
abbrev e1_Gr (W : ℤ → Submodule ℚ V) (k : ℤ) : Type _ :=
  W k ⧸ (W (k - 1)).comap (W k).subtype

example (W : ℤ → Submodule ℚ V) (k : ℤ) : Module.Finite ℚ (e1_Gr W k) := inferInstance

/-- The filtration induced by `F` on `ℂ ⊗ Gr^W_k`: the image of `F^p ∩ (ℂ ⊗ W_k)`.
Source: Deligne, *Théorie de Hodge II*, §1.1.10 and §2.3.1. -/
def e1_grFiltration (W : ℤ → Submodule ℚ V) (F : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) (k : ℤ) :
    ℤ → Submodule ℂ (ℂ ⊗[ℚ] e1_Gr W k) :=
  fun p ↦ ((F p).comap ((W k).subtype.baseChange ℂ)).map
    (((W (k - 1)).comap (W k).subtype).mkQ.baseChange ℂ)

example (W : ℤ → Submodule ℚ V) (k : ℤ) :
    e1_grFiltration W (fun _ ↦ ⊤) k 0 = ⊤ := by
  rw [e1_grFiltration, Submodule.comap_top, Submodule.map_top, LinearMap.range_eq_top]
  exact LinearMap.baseChange_surjective _ (Submodule.mkQ_surjective _)

/-- A rational mixed Hodge structure on `V`: an increasing, exhaustive, separated filtration
`W` of `V` and a decreasing filtration `F` of `ℂ ⊗ V` such that `F` induces on every
`ℂ ⊗ Gr^W_k` a Hodge filtration of weight `k`.
Source: Deligne, *Théorie de Hodge II*, Publ. Math. IHES 40 (1971), Définition 2.3.1;
Peters--Steenbrink, *Mixed Hodge Structures* (2008), Definition 3.1. -/
structure e1_IsMixedHodge (W : ℤ → Submodule ℚ V) (F : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) :
    Prop where
  mono : Monotone W
  bot : ∃ a, W a = ⊥
  top : ∃ c, W c = ⊤
  antitone : Antitone F
  graded : ∀ k, d1_IsHodgeFiltration k (e1_grFiltration W F k)

example (W : ℤ → Submodule ℚ V) (F : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V))
    (h : e1_IsMixedHodge W F) (k : ℤ) : Antitone (e1_grFiltration W F k) :=
  (h.graded k).antitone

end Mixed

section Limits

variable {X : Type*} {H : Type*} [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]

/-- Convergence of subspaces along a filter (convergence in the Grassmannian): frames of `G x`
converge, in coordinates, to a linearly independent frame of `Glim`.
Source: Griffiths--Harris, *Principles of Algebraic Geometry*, ch. 1, §5 (the Grassmannian and
its affine charts); Schmid, Invent. Math. 22 (1973), §4. -/
def e1_SubspaceTendsto (G : X → Submodule ℂ H) (l : Filter X) (Glim : Submodule ℂ H) : Prop :=
  ∃ (r : ℕ) (σ : Fin r → X → H) (σlim : Fin r → H),
    LinearIndependent ℂ σlim ∧ Submodule.span ℂ (Set.range σlim) = Glim ∧
    (∀ᶠ x in l, Submodule.span ℂ (Set.range fun i ↦ σ i x) = G x) ∧
    ∀ i, Tendsto (fun x ↦ d1_coord H (σ i x)) l (𝓝 (d1_coord H (σlim i)))

example : e1_SubspaceTendsto (fun _ : ℕ ↦ (⊥ : Submodule ℂ ℂ)) atTop ⊥ :=
  ⟨0, Fin.elim0, Fin.elim0, linearIndependent_empty_type, by simp,
    Eventually.of_forall fun _ ↦ by simp, fun i ↦ i.elim0⟩

/-- Approximation of subspaces with an error bound `ε`: frames of `G x` lie within `ε x`, in
coordinates, of a linearly independent frame of `Glim`, for `x` eventually along `l`.
Source: Schmid, Invent. Math. 22 (1973), Theorem 4.12 (distance estimates for the nilpotent
orbit); Griffiths--Harris, ch. 1, §5. -/
def e1_SubspaceApprox (G : X → Submodule ℂ H) (l : Filter X) (Glim : Submodule ℂ H)
    (ε : X → ℝ) : Prop :=
  ∃ (r : ℕ) (σ : Fin r → X → H) (σlim : Fin r → H),
    LinearIndependent ℂ σlim ∧ Submodule.span ℂ (Set.range σlim) = Glim ∧
    ∀ᶠ x in l, Submodule.span ℂ (Set.range fun i ↦ σ i x) = G x ∧
      ∀ i, ‖d1_coord H (σ i x) - d1_coord H (σlim i)‖ ≤ ε x

example : e1_SubspaceApprox (fun _ : ℕ ↦ (⊥ : Submodule ℂ ℂ)) atTop ⊥ (fun _ ↦ 0) :=
  ⟨0, Fin.elim0, Fin.elim0, linearIndependent_empty_type, by simp,
    Eventually.of_forall fun _ ↦ ⟨by simp, fun i ↦ i.elim0⟩⟩

end Limits

section Disc

/-- The punctured unit disc `Δ* = {t | 0 < |t| < 1}`, an open subset of `ℂ` and so a complex
manifold.
Source: Schmid, Invent. Math. 22 (1973), §4; Griffiths, Bull. AMS 76 (1970), §10. -/
def e1_punctured : TopologicalSpace.Opens ℂ :=
  ⟨{t | 0 < ‖t‖ ∧ ‖t‖ < 1},
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)⟩

example : (1 / 2 : ℂ) ∈ e1_punctured := by
  show 0 < ‖(1 / 2 : ℂ)‖ ∧ ‖(1 / 2 : ℂ)‖ < 1
  norm_num

theorem e1_qParam_mem (z : ℍ) : Function.Periodic.qParam 1 (z : ℂ) ∈ e1_punctured :=
  ⟨norm_pos_iff.mpr (Function.Periodic.qParam_ne_zero _),
    Function.Periodic.norm_qParam_lt_one one_pos z.im_pos⟩

/-- The universal covering map `ℍ → Δ*`, `z ↦ e^{2πiz}`.
Source: Schmid, Invent. Math. 22 (1973), §4 (the lifted period map on the upper half plane);
Hatcher, *Algebraic Topology*, §1.3. -/
def e1_cover : C(ℍ, e1_punctured) where
  toFun z := ⟨Function.Periodic.qParam 1 z, e1_qParam_mem z⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    unfold Function.Periodic.qParam
    fun_prop

example (z : ℍ) : (e1_cover z : ℂ) = Complex.exp (2 * Real.pi * Complex.I * z / (1 : ℝ)) := rfl

theorem e1_cover_vadd (z : ℍ) : e1_cover ((1 : ℝ) +ᵥ z) = e1_cover z := by
  apply Subtype.ext
  show Complex.exp _ = Complex.exp _
  rw [UpperHalfPlane.coe_vadd, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨1, by push_cast; ring⟩

/-- The counterclockwise generator of `π₁(Δ*, e^{2πiz₀})`: the image under `e1_cover` of a path
in `ℍ` from `z₀` to `z₀ + 1`. Every such path gives the same class, since `ℍ` is contractible.
Source: Hatcher, *Algebraic Topology*, §1.1 (`π₁(S¹) = ℤ`) and §1.3; Schmid, Invent. Math. 22
(1973), §4. -/
def e1_loop (z₀ : ℍ) : Path (e1_cover z₀) (e1_cover z₀) :=
  ((PathConnectedSpace.somePath z₀ ((1 : ℝ) +ᵥ z₀)).map e1_cover.continuous).cast rfl
    (e1_cover_vadd z₀).symm

example (z₀ : ℍ) : e1_loop z₀ 0 = e1_cover z₀ := (e1_loop z₀).source

variable (V : d1_PolarizedVHS ℂ e1_punctured)

/-- The monodromy of a variation over `Δ*`: parallel transport around the generator
`e1_loop z₀`, an automorphism of the fibre at `e^{2πiz₀}`.
Source: Schmid, Invent. Math. 22 (1973), §4; Griffiths, Bull. AMS 76 (1970), §10. -/
def e1_monodromy (z₀ : ℍ) : V.L.fiber (e1_cover z₀) ≃ₗ[ℚ] V.L.fiber (e1_cover z₀) :=
  V.L.transport (Path.Homotopic.Quotient.mk (e1_loop z₀))

example (z₀ : ℍ) (x : V.L.fiber (e1_cover z₀)) :
    e1_monodromy V z₀ x = V.L.transport (Path.Homotopic.Quotient.mk (e1_loop z₀)) x := rfl

/-- The monodromy as an endomorphism.
Source: Schmid, Invent. Math. 22 (1973), §4. -/
abbrev e1_T (z₀ : ℍ) : Module.End ℚ (V.L.fiber (e1_cover z₀)) :=
  (e1_monodromy V z₀).toLinearMap

example (z₀ : ℍ) : e1_T V z₀ = (e1_monodromy V z₀).toLinearMap := rfl

/-- The monodromy logarithm `N = log T_u` of the variation at the reference fibre.
Source: Schmid, Invent. Math. 22 (1973), §4. -/
abbrev e1_N (z₀ : ℍ) : Module.End ℚ (V.L.fiber (e1_cover z₀)) :=
  e1_monodromyLog (e1_T V z₀)

example (z₀ : ℍ) : e1_N V z₀ = e1_monodromyLog (e1_T V z₀) := rfl

/-- Transport from the fibre at `e(z)` to the reference fibre at `e(z₀)` along the image of a
path in `ℍ`; the class does not depend on the path, since `ℍ` is contractible.
Source: Schmid, Invent. Math. 22 (1973), §4; Voisin, *Hodge Theory I*, ch. 9. -/
def e1_liftTransport (z₀ z : ℍ) : V.L.fiber (e1_cover z) ≃ₗ[ℚ] V.L.fiber (e1_cover z₀) :=
  V.L.transport
    (Path.Homotopic.Quotient.mk ((PathConnectedSpace.somePath z z₀).map e1_cover.continuous))

example (z₀ z : ℍ) (x : V.L.fiber (e1_cover z)) : V.L.fiber (e1_cover z₀) :=
  e1_liftTransport V z₀ z x

/-- The multivalued period map, lifted to `ℍ`: the Hodge filtration at `e(z)`, transported to
the reference fibre at `e(z₀)`.
Source: Schmid, Invent. Math. 22 (1973), §4 (the lifted period map `Φ̃ : ℍ → D`); Griffiths,
Publ. Math. IHES 38 (1970), §1. -/
def e1_periodMap (z₀ z : ℍ) (p : ℤ) : Submodule ℂ (V.L.cFiber (e1_cover z₀)) :=
  (V.F p (e1_cover z)).map
    (LinearEquiv.baseChange ℚ ℂ _ _ (e1_liftTransport V z₀ z)).toLinearMap

example (z₀ z : ℍ) : Submodule ℂ (V.L.cFiber (e1_cover z₀)) := e1_periodMap V z₀ z 1

/-- The twist `exp(c N)` on the complexified reference fibre, for `N` on the rational fibre.
Source: Schmid, Invent. Math. 22 (1973), §4. -/
def e1_twist {W : Type*} [AddCommGroup W] [Module ℚ W] (N : Module.End ℚ W) (c : ℂ) :
    Module.End ℂ (ℂ ⊗[ℚ] W) :=
  e1_expNil (c • N.baseChange ℂ)

example {W : Type*} [AddCommGroup W] [Module ℚ W] (c : ℂ) :
    e1_twist (0 : Module.End ℚ W) c = e1_expNil 0 := by
  simp [e1_twist]

/-- The untwisted period map `Ψ(z) = exp(zN) Φ(z)`. With the transport convention of
`e1_periodMap`, `Φ(z + 1) = T⁻¹ Φ(z)`, so `Ψ` is invariant under `z ↦ z + 1` when `T` is
unipotent.
Source: Schmid, Invent. Math. 22 (1973), (4.9) (the untwisted map `Ψ`); Cattani--Kaplan--
Schmid, Ann. of Math. 123 (1986), §1. -/
def e1_untwisted (z₀ z : ℍ) (p : ℤ) : Submodule ℂ (V.L.cFiber (e1_cover z₀)) :=
  (e1_periodMap V z₀ z p).map (e1_twist (e1_N V z₀) (z : ℂ))

example (z₀ z : ℍ) : Submodule ℂ (V.L.cFiber (e1_cover z₀)) := e1_untwisted V z₀ z 1

open scoped Classical in
/-- The limit Hodge filtration `F^p_∞ = lim_{Im z → ∞} Ψ(z)^p` when the limit exists (and `⊥`
otherwise). Existence is the nilpotent orbit theorem; limits of subspaces are unique
(`e1_subspaceTendsto_unique`), so the choice is irrelevant once the limit exists.
Source: Schmid, Invent. Math. 22 (1973), Theorem 4.9 and (4.12); Cattani--Kaplan--Schmid,
Ann. of Math. 123 (1986), §1. -/
def e1_limitHodge (z₀ : ℍ) (p : ℤ) : Submodule ℂ (V.L.cFiber (e1_cover z₀)) :=
  if h : ∃ G, e1_SubspaceTendsto (fun z ↦ e1_untwisted V z₀ z p) UpperHalfPlane.atImInfty G
  then h.choose else ⊥

example (z₀ : ℍ) : Submodule ℂ (V.L.cFiber (e1_cover z₀)) := e1_limitHodge V z₀ 1

end Disc

section Witnesses

/-- The constant weight-one variation over `Δ*` of the elliptic curve with period `i`: marked
period data `(1, i)` at every point, polarized by the standard form. Its monodromy is the
identity, so `N = 0`, `W(N)` is pure and `F_∞ = F`: a trivial consistency witness for the
weight-one hypotheses, not a degeneration.
Source: Birkenhake--Lange, *Complex Abelian Varieties*, 2nd ed., §8.1; Kodaira, *Complex
Manifolds and Deformation of Complex Structures*, §2.3 (trivial families). -/
def e1_constEllipticVHS : d1_PolarizedVHS ℂ e1_punctured :=
  d2_toriVHS
    (d2_constFamily ℂ e1_punctured (d2_ellipticPeriod Complex.I)
      (d2_ellipticPeriod_isPeriodMatrix (by simp)))
    d2_stdRiemann fun _ ↦ d2_ellipticPeriod_isRiemannForm (by simp)

example : e1_constEllipticVHS.weight = 1 := rfl

theorem e1_constEllipticVHS_F_zero (b : e1_punctured) : e1_constEllipticVHS.F 0 b = ⊤ := by
  show d2_filtration (d2_ellipticPeriod Complex.I) 0 = ⊤
  simp [d2_filtration]

theorem e1_constEllipticVHS_F_two (b : e1_punctured) :
    e1_constEllipticVHS.F (0 + (1 : ℕ) + 1) b = ⊥ := by
  show d2_filtration (d2_ellipticPeriod Complex.I) (0 + (1 : ℕ) + 1) = ⊥
  simp [d2_filtration]

example (b : e1_punctured) : e1_constEllipticVHS.F (-1) b = ⊤ := by
  show d2_filtration (d2_ellipticPeriod Complex.I) (-1) = ⊤
  simp [d2_filtration]

example (z₀ : ℍ) : e1_T e1_constEllipticVHS z₀ = 1 := rfl

example (z₀ : ℍ) : e1_IsIntegralLattice (e1_T e1_constEllipticVHS z₀) (e1_stdLattice 2) :=
  e1_isIntegralLattice_one 2

open scoped Classical in
/-- The limit Hodge filtration of the Tate curve: `F⁰ = ℂ²`, `F¹ = ℂ e₂`, `F² = 0`, where `e₂`
spans `ℚ² / im N`.
Source: Carlson--Müller-Stach--Peters, *Period Mappings and Period Domains*, ch. 1 and
ch. 13 (the limit mixed Hodge structure of a degenerating elliptic curve). -/
def e1_tateFiltration : ℤ → Submodule ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ)) :=
  fun p ↦ if p ≤ 0 then ⊤ else if p = 1 then ℂ ∙ ((1 : ℂ) ⊗ₜ Pi.single 1 1) else ⊥

example : e1_tateFiltration 0 = ⊤ := by simp [e1_tateFiltration]

open scoped Classical in
/-- The same shape with `F¹ = ℂ e₁ = (im N)_ℂ`, which is not a limit Hodge filtration.
Source: Deligne, *Théorie de Hodge II*, Définition 2.3.1 (`Gr^W_0` must be of type `(0,0)`). -/
def e1_tateBadFiltration : ℤ → Submodule ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ)) :=
  fun p ↦ if p ≤ 0 then ⊤ else if p = 1 then ℂ ∙ ((1 : ℂ) ⊗ₜ Pi.single 0 1) else ⊥

example : e1_tateBadFiltration 2 = ⊥ := by simp [e1_tateBadFiltration]

/-- A Tate frame of a variation over `Δ*` at the reference point `z₀`: a rational isomorphism
`e` of the fibre at `e^{2πiz₀}` with `ℚ²` carrying the monodromy to `[[1, 1], [0, 1]]` and the
lifted period map to `Φ(z)¹ = ℂ·(-z, 1)`. This is the Tate curve `ℂ*/q^ℤ`, `q = e^{2πiz}`, in the
transport convention of `e1_periodMap` (`Φ(z + 1) = T⁻¹ Φ(z)`).
Source: Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, ch. V (the Tate
curve); Carlson--Müller-Stach--Peters, *Period Mappings and Period Domains*, ch. 1 and ch. 13. -/
structure e1_IsTateFrame (V : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ)
    (e : V.L.fiber (e1_cover z₀) ≃ₗ[ℚ] (Fin 2 → ℚ)) : Prop where
  monodromy : e.conj (e1_T V z₀) = e1_tateT
  period : ∀ z : ℍ, (e1_periodMap V z₀ z 1).map (LinearEquiv.baseChange ℚ ℂ _ _ e).toLinearMap =
    ℂ ∙ ((-(z : ℂ)) ⊗ₜ[ℚ] Pi.single 0 1 + (1 : ℂ) ⊗ₜ[ℚ] Pi.single 1 1)

example (V : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ)
    (e : V.L.fiber (e1_cover z₀) ≃ₗ[ℚ] (Fin 2 → ℚ)) (h : e1_IsTateFrame V z₀ e) :
    e.conj (e1_T V z₀) = e1_tateT :=
  h.monodromy

end Witnesses

end HodgeLean.Foundations.Program
