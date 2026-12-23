module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import HodgeLean.Foundations.Program.LimitMixedHodgeBorCaratheodory
public import HodgeLean.Foundations.Program.LimitMixedHodgeDefs
public import HodgeLean.Foundations.Program.MonodromyLinearDefs

@[expose] public section

/-!
# Geometry of period domains: constructions

Track D1b. Fix a finite-dimensional rational space `V`, a weight `n`, a rational form `Q` and
Hodge numbers `f p = dim F^p`; write `H = ℂ ⊗ V`, `σ = sigmaQ V` and `Q_ℂ = Q.baseChange ℂ`.
Everything below is constructed from these data and from D1's `d1_PeriodDomain`; nothing here
asserts a theorem.

* `d1b_Flag V`: filtrations of `H`, topologised by the orthogonal projections onto their steps
  for the Euclidean structure carried by Mathlib's chosen basis (`d1b_flagEmbedding`).
* `d1b_CompactDual n Q f`: the compact dual `Ď`, flags with `F^{n-p+1} = (F^p)^⊥` for `Q_ℂ`.
* `d1b_IsOpposite`, `d1b_conj`: flags in general position, and the conjugate flag.
* `d1b_lieAlg Q`, `d1b_nil Q C`: the Lie algebra `𝔤_ℂ` of `Aut(H, Q_ℂ)` and the nilradical
  `{X ∈ 𝔤_ℂ | X C^q ⊆ C^{q+1}}` of the stabilizer of a flag `C`.
* `d1b_cell G₀ Y = exp(Y) G₀` and its inverse `d1b_chartInv`: the charts of `Ď`, with model
  `d1b_nilCoord Q C`, the nilradical in matrix coordinates.
* `d1b_act g G`: the action of `G_ℝ` (`e1bor_IsRealIsometry`) on flags.
* `d1b_horizontal Q G C`: the horizontal part `X F^p ⊆ F^{p-1}` of the chart model.
* `d1b_hodgeProj`, `d1b_weil`, `d1b_hodgeNormSq`: the Hodge projections, the Weil operator and
  the Hodge norm `Q_ℂ(C x, σ x)`.
* `d1b_gsNormSq G X = tr(X^† X)`, adjoint for the Hodge inner product at `G`: the
  Griffiths--Schmid metric on the chart model `𝔫⁻ ≅ T_G D`.
* `d1b_tangent`, `d1b_speedSq`: the tangent vector of a map `ℂ → D` read in the chart centred
  at the image point, and its squared Griffiths--Schmid length.
* `d1b_IsAdmissible`, `d1b_curveSpeed`, `d1b_dist`: `C¹` curves in `D`, their speed, and the
  induced distance, an infimum of lengths in `[0, ∞]`.
-/

noncomputable section

open Module Set Topology Manifold
open scoped TensorProduct ComplexConjugate ENNReal Matrix UpperHalfPlane

namespace HodgeLean.Foundations.Program

open HodgeBlocks

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

section Flags

variable (V) in
/-- Filtrations of `ℂ ⊗ V` indexed by `ℤ`: the ambient type of the compact dual.
Source: Griffiths, *Periods of integrals on algebraic manifolds I*, Amer. J. Math. 90 (1968),
§3; Carlson--Müller-Stach--Peters, *Period Mappings and Period Domains* (2017), §4.3. -/
def d1b_Flag : Type _ := ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)

example : d1b_Flag V := fun _ ↦ ⊤

variable (V) in
/-- Euclidean coordinates on `ℂ ⊗ V` from Mathlib's chosen basis.
Source: Bourbaki, *Algèbre*, ch. II, §7; `Module.finBasis`, `EuclideanSpace`. -/
def d1b_euclid :
    (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V))) :=
  (d1_coord (ℂ ⊗[ℚ] V)).trans (WithLp.linearEquiv 2 ℂ _).symm

example : d1b_euclid V 0 = 0 := map_zero _

/-- The orthogonal projection onto a subspace, in Euclidean coordinates. A subspace is
determined by its projection, so these projections embed the Grassmannian.
Source: Griffiths--Harris, *Principles of Algebraic Geometry*, ch. 1, §5 (Grassmannians);
Mathlib `Submodule.starProjection`. -/
def d1b_proj (W : Submodule ℂ (ℂ ⊗[ℚ] V)) :
    EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V))) →L[ℂ]
      EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V))) :=
  (W.map (d1b_euclid V).toLinearMap).starProjection

example : d1b_proj (⊥ : Submodule ℂ (ℂ ⊗[ℚ] V)) = 0 := by
  simp [d1b_proj]

variable (V) in
/-- A flag goes to the family of orthogonal projections onto its steps.
Source: Griffiths--Harris, *Principles of Algebraic Geometry*, ch. 1, §5; Carlson--Müller-Stach--
Peters, §4.3 (flag manifolds as products of Grassmannians). -/
def d1b_flagEmbedding (G : d1b_Flag V) :
    ℤ → (EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V))) →L[ℂ]
      EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))) :=
  fun p ↦ d1b_proj (G p)

/-- The topology of flags: induced by the orthogonal projections onto the steps.
Source: Griffiths--Harris, *Principles of Algebraic Geometry*, ch. 1, §5. -/
instance : TopologicalSpace (d1b_Flag V) :=
  TopologicalSpace.induced (d1b_flagEmbedding V) inferInstance

example : Continuous (d1b_flagEmbedding V) := continuous_induced_dom

/-- An isotropic flag of weight `n` for `Q`: decreasing, exhaustive, separated, and
`F^{n-p+1} = (F^p)^⊥` for `Q_ℂ` (the first Hodge--Riemann relation in its sharp form).
Source: Griffiths, Amer. J. Math. 90 (1968), §3 (the compact dual `Ď`); Carlson--Müller-Stach--
Peters, §4.3. -/
structure d1b_IsIsotropicFlag (n : ℤ) (Q : LinearMap.BilinForm ℚ V) (G : d1b_Flag V) :
    Prop where
  antitone : Antitone G
  exhaustive : ∃ a, G a = ⊤
  separated : ∃ c, G c = ⊥
  orthogonal : ∀ p, G (n - p + 1) = (Q.baseChange ℂ).orthogonal (G p)

/-- The compact dual `Ď`: isotropic flags of weight `n` with Hodge numbers `f p = dim F^p`.
Source: Griffiths, Amer. J. Math. 90 (1968), §3; Carlson--Müller-Stach--Peters, §4.3. -/
def d1b_CompactDual (n : ℤ) (Q : LinearMap.BilinForm ℚ V) (f : ℤ → ℕ) : Set (d1b_Flag V) :=
  {G | d1b_IsIsotropicFlag n Q G ∧ ∀ p, finrank ℂ (G p) = f p}

example (Q : LinearMap.BilinForm ℚ V) (f : ℤ → ℕ) : Set (d1b_Flag V) := d1b_CompactDual 1 Q f

/-- Two flags are opposite when `G^p ⊕ C^{n-p+1} = ℂ ⊗ V` for every `p`.
Source: Borel--Tits, *Groupes réductifs*, Publ. Math. IHES 27 (1965), §4 (opposite parabolics);
Carlson--Müller-Stach--Peters, §4.3. -/
def d1b_IsOpposite (n : ℤ) (G C : d1b_Flag V) : Prop :=
  ∀ p, IsCompl (G p) (C (n - p + 1))

example : d1b_IsOpposite 0 (fun p : ℤ ↦ if p ≤ 0 then (⊤ : Submodule ℂ (ℂ ⊗[ℚ] V)) else ⊥)
    (fun p : ℤ ↦ if p ≤ 0 then (⊤ : Submodule ℂ (ℂ ⊗[ℚ] V)) else ⊥) := by
  intro p
  by_cases hp : p ≤ 0
  · have h : ¬ (0 - p + 1 ≤ 0) := by omega
    simp only [hp, h, ↓reduceIte]
    exact isCompl_top_bot
  · have h : 0 - p + 1 ≤ 0 := by omega
    simp only [hp, h, ↓reduceIte]
    exact isCompl_bot_top

/-- The conjugate flag `p ↦ σ F^p`.
Source: Griffiths, Amer. J. Math. 90 (1968), §2. -/
def d1b_conj (G : d1b_Flag V) : d1b_Flag V := fun p ↦ (G p).map (sigmaQ V)

example (G : d1b_Flag V) (p : ℤ) : d1b_conj G p = (G p).map (sigmaQ V) := rfl

end Flags

section Variation

/-- The lifted period map of a variation over the punctured disc, regarded as a total map on
`ℂ` with values in the fixed reference fibre.  Its value off the upper half-plane is fixed at
the reference filtration; all geometric statements restrict it to `0 < im z`.
Source: Schmid, Invent. Math. 22 (1973), §4; Griffiths, Publ. Math. IHES 38 (1970), §1. -/
def d1b_vhsPeriodMap (V : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ) :
    ℂ → d1b_Flag (V.L.fiber (e1_cover z₀)) := fun z ↦
  if hz : 0 < z.im then e1_periodMap V z₀ ⟨z, hz⟩ else e1_periodMap V z₀ z₀

example (V : d1_PolarizedVHS ℂ e1_punctured) (z₀ z : ℍ) :
    d1b_vhsPeriodMap V z₀ z = e1_periodMap V z₀ z := by
  simp [d1b_vhsPeriodMap, z.im_pos]
  rfl

end Variation

section Lie

variable (Q : LinearMap.BilinForm ℚ V)

/-- The Lie algebra `𝔤_ℂ` of `Aut(ℂ ⊗ V, Q_ℂ)`: endomorphisms with
`Q_ℂ(X x, y) + Q_ℂ(x, X y) = 0`.
Source: Humphreys, *Introduction to Lie Algebras and Representation Theory*, §1.2 (classical
algebras); Griffiths--Schmid, *Locally homogeneous complex manifolds*, Acta Math. 123 (1969),
§3. -/
def d1b_lieAlg : Submodule ℂ (Module.End ℂ (ℂ ⊗[ℚ] V)) where
  carrier := {X | ∀ x y, Q.baseChange ℂ (X x) y + Q.baseChange ℂ x (X y) = 0}
  add_mem' {X Y} hX hY x y := by
    simp only [LinearMap.add_apply, map_add, LinearMap.add_apply]
    linear_combination hX x y + hY x y
  zero_mem' x y := by simp
  smul_mem' c X hX x y := by
    simp only [LinearMap.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    linear_combination c * hX x y

example : (0 : Module.End ℂ (ℂ ⊗[ℚ] V)) ∈ d1b_lieAlg Q := Submodule.zero_mem _

/-- The nilradical of the stabilizer of a flag `C`: elements of `𝔤_ℂ` with `X C^q ⊆ C^{q+1}`.
For `C` opposite to `G₀` it is the model of the big cell of `Ď` through `G₀`.
Source: Borel--Tits, Publ. Math. IHES 27 (1965), §4; Carlson--Müller-Stach--Peters, §4.3
(the open cell `exp(𝔫⁻) · F`). -/
def d1b_nil (C : d1b_Flag V) : Submodule ℂ (Module.End ℂ (ℂ ⊗[ℚ] V)) :=
  d1b_lieAlg Q ⊓
    { carrier := {X | ∀ q, ∀ x ∈ C q, X x ∈ C (q + 1)}
      add_mem' := fun hX hY q x hx ↦ Submodule.add_mem _ (hX q x hx) (hY q x hx)
      zero_mem' := fun _ _ _ ↦ Submodule.zero_mem _
      smul_mem' := fun c _ hX q x hx ↦ Submodule.smul_mem _ c (hX q x hx) }

example (C : d1b_Flag V) : (0 : Module.End ℂ (ℂ ⊗[ℚ] V)) ∈ d1b_nil Q C := Submodule.zero_mem _

variable (V) in
/-- Matrix coordinates on endomorphisms of `ℂ ⊗ V`, in Mathlib's chosen basis.
Source: Bourbaki, *Algèbre*, ch. II, §10; `LinearMap.toMatrix`. -/
def d1b_endCoord :
    Module.End ℂ (ℂ ⊗[ℚ] V) ≃ₗ[ℂ]
      (Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → ℂ) :=
  (LinearMap.toMatrix (Module.finBasis ℂ _) (Module.finBasis ℂ _)).trans
    (Matrix.ofLinearEquiv ℂ).symm

example : d1b_endCoord V 0 = 0 := map_zero _

/-- The chart model at a flag `C`: the nilradical `d1b_nil Q C` in matrix coordinates, a normed
complex space.
Source: Carlson--Müller-Stach--Peters, §4.3; Borel--Tits, Publ. Math. IHES 27 (1965), §4. -/
def d1b_nilCoord (C : d1b_Flag V) :
    Submodule ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → ℂ) :=
  (d1b_nil Q C).map (d1b_endCoord V).toLinearMap

example (C : d1b_Flag V) : NormedSpace ℂ (d1b_nilCoord Q C) := inferInstance

/-- The cell map `Y ↦ exp(Y) G₀`, for matrix coordinates `Y`.
Source: Carlson--Müller-Stach--Peters, §4.3; Griffiths--Schmid, Acta Math. 123 (1969), §3. -/
def d1b_cell (G₀ : d1b_Flag V)
    (Y : Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → ℂ) : d1b_Flag V :=
  fun p ↦ (G₀ p).map (e1_expNil ((d1b_endCoord V).symm Y))

example (G₀ : d1b_Flag V) : d1b_Flag V := d1b_cell G₀ 0

/-- The chart of `Ď` centred at `G₀` with model `d1b_nilCoord Q C`: an inverse of the cell map,
chosen by `Function.invFun`.
Source: Carlson--Müller-Stach--Peters, §4.3; Borel--Tits, Publ. Math. IHES 27 (1965), §4. -/
def d1b_chartInv (G₀ C : d1b_Flag V) (G : d1b_Flag V) : d1b_nilCoord Q C :=
  Function.invFun (fun Y : d1b_nilCoord Q C ↦ d1b_cell G₀ (Y : _)) G

example (G₀ C : d1b_Flag V) : d1b_nilCoord Q C := d1b_chartInv Q G₀ C G₀

/-- A linear automorphism acts on flags stepwise.
Source: Griffiths, Amer. J. Math. 90 (1968), §3 (the action of `G_ℝ` on `D`). -/
def d1b_act (g : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V)) (G : d1b_Flag V) : d1b_Flag V :=
  fun p ↦ (G p).map g.toLinearMap

example (G : d1b_Flag V) : d1b_act (LinearEquiv.refl ℂ _) G = G := by
  funext p; simp [d1b_act]

omit [Module.Finite ℚ V] in
theorem d1b_refl_isRealIsometry : e1bor_IsRealIsometry Q (LinearEquiv.refl ℂ (ℂ ⊗[ℚ] V)) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- The horizontal part of the chart model at `G`: elements `X` of `d1b_nil Q C` with
`X F^p ⊆ F^{p-1}`. For `C = σG` and `G ∈ D` this is `𝔤^{-1,1}`, the horizontal tangent space
`T^h_G D`, the `F^{p-1}/F^p` part of `⊕ Hom(F^p, H/F^p)`.
Source: Griffiths, *Periods of integrals on algebraic manifolds III*, Publ. Math. IHES 38 (1970),
§1; Griffiths--Schmid, Acta Math. 123 (1969), §8; Carlson--Müller-Stach--Peters, §13.1. -/
def d1b_horizontal (G C : d1b_Flag V) : Submodule ℂ (Module.End ℂ (ℂ ⊗[ℚ] V)) :=
  d1b_nil Q C ⊓
    { carrier := {X | ∀ p, ∀ x ∈ G p, X x ∈ G (p - 1)}
      add_mem' := fun hX hY p x hx ↦ Submodule.add_mem _ (hX p x hx) (hY p x hx)
      zero_mem' := fun _ _ _ ↦ Submodule.zero_mem _
      smul_mem' := fun c _ hX p x hx ↦ Submodule.smul_mem _ c (hX p x hx) }

example (G C : d1b_Flag V) : d1b_horizontal Q G C ≤ d1b_nil Q C := inf_le_left

end Lie

section Hodge

open scoped Classical in
/-- The projection onto `H^{p,n-p} = F^p ∩ σF^{n-p}` along `F^{p+1} + σF^{n-p+1}`, or `0` when
these are not complements.
Source: Deligne, *Théorie de Hodge II*, Publ. Math. IHES 40 (1971), §1.2; Voisin, *Hodge
Theory I*, ch. 7. -/
def d1b_hodgeProj (n : ℤ) (G : d1b_Flag V) (p : ℤ) : Module.End ℂ (ℂ ⊗[ℚ] V) :=
  if h : IsCompl (d1_hodgePiece n G (p, n - p)) (G (p + 1) ⊔ (G (n - p + 1)).map (sigmaQ V))
  then (d1_hodgePiece n G (p, n - p)).subtype ∘ₗ
    (d1_hodgePiece n G (p, n - p)).projectionOnto _ h
  else 0

example (n : ℤ) (G : d1b_Flag V) (p : ℤ) : Module.End ℂ (ℂ ⊗[ℚ] V) := d1b_hodgeProj n G p

/-- The Weil operator `C = Σ_p i^{p-q} π^{p,q}`, `q = n - p`.
Source: Weil, *Introduction à l'étude des variétés kählériennes* (1958); Deligne, Publ. Math.
IHES 40 (1971), §2.1; Voisin, *Hodge Theory I*, §6.3. -/
def d1b_weil (n : ℤ) (G : d1b_Flag V) : Module.End ℂ (ℂ ⊗[ℚ] V) :=
  ∑ᶠ p : ℤ, Iexp (2 * p - n) • d1b_hodgeProj n G p

example (n : ℤ) (G : d1b_Flag V) : Module.End ℂ (ℂ ⊗[ℚ] V) := d1b_weil n G

/-- The Hodge inner product `h_G(x, y) = Q_ℂ(C x, σ y)`.
Source: Griffiths, Amer. J. Math. 90 (1968), §2; Schmid, Invent. Math. 22 (1973), §1. -/
def d1b_hodgeForm (n : ℤ) (Q : LinearMap.BilinForm ℚ V) (G : d1b_Flag V)
    (x y : ℂ ⊗[ℚ] V) : ℂ :=
  Q.baseChange ℂ (d1b_weil n G x) (sigmaQ V y)

example (n : ℤ) (Q : LinearMap.BilinForm ℚ V) (G : d1b_Flag V) (y : ℂ ⊗[ℚ] V) :
    d1b_hodgeForm n Q G 0 y = 0 := by simp [d1b_hodgeForm]

/-- The Hodge norm `K_G(x) = Re Q_ℂ(C x, σ x)`.
Source: Griffiths, Amer. J. Math. 90 (1968), §2; Schmid, Invent. Math. 22 (1973), §1. -/
def d1b_hodgeNormSq (n : ℤ) (Q : LinearMap.BilinForm ℚ V) (G : d1b_Flag V)
    (x : ℂ ⊗[ℚ] V) : ℝ :=
  (d1b_hodgeForm n Q G x x).re

example (n : ℤ) (Q : LinearMap.BilinForm ℚ V) (G : d1b_Flag V) :
    d1b_hodgeNormSq n Q G 0 = 0 := by simp [d1b_hodgeNormSq, d1b_hodgeForm]

/-- The Gram matrix of the Hodge inner product in Mathlib's chosen basis.
Source: Horn--Johnson, *Matrix Analysis*, §7.2 (Gram matrices). -/
def d1b_gram (n : ℤ) (Q : LinearMap.BilinForm ℚ V) (G : d1b_Flag V) :
    Matrix (Fin (finrank ℂ (ℂ ⊗[ℚ] V))) (Fin (finrank ℂ (ℂ ⊗[ℚ] V))) ℂ :=
  Matrix.of fun i j ↦ d1b_hodgeForm n Q G (Module.finBasis ℂ _ i) (Module.finBasis ℂ _ j)

example (n : ℤ) (Q : LinearMap.BilinForm ℚ V) (G : d1b_Flag V) :
    Matrix (Fin (finrank ℂ (ℂ ⊗[ℚ] V))) (Fin (finrank ℂ (ℂ ⊗[ℚ] V))) ℂ := d1b_gram n Q G

/-- The Griffiths--Schmid metric on the chart model: the Hilbert--Schmidt norm
`tr(X^† X)` for the Hodge inner product at `G`, where `X^† = N⁻¹ Aᴴ N` with `A` the matrix of
`X` and `N` the transposed Gram matrix. On `𝔫⁻ ≅ T_G D` it is the `G_ℝ`-invariant Hermitian
metric induced by the trace form.
Source: Griffiths--Schmid, *Locally homogeneous complex manifolds*, Acta Math. 123 (1969), §§3
and 8; Carlson--Müller-Stach--Peters, §13.1. -/
def d1b_gsNormSq (n : ℤ) (Q : LinearMap.BilinForm ℚ V) (G : d1b_Flag V)
    (X : Module.End ℂ (ℂ ⊗[ℚ] V)) : ℝ :=
  let N := (d1b_gram n Q G)ᵀ
  let A := LinearMap.toMatrix (Module.finBasis ℂ _) (Module.finBasis ℂ _) X
  (Matrix.trace (N⁻¹ * Aᴴ * N * A)).re

example (n : ℤ) (Q : LinearMap.BilinForm ℚ V) (G : d1b_Flag V) :
    d1b_gsNormSq n Q G 0 = 0 := by simp [d1b_gsNormSq]

end Hodge

section Tangent

variable (n : ℤ) (Q : LinearMap.BilinForm ℚ V)

/-- The tangent vector at `z` of a map `Φ : ℂ → Flag`, read in the chart centred at `Φ z` with
model `𝔫(σ Φ z)`: the complex derivative of the chart coordinates, as an endomorphism.
Source: Griffiths--Schmid, Acta Math. 123 (1969), §3 (`T_F D ≅ 𝔤/𝔟 ≅ 𝔫⁻`); Carlson--
Müller-Stach--Peters, §4.3. -/
def d1b_tangent (Φ : ℂ → d1b_Flag V) (z : ℂ) : Module.End ℂ (ℂ ⊗[ℚ] V) :=
  (d1b_endCoord V).symm
    (deriv (fun w ↦ (d1b_chartInv Q (Φ z) (d1b_conj (Φ z)) (Φ w) : Fin _ → Fin _ → ℂ)) z)

example (Φ : ℂ → d1b_Flag V) (z : ℂ) : Module.End ℂ (ℂ ⊗[ℚ] V) := d1b_tangent Q Φ z

/-- The squared Griffiths--Schmid length `‖Φ'(z)‖²` of the tangent vector of `Φ` at `z`: the
density of the pulled-back metric `‖Φ'(z)‖² |dz|²`.
Source: Griffiths--Schmid, Acta Math. 123 (1969), §9. -/
def d1b_speedSq (Φ : ℂ → d1b_Flag V) (z : ℂ) : ℝ :=
  d1b_gsNormSq n Q (Φ z) (d1b_tangent Q Φ z)

example (G : d1b_Flag V) (z : ℂ) : ℝ := d1b_speedSq n Q (fun _ ↦ G) z

/-- The speed of a real curve `γ` at `t`, read in the chart centred at `γ t` with model
`𝔫(σ γ t)`, the derivative being taken within `[0, 1]`.
Source: Griffiths--Schmid, Acta Math. 123 (1969), §9; do Carmo, *Riemannian Geometry*, ch. 7
(length of curves). -/
def d1b_curveSpeed (γ : ℝ → d1b_Flag V) (t : ℝ) : ℝ :=
  Real.sqrt (d1b_gsNormSq n Q (γ t) ((d1b_endCoord V).symm
    (derivWithin (fun s ↦ (d1b_chartInv Q (γ t) (d1b_conj (γ t)) (γ s)).1)
      (Icc 0 1) t)))

example (G : d1b_Flag V) (t : ℝ) : ℝ := d1b_curveSpeed n Q (fun _ ↦ G) t

/-- An admissible curve: `γ` maps `[0, 1]` continuously into the period domain, and its chart
coordinates at each `γ t` are `C¹` near `t` within `[0, 1]`.
Source: do Carmo, *Riemannian Geometry*, ch. 7; Griffiths--Schmid, Acta Math. 123 (1969), §9. -/
def d1b_IsAdmissible (f : ℤ → ℕ) (γ : ℝ → d1b_Flag V) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ d1_PeriodDomain n Q f) ∧ ContinuousOn γ (Icc 0 1) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ContDiffWithinAt ℝ 1
      (fun s ↦ (d1b_chartInv Q (γ t) (d1b_conj (γ t)) (γ s)).1) (Icc 0 1) t

example (f : ℤ → ℕ) (γ : ℝ → d1b_Flag V) (h : d1b_IsAdmissible n Q f γ) :
    ContinuousOn γ (Icc 0 1) := h.2.1

/-- The distance on the period domain induced by the Griffiths--Schmid metric: the infimum of
the lengths `∫₀¹ ‖γ'(t)‖ dt` of admissible curves from `G₁` to `G₂`, in `[0, ∞]`.
Source: Griffiths--Schmid, Acta Math. 123 (1969), §9; do Carmo, *Riemannian Geometry*, ch. 7. -/
def d1b_dist (f : ℤ → ℕ) (G₁ G₂ : d1b_Flag V) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → d1b_Flag V) (_ : d1b_IsAdmissible n Q f γ ∧ γ 0 = G₁ ∧ γ 1 = G₂),
    ENNReal.ofReal (∫ t in (0 : ℝ)..1, d1b_curveSpeed n Q γ t)

example (f : ℤ → ℕ) (G : d1b_Flag V) : ℝ≥0∞ := d1b_dist n Q f G G

end Tangent

section WeightOne

/-! ### The weight-one example `ℚ²`

The weight-one filtration `F¹ = ℂ · (e₀ + i e₁)` on `ℚ²` with the symplectic form, its Hodge
numbers, and the constant map to it: the data on which the examples are
instantiated. -/

local notation "W2" => (Fin 2 → ℚ)

/-- The Hodge numbers `f p = dim F^p` of D1's weight-one filtration on `ℚ²`.
Source: Griffiths, Amer. J. Math. 90 (1968), §2; Birkenhake--Lange, *Complex Abelian
Varieties*, §3.1. -/
def d1b_weightOneNumbers : ℤ → ℕ := fun p ↦ finrank ℂ (d1_weightOneFiltration p)

example : d1b_weightOneNumbers 2 = 0 := by
  have h : d1_weightOneFiltration 2 = ⊥ := by simp [d1_weightOneFiltration]
  rw [d1b_weightOneNumbers, h, finrank_bot]

theorem d1b_weightOne_mem :
    (d1_weightOneFiltration : d1b_Flag W2) ∈
      d1_PeriodDomain 1 d1_sympForm d1b_weightOneNumbers :=
  ⟨d1_weightOneFiltration_isPolarized, fun _ ↦ rfl⟩

theorem d1b_sympForm_symm (x y : W2) : d1_sympForm x y = (-1 : ℚ) ^ (1 : ℤ) * d1_sympForm y x :=
  d1_weightOneFiltration_isPolarized.symm x y

/-- A constant family of subspaces is holomorphic on every open set: a basis is a constant
holomorphic frame.
Source: Griffiths--Harris, *Principles of Algebraic Geometry*, ch. 0, §5. -/
theorem d1b_const_isHolomorphicFamilyOn (W : Submodule ℂ (ℂ ⊗[ℚ] V)) {U : Set ℂ}
    (hU : IsOpen U) : d1_IsHolomorphicFamilyOn ℂ (fun _ : ℂ ↦ W) U := by
  intro b₁ hb₁
  let β := Module.finBasis ℂ W
  refine ⟨U, hU, hb₁, subset_rfl, finrank ℂ W, fun i _ ↦ (β i : ℂ ⊗[ℚ] V),
    fun i ↦ contMDiffOn_const, fun b _ ↦ ⟨?_, ?_⟩⟩
  · exact β.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · calc Submodule.span ℂ (Set.range fun i ↦ (β i : ℂ ⊗[ℚ] V))
        = (Submodule.span ℂ (Set.range β)).map W.subtype := by
          rw [Submodule.map_span, ← Set.range_comp]; rfl
      _ = W := by rw [β.span_eq, Submodule.map_top, Submodule.range_subtype]

example : d1_IsHolomorphicFamilyOn ℂ (fun _ : ℂ ↦ (⊤ : Submodule ℂ (ℂ ⊗[ℚ] W2))) Set.univ :=
  d1b_const_isHolomorphicFamilyOn _ isOpen_univ

/-- The constant map to the weight-one filtration is horizontal: `F^{p-1}` is everything for
`p ≤ 1`, and sections of `F^p = 0`, `p ≥ 2`, vanish on open sets.
Source: Griffiths, Publ. Math. IHES 38 (1970), §1. -/
theorem d1b_weightOne_const_isHorizontalOn (U : Set ℂ) :
    d1_IsHorizontalOn ℂ (fun _ : ℂ ↦ (d1_weightOneFiltration : d1b_Flag W2)) U := by
  intro W hW _ p σ _ hσF b hb v
  by_cases hp : p ≤ 1
  · have : d1_weightOneFiltration (p - 1) = ⊤ := by
      simp [d1_weightOneFiltration, show p - 1 ≤ 0 by omega]
    show _ ∈ d1_weightOneFiltration (p - 1)
    rw [this]
    exact Submodule.mem_top
  · have h0 : (d1_coord _ ∘ σ) =ᶠ[𝓝 b] fun _ ↦ 0 := by
      filter_upwards [hW.mem_nhds hb] with b' hb'
      simp [d1_mem_weightOne_le p _ (hσF b' hb') (by omega)]
    have hd : d1_flatDeriv ℂ σ b v = 0 := by
      rw [d1_flatDeriv, h0.mfderiv_eq, mfderiv_const]
      exact map_zero _
    rw [hd]
    exact Submodule.zero_mem _

example : d1_IsHorizontalOn ℂ (fun _ : ℂ ↦ (d1_weightOneFiltration : d1b_Flag W2)) Set.univ :=
  d1b_weightOne_const_isHorizontalOn _

/-- D1's weight-one filtration is a point of Siegel space, step `F¹`.
Source: Griffiths, Amer. J. Math. 90 (1968), §2; Siegel, Amer. J. Math. 65 (1943), §1. -/
theorem d1b_weightOne_isSiegelPoint :
    e1bor_IsSiegelPoint d1_sympForm (d1_weightOneFiltration 1) where
  isCompl := by simpa using d1_weightOneFiltration_isPolarized.hodge.isCompl 1
  isotropic x hx y hy :=
    d1_weightOneFiltration_isPolarized.riemann_first 1 x hx y (by simpa using hy)
  pos x hx h0' := by
    have h := d1_weightOneFiltration_isPolarized.riemann_second 1 0 (by norm_num) x
      (by
        rw [d1hs_hodgePiece_of_eq (by norm_num)]
        refine ⟨hx, ?_⟩
        rw [show d1_weightOneFiltration 0 = ⊤ by simp [d1_weightOneFiltration]]
        exact ⟨sigmaQ _ x, Submodule.mem_top, sigmaQ_involutive _ x⟩) h0'
    simpa [Iexp, e1bor_hq] using h

example : IsCompl (d1_weightOneFiltration 1) ((d1_weightOneFiltration 1).map (sigmaQ W2)) :=
  d1b_weightOne_isSiegelPoint.isCompl

end WeightOne

end HodgeLean.Foundations.Program
