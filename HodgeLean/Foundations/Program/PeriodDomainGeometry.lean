module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryProofs

@[expose] public section

/-!
# Geometry of period domains

Track D1b. This specification records implications from a finite-dimensional rational space
`V`, a weight `n`, a rational form `Q` (nondegenerate and `(-1)^n`-symmetric where a statement
needs it) and Hodge numbers `f`, about the constructions of `PeriodDomainGeometryDefs`. It
claims:

* the compact dual `Ď` is compact, contains D1's period domain `D` as an open subset, and is
  covered by the cells `exp(𝔫_C) · G₀`, which are topological embeddings with holomorphic
  transition maps (the complex-manifold structure of `Ď` and of `D`, stated through its atlas);
* `G_ℝ` (`e1bor_IsRealIsometry`) preserves `D`, acts transitively on it, and has compact
  isotropy;
* D1's holomorphic and horizontal maps are those whose chart coordinates are holomorphic and
  whose tangent vectors lie in `𝔤^{-1,1}`; in weight one every tangent vector is horizontal;
* the Hodge norm and the Griffiths--Schmid metric are positive definite and `G_ℝ`-invariant,
  the Hodge norm agrees with E1's `e1bor_hodgeNorm` in weight one, and E1's Carathéodory
  pseudodistance is bounded by the Griffiths--Schmid distance there;
* the curvature estimate for horizontal holomorphic curves (`Δ log ‖Φ'‖² ≥ c ‖Φ'‖²`), the
  Ahlfors lemma on `ℍ`, and the Ahlfors--Schwarz--Pick bound for horizontal maps `ℍ → D`, both
  infinitesimal and for the induced distance;
* the induced distance is symmetric, satisfies the triangle inequality, separates points, is
  `G_ℝ`-invariant, and controls Hodge norms: `K_{G₂} ≤ exp(C r) K_{G₁}` when `d(G₁, G₂) ≤ r`;
* the fixed-fibre lifted period map lands in the period domain, is holomorphic and horizontal,
  is equivariant for deck translation, and yields the general-weight Borel eigenvalue theorem.

It does not claim a Mathlib `ChartedSpace` or `IsManifold` instance on `Ď` or `D`, a pointwise
Chern curvature tensor, the holomorphy of the `G_ℝ` action, equality of the distance with E1's
Carathéodory pseudodistance in weight one, the general-weight monodromy theorem (Track E2),
or any statement about non-horizontal maps beyond the hypotheses
that exclude them.
-/

noncomputable section

open Module Set Topology Laplacian
open scoped TensorProduct ComplexConjugate ENNReal UpperHalfPlane

namespace HodgeLean.Foundations.Program

open HodgeBlocks

/-! ### The fixed-fibre period map of a variation -/

/-- The fixed-fibre lifted period map takes values in the period domain.
Source: Griffiths, Publ. Math. IHES 38 (1970), §1; Schmid, Invent. Math. 22 (1973), §4. -/
theorem d1b_vhsPeriodMap_mem (V : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ)
    {z : ℂ} (hz : 0 < z.im) :
    d1b_vhsPeriodMap V z₀ z ∈ d1_PeriodDomain V.weight (V.Q (e1_cover z₀))
      (d1_hodgeNumbers V (e1_cover z₀)) :=
  d1b_vhsPeriodMap_mem_aux V z₀ hz

example (z₀ z : ℍ) :
    d1b_vhsPeriodMap e1_constEllipticVHS z₀ z ∈
      d1_PeriodDomain e1_constEllipticVHS.weight
        (e1_constEllipticVHS.Q (e1_cover z₀))
        (d1_hodgeNumbers e1_constEllipticVHS (e1_cover z₀)) :=
  d1b_vhsPeriodMap_mem e1_constEllipticVHS z₀ z.im_pos

/-- Every filtration step of the fixed-fibre lifted period map is holomorphic.
Source: Griffiths, Publ. Math. IHES 38 (1970), §1; Schmid, Invent. Math. 22 (1973), §4. -/
theorem d1b_vhsPeriodMap_holomorphic (V : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ)
    (p : ℤ) : d1_IsHolomorphicFamilyOn ℂ (fun z ↦ d1b_vhsPeriodMap V z₀ z p)
      {z | 0 < z.im} :=
  d1b_vhsPeriodMap_holomorphic_aux V z₀ p

example (z₀ : ℍ) (p : ℤ) :
    d1_IsHolomorphicFamilyOn ℂ
      (fun z ↦ d1b_vhsPeriodMap e1_constEllipticVHS z₀ z p) {z | 0 < z.im} :=
  d1b_vhsPeriodMap_holomorphic e1_constEllipticVHS z₀ p

/-- The fixed-fibre lifted period map is horizontal.
Source: Griffiths, Publ. Math. IHES 38 (1970), §7; Schmid, Invent. Math. 22 (1973), §4. -/
theorem d1b_vhsPeriodMap_horizontal (V : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ) :
    d1_IsHorizontalOn ℂ (d1b_vhsPeriodMap V z₀) {z | 0 < z.im} :=
  d1b_vhsPeriodMap_horizontal_aux V z₀

example (z₀ : ℍ) :
    d1_IsHorizontalOn ℂ (d1b_vhsPeriodMap e1_constEllipticVHS z₀) {z | 0 < z.im} :=
  d1b_vhsPeriodMap_horizontal e1_constEllipticVHS z₀

/-- The fixed-fibre lifted period map intertwines deck translation with inverse monodromy.
Source: Schmid, Invent. Math. 22 (1973), §4; Griffiths, Bull. AMS 76 (1970), §10. -/
theorem d1b_vhsPeriodMap_vadd (V : d1_PolarizedVHS ℂ e1_punctured) (z₀ z : ℍ) :
    d1b_vhsPeriodMap V z₀ ((1 : ℝ) +ᵥ z) =
      d1b_act (LinearEquiv.baseChange ℚ ℂ _ _ (e1_monodromy V z₀).symm)
        (d1b_vhsPeriodMap V z₀ z) :=
  d1b_vhsPeriodMap_vadd_aux V z₀ z

example (z₀ z : ℍ) :
    d1b_vhsPeriodMap e1_constEllipticVHS z₀ ((1 : ℝ) +ᵥ z) =
      d1b_act (LinearEquiv.baseChange ℚ ℂ _ _ (e1_monodromy e1_constEllipticVHS z₀).symm)
        (d1b_vhsPeriodMap e1_constEllipticVHS z₀ z) :=
  d1b_vhsPeriodMap_vadd e1_constEllipticVHS z₀ z

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
variable (n : ℤ) (Q : LinearMap.BilinForm ℚ V) (f : ℤ → ℕ)

local notation "W2" => (Fin 2 → ℚ)
local notation "G1" => (d1_weightOneFiltration : d1b_Flag W2)

/-! ### The compact dual and its charts -/

/-- The period domain lies in the compact dual: the first Hodge--Riemann relation and the
dimension count `f^p + f^{n-p+1} = dim` give `F^{n-p+1} = (F^p)^⊥`.
Source: Griffiths, *Periods of integrals on algebraic manifolds I*, Amer. J. Math. 90 (1968),
§3; Carlson--Müller-Stach--Peters, *Period Mappings and Period Domains* (2017), §4.3. -/
theorem d1b_periodDomain_subset_compactDual :
    (d1_PeriodDomain n Q f : Set (d1b_Flag V)) ⊆ d1b_CompactDual n Q f :=
  d1b_periodDomain_subset_compactDual_aux n Q f

example : G1 ∈ d1b_CompactDual 1 d1_sympForm d1b_weightOneNumbers :=
  d1b_periodDomain_subset_compactDual 1 d1_sympForm d1b_weightOneNumbers d1b_weightOne_mem

/-- The compact dual is compact.
Source: Griffiths, Amer. J. Math. 90 (1968), §3 (`Ď` is a projective variety); Griffiths--Harris,
*Principles of Algebraic Geometry*, ch. 1, §5 (Grassmannians are compact). -/
theorem d1b_isCompact_compactDual : IsCompact (d1b_CompactDual n Q f) :=
  d1b_isCompact_compactDual_aux n Q f

example : IsCompact (d1b_CompactDual 1 d1_sympForm d1b_weightOneNumbers) :=
  d1b_isCompact_compactDual 1 d1_sympForm d1b_weightOneNumbers

/-- The period domain is open in the compact dual.
Source: Griffiths, Amer. J. Math. 90 (1968), §3; Carlson--Müller-Stach--Peters, §4.3. -/
theorem d1b_isOpen_periodDomain :
    IsOpen {G : d1b_CompactDual n Q f | (G : d1b_Flag V) ∈ d1_PeriodDomain n Q f} :=
  d1b_isOpen_periodDomain_aux n Q f

example : IsOpen {G : d1b_CompactDual 1 d1_sympForm d1b_weightOneNumbers |
    (G : d1b_Flag W2) ∈ d1_PeriodDomain 1 d1_sympForm d1b_weightOneNumbers} :=
  d1b_isOpen_periodDomain 1 d1_sympForm d1b_weightOneNumbers

/-- For `G ∈ D` the conjugate flag lies in `Ď` and is opposite to `G`: the centre of the chart
of `D` at `G`.
Source: Griffiths, Amer. J. Math. 90 (1968), §§2--3; Carlson--Müller-Stach--Peters, §4.3. -/
theorem d1b_conj_mem {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f) :
    d1b_conj G ∈ d1b_CompactDual n Q f ∧ d1b_IsOpposite n G (d1b_conj G) :=
  d1b_conj_mem_aux n Q f hG

example : d1b_IsOpposite 1 G1 (d1b_conj G1) :=
  (d1b_conj_mem 1 d1_sympForm d1b_weightOneNumbers d1b_weightOne_mem).2

/-- Every isotropic flag has an opposite one in `Ď`: so the cells cover `Ď`.
Source: Borel--Tits, *Groupes réductifs*, Publ. Math. IHES 27 (1965), §4; Witt, J. Reine Angew.
Math. 176 (1937) (extension of isometries). -/
theorem d1b_exists_opposite (hQ : Q.Nondegenerate) (hs : ∀ x y, Q x y = (-1 : ℚ) ^ n * Q y x)
    {G : d1b_Flag V} (hG : G ∈ d1b_CompactDual n Q f) :
    ∃ C ∈ d1b_CompactDual n Q f, d1b_IsOpposite n G C :=
  d1b_exists_opposite_aux n Q f hQ hs hG

example : ∃ C ∈ d1b_CompactDual 1 d1_sympForm d1b_weightOneNumbers, d1b_IsOpposite 1 G1 C :=
  d1b_exists_opposite 1 d1_sympForm d1b_weightOneNumbers d1_sympForm_nondegenerate
    d1b_sympForm_symm
    (d1b_periodDomain_subset_compactDual 1 d1_sympForm d1b_weightOneNumbers d1b_weightOne_mem)

/-- The cell map lands in `Ď`: `exp(Y)` is a `Q_ℂ`-isometry for `Y ∈ 𝔫_C`.
Source: Carlson--Müller-Stach--Peters, §4.3; Humphreys, *Introduction to Lie Algebras and
Representation Theory*, §2.3 (exponentials of nilpotent elements). -/
theorem d1b_cell_mem {G₀ C : d1b_Flag V} (h₀ : G₀ ∈ d1b_CompactDual n Q f)
    (hC : C ∈ d1b_CompactDual n Q f) (Y : d1b_nilCoord Q C) :
    d1b_cell G₀ (Y : _) ∈ d1b_CompactDual n Q f :=
  d1b_cell_mem_aux n Q f h₀ hC Y

example : d1b_cell G1 ((0 : d1b_nilCoord d1_sympForm (d1b_conj G1)) : _) ∈
    d1b_CompactDual 1 d1_sympForm d1b_weightOneNumbers :=
  d1b_cell_mem 1 d1_sympForm d1b_weightOneNumbers
    (d1b_periodDomain_subset_compactDual 1 d1_sympForm d1b_weightOneNumbers d1b_weightOne_mem)
    (d1b_conj_mem 1 d1_sympForm d1b_weightOneNumbers d1b_weightOne_mem).1 0

/-- The cell map is a topological embedding of the chart model.
Source: Borel--Tits, Publ. Math. IHES 27 (1965), §4 (the big cell `N_C · G₀`); Carlson--
Müller-Stach--Peters, §4.3. -/
theorem d1b_isEmbedding_cell (hQ : Q.Nondegenerate)
    (hs : ∀ x y, Q x y = (-1 : ℚ) ^ n * Q y x) {G₀ C : d1b_Flag V}
    (h₀ : G₀ ∈ d1b_CompactDual n Q f) (hC : C ∈ d1b_CompactDual n Q f)
    (ho : d1b_IsOpposite n G₀ C) :
    IsEmbedding (fun Y : d1b_nilCoord Q C ↦ d1b_cell G₀ (Y : _)) :=
  d1b_isEmbedding_cell_aux n Q f hQ hs h₀ hC ho

example : IsEmbedding (fun Y : d1b_nilCoord d1_sympForm (d1b_conj G1) ↦ d1b_cell G1 (Y : _)) :=
  d1b_isEmbedding_cell 1 d1_sympForm d1b_weightOneNumbers d1_sympForm_nondegenerate
    d1b_sympForm_symm
    (d1b_periodDomain_subset_compactDual 1 d1_sympForm d1b_weightOneNumbers d1b_weightOne_mem)
    (d1b_conj_mem 1 d1_sympForm d1b_weightOneNumbers d1b_weightOne_mem).1
    (d1b_conj_mem 1 d1_sympForm d1b_weightOneNumbers d1b_weightOne_mem).2

/-- The image of the cell map is the set of flags of `Ď` opposite to `C`.
Source: Borel--Tits, Publ. Math. IHES 27 (1965), §4; Carlson--Müller-Stach--Peters, §4.3. -/
theorem d1b_range_cell (hQ : Q.Nondegenerate)
    (hs : ∀ x y, Q x y = (-1 : ℚ) ^ n * Q y x) {G₀ C : d1b_Flag V}
    (h₀ : G₀ ∈ d1b_CompactDual n Q f) (hC : C ∈ d1b_CompactDual n Q f)
    (ho : d1b_IsOpposite n G₀ C) :
    range (fun Y : d1b_nilCoord Q C ↦ d1b_cell G₀ (Y : _)) =
      {G | G ∈ d1b_CompactDual n Q f ∧ d1b_IsOpposite n G C} :=
  d1b_range_cell_aux n Q f hQ hs h₀ hC ho

example : range (fun Y : d1b_nilCoord d1_sympForm (d1b_conj G1) ↦ d1b_cell G1 (Y : _)) =
    {G | G ∈ d1b_CompactDual 1 d1_sympForm d1b_weightOneNumbers ∧
      d1b_IsOpposite 1 G (d1b_conj G1)} :=
  d1b_range_cell 1 d1_sympForm d1b_weightOneNumbers d1_sympForm_nondegenerate
    d1b_sympForm_symm
    (d1b_periodDomain_subset_compactDual 1 d1_sympForm d1b_weightOneNumbers d1b_weightOne_mem)
    (d1b_conj_mem 1 d1_sympForm d1b_weightOneNumbers d1b_weightOne_mem).1
    (d1b_conj_mem 1 d1_sympForm d1b_weightOneNumbers d1b_weightOne_mem).2

/-- Being opposite to a fixed flag is an open condition on `Ď`.
Source: Griffiths--Harris, *Principles of Algebraic Geometry*, ch. 1, §5 (Schubert cells);
Borel--Tits, Publ. Math. IHES 27 (1965), §4. -/
theorem d1b_isOpen_opposite (C : d1b_Flag V) :
    IsOpen {G : d1b_CompactDual n Q f | d1b_IsOpposite n (G : d1b_Flag V) C} :=
  d1b_isOpen_opposite_aux n Q f C

example : IsOpen {G : d1b_CompactDual 1 d1_sympForm d1b_weightOneNumbers |
    d1b_IsOpposite 1 (G : d1b_Flag W2) (d1b_conj G1)} :=
  d1b_isOpen_opposite 1 d1_sympForm d1b_weightOneNumbers _

/-- The transition maps between cells are holomorphic.
Source: Borel--Tits, Publ. Math. IHES 27 (1965), §4; Carlson--Müller-Stach--Peters, §4.3
(`Ď = G_ℂ / P` is a complex manifold). -/
theorem d1b_analyticOnNhd_transition (hQ : Q.Nondegenerate)
    (hs : ∀ x y, Q x y = (-1 : ℚ) ^ n * Q y x) {G₀ C G₁ C₁ : d1b_Flag V}
    (h₀ : G₀ ∈ d1b_CompactDual n Q f) (hC : C ∈ d1b_CompactDual n Q f)
    (h₁ : G₁ ∈ d1b_CompactDual n Q f) (hC₁ : C₁ ∈ d1b_CompactDual n Q f)
    (ho : d1b_IsOpposite n G₀ C) (ho₁ : d1b_IsOpposite n G₁ C₁) :
    AnalyticOnNhd ℂ (fun Y : d1b_nilCoord Q C ↦ d1b_chartInv Q G₁ C₁ (d1b_cell G₀ (Y : _)))
      {Y | d1b_IsOpposite n (d1b_cell G₀ (Y : _)) C₁} :=
  d1b_analyticOnNhd_transition_aux n Q f hQ hs h₀ hC h₁ hC₁ ho ho₁

example : AnalyticOnNhd ℂ (fun Y : d1b_nilCoord d1_sympForm (d1b_conj G1) ↦
    d1b_chartInv d1_sympForm G1 (d1b_conj G1) (d1b_cell G1 (Y : _)))
      {Y | d1b_IsOpposite 1 (d1b_cell G1 (Y : _)) (d1b_conj G1)} :=
  have h₀ := d1b_periodDomain_subset_compactDual 1 d1_sympForm d1b_weightOneNumbers
    d1b_weightOne_mem
  have hc := d1b_conj_mem 1 d1_sympForm d1b_weightOneNumbers d1b_weightOne_mem
  d1b_analyticOnNhd_transition 1 d1_sympForm d1b_weightOneNumbers d1_sympForm_nondegenerate
    d1b_sympForm_symm h₀ hc.1 h₀ hc.1 hc.2 hc.2

/-! ### The action of `G_ℝ` -/

/-- Real isometries of `(V_ℝ, Q)` preserve the period domain.
Source: Griffiths, Amer. J. Math. 90 (1968), §3; Carlson--Müller-Stach--Peters, §4.3. -/
theorem d1b_act_mem {g : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V)} (hg : e1bor_IsRealIsometry Q g)
    {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f) :
    d1b_act g G ∈ d1_PeriodDomain n Q f :=
  d1b_act_mem_aux n Q f hg hG

example : d1b_act (LinearEquiv.refl ℂ _) G1 ∈
    d1_PeriodDomain 1 d1_sympForm d1b_weightOneNumbers :=
  d1b_act_mem 1 d1_sympForm d1b_weightOneNumbers (d1b_refl_isRealIsometry _) d1b_weightOne_mem

/-- `G_ℝ` acts transitively on the period domain.
Source: Griffiths, Amer. J. Math. 90 (1968), §3 (`D = G_ℝ / V`); Carlson--Müller-Stach--Peters,
§4.3. -/
theorem d1b_act_transitive {G₁ G₂ : d1b_Flag V} (h₁ : G₁ ∈ d1_PeriodDomain n Q f)
    (h₂ : G₂ ∈ d1_PeriodDomain n Q f) :
    ∃ g : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V), e1bor_IsRealIsometry Q g ∧ d1b_act g G₁ = G₂ :=
  d1b_act_transitive_aux n Q f h₁ h₂

example : ∃ g : (ℂ ⊗[ℚ] W2) ≃ₗ[ℂ] (ℂ ⊗[ℚ] W2), e1bor_IsRealIsometry d1_sympForm g ∧
    d1b_act g G1 = G1 :=
  d1b_act_transitive 1 d1_sympForm d1b_weightOneNumbers d1b_weightOne_mem d1b_weightOne_mem

/-- The isotropy group of a point of `D` in `G_ℝ` is compact: it preserves the Hodge inner
product.
Source: Griffiths, Amer. J. Math. 90 (1968), §3; Griffiths--Schmid, *Locally homogeneous complex
manifolds*, Acta Math. 123 (1969), §3. -/
theorem d1b_isCompact_stabilizer {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f) :
    IsCompact ((fun g : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V) ↦ d1b_endCoord V g.toLinearMap) ''
      {g | e1bor_IsRealIsometry Q g ∧ d1b_act g G = G}) :=
  d1b_isCompact_stabilizer_aux n Q f hG

example : IsCompact ((fun g : (ℂ ⊗[ℚ] W2) ≃ₗ[ℂ] (ℂ ⊗[ℚ] W2) ↦ d1b_endCoord W2 g.toLinearMap) ''
    {g | e1bor_IsRealIsometry d1_sympForm g ∧ d1b_act g G1 = G1}) :=
  d1b_isCompact_stabilizer 1 d1_sympForm d1b_weightOneNumbers d1b_weightOne_mem

/-! ### Holomorphic and horizontal maps -/

/-- A continuous map into `D` is a holomorphic family in D1's sense exactly when, at every
point, its coordinates in the chart centred there are complex differentiable.
Source: Griffiths, *Periods of integrals on algebraic manifolds III*, Publ. Math. IHES 38 (1970),
§1; Huybrechts, *Complex Geometry*, §2.2. -/
theorem d1b_holomorphic_iff_chart (Φ : ℂ → d1b_Flag V) {U : Set ℂ} (hU : IsOpen U)
    (hc : ContinuousOn Φ U) (hD : ∀ z ∈ U, Φ z ∈ d1_PeriodDomain n Q f) :
    (∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U) ↔
      ∀ z₀ ∈ U, DifferentiableAt ℂ
        (fun z ↦ (d1b_chartInv Q (Φ z₀) (d1b_conj (Φ z₀)) (Φ z)).1) z₀ :=
  d1b_holomorphic_iff_chart_aux n Q f Φ hU hc hD

example : ∀ z₀ ∈ (univ : Set ℂ), DifferentiableAt ℂ
    (fun _ : ℂ ↦ (d1b_chartInv d1_sympForm G1 (d1b_conj G1) G1).1) z₀ :=
  (d1b_holomorphic_iff_chart 1 d1_sympForm d1b_weightOneNumbers (fun _ ↦ G1) isOpen_univ
    continuousOn_const fun _ _ ↦ d1b_weightOne_mem).mp
      fun _ ↦ d1b_const_isHolomorphicFamilyOn _ isOpen_univ

/-- A holomorphic map into `D` is horizontal in D1's sense exactly when its tangent vectors lie
in the horizontal space `𝔤^{-1,1}`.
Source: Griffiths, Publ. Math. IHES 38 (1970), §1; Griffiths--Schmid, Acta Math. 123 (1969),
§8; Carlson--Müller-Stach--Peters, §13.1. -/
theorem d1b_horizontal_iff_tangent (Φ : ℂ → d1b_Flag V) {U : Set ℂ} (hU : IsOpen U)
    (hΦ : ∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U)
    (hD : ∀ z ∈ U, Φ z ∈ d1_PeriodDomain n Q f) :
    d1_IsHorizontalOn ℂ (Φ : ℂ → ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) U ↔
      ∀ z ∈ U, d1b_tangent Q Φ z ∈ d1b_horizontal Q (Φ z) (d1b_conj (Φ z)) :=
  d1b_horizontal_iff_tangent_aux n Q f Φ hU hΦ hD

example : ∀ z ∈ (univ : Set ℂ), d1b_tangent d1_sympForm (fun _ ↦ G1) z ∈
    d1b_horizontal d1_sympForm G1 (d1b_conj G1) :=
  (d1b_horizontal_iff_tangent 1 d1_sympForm d1b_weightOneNumbers (fun _ ↦ G1) isOpen_univ
    (fun _ ↦ d1b_const_isHolomorphicFamilyOn _ isOpen_univ)
    fun _ _ ↦ d1b_weightOne_mem).mp (d1b_weightOne_const_isHorizontalOn _)

/-- In weight one with Hodge numbers in `[0, 1]` (Siegel space) every tangent direction is
horizontal.
Source: Griffiths, Publ. Math. IHES 38 (1970), §1; Carlson--Müller-Stach--Peters, §13.1. -/
theorem d1b_horizontal_weightOne {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain 1 Q f)
    (h0 : G 0 = ⊤) (h2 : G 2 = ⊥) :
    d1b_horizontal Q G (d1b_conj G) = d1b_nil Q (d1b_conj G) :=
  d1b_horizontal_weightOne_aux Q f hG h0 h2

example : d1b_horizontal d1_sympForm G1 (d1b_conj G1) = d1b_nil d1_sympForm (d1b_conj G1) :=
  d1b_horizontal_weightOne d1_sympForm d1b_weightOneNumbers d1b_weightOne_mem
    (by simp [d1_weightOneFiltration]) (by simp [d1_weightOneFiltration])

/-! ### The Hodge norm and the Griffiths--Schmid metric -/

/-- The Hodge norm is positive definite on `D`: the second Hodge--Riemann relation.
Source: Griffiths, Amer. J. Math. 90 (1968), §2; Schmid, Invent. Math. 22 (1973), §1. -/
theorem d1b_hodgeNormSq_pos {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    {x : ℂ ⊗[ℚ] V} (hx : x ≠ 0) : 0 < d1b_hodgeNormSq n Q G x :=
  d1b_hodgeNormSq_pos_aux n Q f hG hx

example : 0 < d1b_hodgeNormSq 1 d1_sympForm G1 d1_hodgeVector :=
  d1b_hodgeNormSq_pos 1 d1_sympForm d1b_weightOneNumbers d1b_weightOne_mem
    d1_hodgeVector_ne_zero

/-- In weight one the Hodge norm is E1's Siegel-space Hodge norm `K_F(x) = h(x¹) - h(x⁰)`.
Source: Griffiths, Amer. J. Math. 90 (1968), §2; Birkenhake--Lange, *Complex Abelian
Varieties*, §4.2. -/
theorem d1b_hodgeNormSq_weightOne {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain 1 Q f)
    (h0 : G 0 = ⊤) (h2 : G 2 = ⊥) (hS : e1bor_IsSiegelPoint Q (G 1)) (x : ℂ ⊗[ℚ] V) :
    d1b_hodgeNormSq 1 Q G x = e1bor_hodgeNorm hS x :=
  d1b_hodgeNormSq_weightOne_aux Q f hG h0 h2 hS x

example (x : ℂ ⊗[ℚ] W2) :
    d1b_hodgeNormSq 1 d1_sympForm G1 x = e1bor_hodgeNorm d1b_weightOne_isSiegelPoint x :=
  d1b_hodgeNormSq_weightOne d1_sympForm d1b_weightOneNumbers d1b_weightOne_mem
    (by simp [d1_weightOneFiltration]) (by simp [d1_weightOneFiltration])
    d1b_weightOne_isSiegelPoint x

/-- In weight one, the Siegel-space Carathéodory pseudodistance is bounded by twice the
Griffiths--Schmid distance; the factor `2` is the ratio of the Poincaré-normalized invariant metric
to the Griffiths--Schmid metric in weight one.
Source: Kobayashi, *Hyperbolic Complex Spaces* (1998), §4.1; Griffiths--Schmid,
Acta Math. 123 (1969), §3. -/
theorem d1b_caraDist_le_dist {G₁ G₂ : d1b_Flag V} (hQ : ∀ x y, Q x y = -Q y x)
    (h₁ : G₁ ∈ d1_PeriodDomain 1 Q f) (h₂ : G₂ ∈ d1_PeriodDomain 1 Q f)
    (hS₁ : e1bor_IsSiegelPoint Q (G₁ 1)) (hS₂ : e1bor_IsSiegelPoint Q (G₂ 1)) :
    e1bor_caraDist hQ hS₁ hS₂ ≤ 2 * d1b_dist 1 Q f G₁ G₂ :=
  d1b_caraDist_le_dist_aux Q f hQ h₁ h₂ hS₁ hS₂

example :
    e1bor_caraDist (by intro x y; simpa using d1b_sympForm_symm x y)
        d1b_weightOne_isSiegelPoint
        d1b_weightOne_isSiegelPoint ≤
      2 * d1b_dist 1 d1_sympForm d1b_weightOneNumbers G1 G1 :=
  d1b_caraDist_le_dist d1_sympForm d1b_weightOneNumbers
    (by intro x y; simpa using d1b_sympForm_symm x y)
    d1b_weightOne_mem d1b_weightOne_mem d1b_weightOne_isSiegelPoint
    d1b_weightOne_isSiegelPoint

/-- The Hodge norm is `G_ℝ`-invariant: `K_{gG}(g x) = K_G(x)`.
Source: Griffiths, Amer. J. Math. 90 (1968), §3; Schmid, Invent. Math. 22 (1973), §1. -/
theorem d1b_hodgeNormSq_act {g : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V)}
    (hg : e1bor_IsRealIsometry Q g) {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    (x : ℂ ⊗[ℚ] V) : d1b_hodgeNormSq n Q (d1b_act g G) (g x) = d1b_hodgeNormSq n Q G x :=
  d1b_hodgeNormSq_act_aux n Q f hg hG x

example (x : ℂ ⊗[ℚ] W2) :
    d1b_hodgeNormSq 1 d1_sympForm (d1b_act (LinearEquiv.refl ℂ _) G1)
      (LinearEquiv.refl ℂ _ x) = d1b_hodgeNormSq 1 d1_sympForm G1 x :=
  d1b_hodgeNormSq_act 1 d1_sympForm d1b_weightOneNumbers (d1b_refl_isRealIsometry _)
    d1b_weightOne_mem x

/-- The Griffiths--Schmid metric `tr(X^† X)` is positive definite.
Source: Griffiths--Schmid, Acta Math. 123 (1969), §3; Horn--Johnson, *Matrix Analysis*, ch. 5
(the Frobenius norm). -/
theorem d1b_gsNormSq_pos {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    {X : Module.End ℂ (ℂ ⊗[ℚ] V)} (hX : X ≠ 0) : 0 < d1b_gsNormSq n Q G X :=
  d1b_gsNormSq_pos_aux n Q f hG hX

example : 0 < d1b_gsNormSq 1 d1_sympForm G1 1 :=
  d1b_gsNormSq_pos 1 d1_sympForm d1b_weightOneNumbers d1b_weightOne_mem fun h ↦
    d1_hodgeVector_ne_zero (by simpa using LinearMap.congr_fun h d1_hodgeVector)

/-- The Griffiths--Schmid metric is `G_ℝ`-invariant: `‖g X g⁻¹‖_{gG} = ‖X‖_G`.
Source: Griffiths--Schmid, Acta Math. 123 (1969), §3; Carlson--Müller-Stach--Peters, §13.1. -/
theorem d1b_gsNormSq_act {g : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V)}
    (hg : e1bor_IsRealIsometry Q g) {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    (X : Module.End ℂ (ℂ ⊗[ℚ] V)) :
    d1b_gsNormSq n Q (d1b_act g G) (g.conj X) = d1b_gsNormSq n Q G X :=
  d1b_gsNormSq_act_aux n Q f hg hG X

example (X : Module.End ℂ (ℂ ⊗[ℚ] W2)) :
    d1b_gsNormSq 1 d1_sympForm (d1b_act (LinearEquiv.refl ℂ _) G1)
      ((LinearEquiv.refl ℂ _).conj X) = d1b_gsNormSq 1 d1_sympForm G1 X :=
  d1b_gsNormSq_act 1 d1_sympForm d1b_weightOneNumbers (d1b_refl_isRealIsometry _)
    d1b_weightOne_mem X

/-! ### Curvature -/

/-- The pulled-back metric density `‖Φ'‖²` of a holomorphic map into `D` is `C²`.
Source: Griffiths--Schmid, Acta Math. 123 (1969), §9 (the metric is real analytic). -/
theorem d1b_speedSq_contDiffOn (Φ : ℂ → d1b_Flag V) {U : Set ℂ} (hU : IsOpen U)
    (hΦ : ∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U)
    (hD : ∀ z ∈ U, Φ z ∈ d1_PeriodDomain n Q f) :
    ContDiffOn ℝ 2 (d1b_speedSq n Q Φ) U :=
  d1b_speedSq_contDiffOn_aux n Q f Φ hU hΦ hD

example : ContDiffOn ℝ 2 (d1b_speedSq 1 d1_sympForm (fun _ ↦ G1)) univ :=
  d1b_speedSq_contDiffOn 1 d1_sympForm d1b_weightOneNumbers _ isOpen_univ
    (fun _ ↦ d1b_const_isHolomorphicFamilyOn _ isOpen_univ) fun _ _ ↦ d1b_weightOne_mem

/-- **The curvature estimate.** Holomorphic sectional curvature of `D` in horizontal directions is
bounded above by a negative constant; for a horizontal holomorphic curve the pulled-back metric
`λ |dz|²`, `λ = ‖Φ'‖²`, has Gaussian curvature `-Δ log λ / (2 λ) ≤ -c / 2`.
Source: Griffiths--Schmid, Acta Math. 123 (1969), §9 (curvature in horizontal directions);
Griffiths, Publ. Math. IHES 38 (1970), §§9--10; Carlson--Müller-Stach--Peters, ch. 13. -/
theorem d1b_curvature_horizontal :
    ∃ c : ℝ, 0 < c ∧ ∀ (Φ : ℂ → d1b_Flag V) (U : Set ℂ), IsOpen U →
      (∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U) →
      d1_IsHorizontalOn ℂ (Φ : ℂ → ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) U →
      (∀ z ∈ U, Φ z ∈ d1_PeriodDomain n Q f) →
      ∀ z ∈ U, 0 < d1b_speedSq n Q Φ z →
        c * d1b_speedSq n Q Φ z ≤ Δ (fun w ↦ Real.log (d1b_speedSq n Q Φ w)) z :=
  d1b_curvature_horizontal_aux n Q f

example : ∃ c : ℝ, 0 < c ∧ ∀ (Φ : ℂ → d1b_Flag W2) (U : Set ℂ), IsOpen U →
    (∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U) →
    d1_IsHorizontalOn ℂ (Φ : ℂ → ℤ → Submodule ℂ (ℂ ⊗[ℚ] W2)) U →
    (∀ z ∈ U, Φ z ∈ d1_PeriodDomain 1 d1_sympForm d1b_weightOneNumbers) →
    ∀ z ∈ U, 0 < d1b_speedSq 1 d1_sympForm Φ z →
      c * d1b_speedSq 1 d1_sympForm Φ z ≤
        Δ (fun w ↦ Real.log (d1b_speedSq 1 d1_sympForm Φ w)) z :=
  d1b_curvature_horizontal 1 d1_sympForm d1b_weightOneNumbers

/-! ### Ahlfors--Schwarz--Pick -/

omit [Module.Finite ℚ V] in
/-- **The Ahlfors lemma** on `ℍ`: a `C²` pseudometric `λ |dz|²` whose curvature is at most
`-c / 2` where `λ > 0` is bounded by the metric `2 / (c y²)` of constant curvature `-c / 2`.
Source: Ahlfors, *An extension of Schwarz's lemma*, Trans. AMS 43 (1938), Theorem A; Kobayashi,
*Hyperbolic Complex Spaces* (1998), ch. 2. -/
theorem d1b_ahlfors_lemma {c : ℝ} (hc : 0 < c) (lam : ℂ → ℝ)
    (hreg : ContDiffOn ℝ 2 lam {z | 0 < z.im}) (hnn : ∀ z : ℂ, 0 < z.im → 0 ≤ lam z)
    (hcurv : ∀ z : ℂ, 0 < z.im → 0 < lam z → c * lam z ≤ Δ (fun w ↦ Real.log (lam w)) z) :
    ∀ z : ℂ, 0 < z.im → lam z ≤ 2 / (c * z.im ^ 2) :=
  d1b_ahlfors_lemma_aux hc lam hreg hnn hcurv

example (z : ℂ) (hz : 0 < z.im) : (0 : ℝ) ≤ 2 / (1 * z.im ^ 2) :=
  d1b_ahlfors_lemma one_pos (fun _ ↦ 0) contDiffOn_const (fun _ _ ↦ le_rfl)
    (fun _ _ h ↦ absurd h (lt_irrefl _)) z hz

/-- **Ahlfors--Schwarz--Pick for horizontal maps**, infinitesimal form: a horizontal holomorphic
map `ℍ → D` satisfies `‖Φ'(z)‖² ≤ A / (Im z)²`.
Source: Griffiths--Schmid, Acta Math. 123 (1969), §9 (the distance-decreasing property);
Ahlfors, Trans. AMS 43 (1938); Schmid, Invent. Math. 22 (1973), §4. -/
theorem d1b_speedSq_le_horizontal :
    ∃ A : ℝ, 0 < A ∧ ∀ Φ : ℂ → d1b_Flag V,
      (∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) {z | 0 < z.im}) →
      d1_IsHorizontalOn ℂ (Φ : ℂ → ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) {z | 0 < z.im} →
      (∀ z : ℂ, 0 < z.im → Φ z ∈ d1_PeriodDomain n Q f) →
      ∀ z : ℂ, 0 < z.im → d1b_speedSq n Q Φ z ≤ A / z.im ^ 2 :=
  d1b_speedSq_le_horizontal_aux n Q f

example : ∃ A : ℝ, 0 < A ∧ ∀ Φ : ℂ → d1b_Flag W2,
    (∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) {z | 0 < z.im}) →
    d1_IsHorizontalOn ℂ (Φ : ℂ → ℤ → Submodule ℂ (ℂ ⊗[ℚ] W2)) {z | 0 < z.im} →
    (∀ z : ℂ, 0 < z.im → Φ z ∈ d1_PeriodDomain 1 d1_sympForm d1b_weightOneNumbers) →
    ∀ z : ℂ, 0 < z.im → d1b_speedSq 1 d1_sympForm Φ z ≤ A / z.im ^ 2 :=
  d1b_speedSq_le_horizontal 1 d1_sympForm d1b_weightOneNumbers

/-! ### The induced distance -/

/-- The distance is symmetric: reverse the curve.
Source: do Carmo, *Riemannian Geometry*, ch. 7. -/
theorem d1b_dist_comm (G₁ G₂ : d1b_Flag V) : d1b_dist n Q f G₁ G₂ = d1b_dist n Q f G₂ G₁ :=
  d1b_dist_comm_aux n Q f G₁ G₂

example : d1b_dist 1 d1_sympForm d1b_weightOneNumbers G1 (d1b_conj G1) =
    d1b_dist 1 d1_sympForm d1b_weightOneNumbers (d1b_conj G1) G1 :=
  d1b_dist_comm 1 d1_sympForm d1b_weightOneNumbers _ _

/-- The triangle inequality: concatenate curves reparametrised to be stationary at the ends.
Source: do Carmo, *Riemannian Geometry*, ch. 7. -/
theorem d1b_dist_triangle (G₁ G₂ G₃ : d1b_Flag V) :
    d1b_dist n Q f G₁ G₃ ≤ d1b_dist n Q f G₁ G₂ + d1b_dist n Q f G₂ G₃ :=
  d1b_dist_triangle_aux n Q f G₁ G₂ G₃

example : d1b_dist 1 d1_sympForm d1b_weightOneNumbers G1 G1 ≤
    d1b_dist 1 d1_sympForm d1b_weightOneNumbers G1 G1 +
      d1b_dist 1 d1_sympForm d1b_weightOneNumbers G1 G1 :=
  d1b_dist_triangle 1 d1_sympForm d1b_weightOneNumbers _ _ _

/-- The distance separates points.
Source: do Carmo, *Riemannian Geometry*, ch. 7. -/
theorem d1b_dist_pos {G₁ G₂ : d1b_Flag V} (h : G₁ ≠ G₂) : 0 < d1b_dist n Q f G₁ G₂ :=
  d1b_dist_pos_aux n Q f h

example (G : d1b_Flag W2) (h : G1 ≠ G) : 0 < d1b_dist 1 d1_sympForm d1b_weightOneNumbers G1 G :=
  d1b_dist_pos 1 d1_sympForm d1b_weightOneNumbers h

/-- The distance is `G_ℝ`-invariant.
Source: Griffiths--Schmid, Acta Math. 123 (1969), §3; do Carmo, *Riemannian Geometry*, ch. 7. -/
theorem d1b_dist_act {g : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V)} (hg : e1bor_IsRealIsometry Q g)
    (G₁ G₂ : d1b_Flag V) :
    d1b_dist n Q f (d1b_act g G₁) (d1b_act g G₂) = d1b_dist n Q f G₁ G₂ :=
  d1b_dist_act_aux n Q f hg G₁ G₂

example (G : d1b_Flag W2) :
    d1b_dist 1 d1_sympForm d1b_weightOneNumbers (d1b_act (LinearEquiv.refl ℂ _) G1)
      (d1b_act (LinearEquiv.refl ℂ _) G) = d1b_dist 1 d1_sympForm d1b_weightOneNumbers G1 G :=
  d1b_dist_act 1 d1_sympForm d1b_weightOneNumbers (d1b_refl_isRealIsometry _) _ _

/-- The distance between the images of the ends of a `C¹` curve `c` under a holomorphic map
`Φ` is at most the length `∫ ‖Φ'(c t)‖ |c'(t)| dt` of `Φ ∘ c`.
Source: do Carmo, *Riemannian Geometry*, ch. 7; Griffiths--Schmid, Acta Math. 123 (1969), §9. -/
theorem d1b_dist_le_integral (Φ : ℂ → d1b_Flag V) {U : Set ℂ} (hU : IsOpen U)
    (hΦ : ∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U)
    (hD : ∀ z ∈ U, Φ z ∈ d1_PeriodDomain n Q f) {c : ℝ → ℂ} (hc : ContDiffOn ℝ 1 c (Icc 0 1))
    (hcU : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ U) :
    d1b_dist n Q f (Φ (c 0)) (Φ (c 1)) ≤ ENNReal.ofReal
      (∫ t in (0 : ℝ)..1, Real.sqrt (d1b_speedSq n Q Φ (c t)) * ‖derivWithin c (Icc 0 1) t‖) :=
  d1b_dist_le_integral_aux n Q f Φ hU hΦ hD hc hcU

example : d1b_dist 1 d1_sympForm d1b_weightOneNumbers G1 G1 ≤ ENNReal.ofReal
    (∫ t in (0 : ℝ)..1, Real.sqrt (d1b_speedSq 1 d1_sympForm (fun _ ↦ G1) ((fun _ ↦ 0) t)) *
      ‖derivWithin (fun _ : ℝ ↦ (0 : ℂ)) (Icc 0 1) t‖) :=
  d1b_dist_le_integral 1 d1_sympForm d1b_weightOneNumbers (fun _ ↦ G1) isOpen_univ
    (fun _ ↦ d1b_const_isHolomorphicFamilyOn _ isOpen_univ) (fun _ _ ↦ d1b_weightOne_mem)
    contDiffOn_const fun _ _ ↦ mem_univ _

omit [Module.Finite ℚ V] in
/-- Two points of `ℍ` are joined by a `C¹` curve whose hyperbolic length `∫ |c'| / Im c` is
their distance: the geodesic arc.
Source: Beardon, *The Geometry of Discrete Groups*, §7.2 (geodesics of `ℍ`); Katok, *Fuchsian
Groups*, §1.2. -/
theorem d1b_exists_hyperbolic_curve (z₁ z₂ : ℍ) :
    ∃ c : ℝ → ℂ, ContDiffOn ℝ 1 c (Icc 0 1) ∧ c 0 = z₁ ∧ c 1 = z₂ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 < (c t).im) ∧
      ∫ t in (0 : ℝ)..1, ‖derivWithin c (Icc 0 1) t‖ / (c t).im = dist z₁ z₂ :=
  d1b_exists_hyperbolic_curve_aux z₁ z₂

example : ∃ c : ℝ → ℂ, ContDiffOn ℝ 1 c (Icc 0 1) ∧ c 0 = UpperHalfPlane.I ∧
    c 1 = UpperHalfPlane.I ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 < (c t).im) ∧
    ∫ t in (0 : ℝ)..1, ‖derivWithin c (Icc 0 1) t‖ / (c t).im =
      dist UpperHalfPlane.I UpperHalfPlane.I :=
  d1b_exists_hyperbolic_curve _ _

/-- **Ahlfors--Schwarz--Pick for horizontal maps**: a horizontal holomorphic map `ℍ → D` is
distance decreasing up to a constant, `d(Φ z₁, Φ z₂) ≤ A d_ℍ(z₁, z₂)`.
Source: Griffiths--Schmid, Acta Math. 123 (1969), §9; Griffiths, Publ. Math. IHES 38 (1970),
§10; Schmid, Invent. Math. 22 (1973), §4. -/
theorem d1b_dist_le_horizontal :
    ∃ A : ℝ, 0 < A ∧ ∀ Φ : ℂ → d1b_Flag V,
      (∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) {z | 0 < z.im}) →
      d1_IsHorizontalOn ℂ (Φ : ℂ → ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) {z | 0 < z.im} →
      (∀ z : ℂ, 0 < z.im → Φ z ∈ d1_PeriodDomain n Q f) →
      ∀ z₁ z₂ : ℍ, d1b_dist n Q f (Φ z₁) (Φ z₂) ≤ ENNReal.ofReal (A * dist z₁ z₂) :=
  d1b_dist_le_horizontal_aux n Q f

example : ∃ A : ℝ, 0 < A ∧ ∀ Φ : ℂ → d1b_Flag W2,
    (∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) {z | 0 < z.im}) →
    d1_IsHorizontalOn ℂ (Φ : ℂ → ℤ → Submodule ℂ (ℂ ⊗[ℚ] W2)) {z | 0 < z.im} →
    (∀ z : ℂ, 0 < z.im → Φ z ∈ d1_PeriodDomain 1 d1_sympForm d1b_weightOneNumbers) →
    ∀ z₁ z₂ : ℍ, d1b_dist 1 d1_sympForm d1b_weightOneNumbers (Φ z₁) (Φ z₂) ≤
      ENNReal.ofReal (A * dist z₁ z₂) :=
  d1b_dist_le_horizontal 1 d1_sympForm d1b_weightOneNumbers

/-- **Hodge norms are controlled by the distance**: `K_{G₂}(x) ≤ exp(C r) K_{G₁}(x)` whenever
`d(G₁, G₂) ≤ r`.
Source: Schmid, Invent. Math. 22 (1973), Lemma 4.5 and its proof; Borel, J. Differential Geom.
6 (1972), §3; Griffiths--Schmid, Acta Math. 123 (1969), §9. -/
theorem d1b_hodgeNormSq_le_exp_dist :
    ∃ C : ℝ, 0 < C ∧ ∀ G₁ G₂ : d1b_Flag V, G₁ ∈ d1_PeriodDomain n Q f →
      G₂ ∈ d1_PeriodDomain n Q f → ∀ r : ℝ, 0 ≤ r →
      d1b_dist n Q f G₁ G₂ ≤ ENNReal.ofReal r → ∀ x : ℂ ⊗[ℚ] V,
        d1b_hodgeNormSq n Q G₂ x ≤ Real.exp (C * r) * d1b_hodgeNormSq n Q G₁ x :=
  d1b_hodgeNormSq_le_exp_dist_aux n Q f

example : ∃ C : ℝ, 0 < C ∧ ∀ G₁ G₂ : d1b_Flag W2,
    G₁ ∈ d1_PeriodDomain 1 d1_sympForm d1b_weightOneNumbers →
    G₂ ∈ d1_PeriodDomain 1 d1_sympForm d1b_weightOneNumbers → ∀ r : ℝ, 0 ≤ r →
    d1b_dist 1 d1_sympForm d1b_weightOneNumbers G₁ G₂ ≤ ENNReal.ofReal r → ∀ x : ℂ ⊗[ℚ] W2,
      d1b_hodgeNormSq 1 d1_sympForm G₂ x ≤
        Real.exp (C * r) * d1b_hodgeNormSq 1 d1_sympForm G₁ x :=
  d1b_hodgeNormSq_le_exp_dist 1 d1_sympForm d1b_weightOneNumbers

/-- **Borel displacement/eigenvalue theorem.** The invariant Griffiths--Schmid distance,
horizontal Schwarz--Pick estimate, and exponential Hodge-norm comparison force every complex
monodromy eigenvalue of a polarized variation over the punctured disc to have norm one.
Source: Borel, J. Differential Geom. 6 (1972), Lemma 4.4; Schmid, Invent. Math. 22 (1973),
Lemma 4.5; Griffiths--Schmid, Acta Math. 123 (1969), §9. -/
theorem d1b_borel_monodromy_eigenvalue_norm
    (V : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ) :
    ∀ μ : ℂ, Module.End.HasEigenvalue ((e1_T V z₀).baseChange ℂ) μ → ‖μ‖ = 1 :=
  d1b_borel_monodromy_eigenvalue_norm_aux V z₀

example (z₀ : ℍ) (μ : ℂ)
    (hμ : Module.End.HasEigenvalue ((e1_T e1_constEllipticVHS z₀).baseChange ℂ) μ) :
    ‖μ‖ = 1 :=
  d1b_borel_monodromy_eigenvalue_norm e1_constEllipticVHS z₀ μ hμ

end HodgeLean.Foundations.Program
