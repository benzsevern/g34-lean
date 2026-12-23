module

public import HodgeLean.Adapters.F1575Products
public import HodgeLean.Foundations.Library.LinearAlgebra.WedgeComplementFrame

@[expose] public section

/-!
# Cup products of wedge classes on a complex torus

For a smooth projective complex group variety `X` whose cup product satisfies C7
(`TorusCohomology`: `⋀^m H¹(X; ℚ) ≅ H^m(X; ℚ)` by cup product), the complexified torus map
`f1575ExteriorCohomology : ⋀^k (ℂ ⊗ H¹) ≃ ℂ ⊗ H^k` is a linear equivalence that turns the wedge
into the cup product (`f1575ExteriorCohomology_wedge`). Hence:

* `cupC_eq_zero_iff_wedge_eq_zero`: the cup of two wedge classes vanishes exactly when the wedge
  of the exterior classes vanishes, in every pair of degrees, with the target degree given by an
  equation. In top degree `a + b = 2g` this is the nondegeneracy of the top cup on the wedge
  classes in the form the G34 Step 3 contraction uses.
* `cupC_basis_eq_zero_of_le` and `cupC_basis_ne_zero_of_disjoint`: the two components of the
  per-factor pairing for the top class of a basis of a subspace `W ⊆ ℂ ⊗ H¹`, from
  `WedgeComplementFrame`.

Implication from C7, which holds for `cupProductOf` (`torusCohomology_cupProductOf`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct

namespace HodgeLean.Foundations.TorusWedgeCup

variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] [GrpObj X]
  {μ : CupProduct X}

/-- The cup of two complexified wedge classes on a torus vanishes iff the wedge of the exterior
classes vanishes; the target degree `c` is given by an equation `a + b = c`. Source:
Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), Lemma 1.3.1 (citation not checked
against the text), through C7 (`TorusCohomology`); `f1575ExteriorCohomology_wedge`. -/
theorem cupC_eq_zero_iff_wedge_eq_zero (hT : TorusCohomology μ) {a b c : ℕ} (h : a + b = c)
    (x : ⋀[ℂ]^a (ℂ ⊗[ℚ] HQ X 1)) (y : ⋀[ℂ]^b (ℂ ⊗[ℚ] HQ X 1)) :
    letI := hT.finite
    μ.cupC h (f1575ExteriorCohomology hT a x) (f1575ExteriorCohomology hT b y) = 0 ↔
      exteriorPower.wedge ℂ (ℂ ⊗[ℚ] HQ X 1) a b x y = 0 := by
  letI := hT.finite
  subst h
  rw [← f1575ExteriorCohomology_wedge, LinearEquiv.map_eq_zero_iff]

/-- `ℂ ⊗ H¹` of a torus has complex dimension `2g`.
Source: C7 (`TorusCohomology.finrank_eq`); Mathlib `Module.finrank_baseChange`. -/
theorem finrank_complexH1 (hT : TorusCohomology μ) :
    letI := hT.finite
    Module.finrank ℂ (ℂ ⊗[ℚ] HQ X 1) = 2 * TopologicalSpace.dim X.left := by
  letI := hT.finite
  rw [Module.finrank_baseChange, hT.finrank_eq]

/-- **Vanishing component on a torus.** For a basis `e` of a subspace `W ⊆ ℂ ⊗ H¹`, a subspace
`V ≤ W` and `n ≥ 1`, the cup of the wedge class of `e` with the wedge class of any element of the
image of `⋀^n V` is zero.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.2, Proposition 4.6, Step 3 (lines 306-310,
`v_{i,t} ∪ Z_i = 0` for `t ≠ t_i`); `cupC_eq_zero_iff_wedge_eq_zero`,
`WedgeComplementFrame.wedge_basis_eq_zero_of_le`. -/
theorem cupC_basis_eq_zero_of_le (hT : TorusCohomology μ) {m n c : ℕ} (h : m + n = c)
    (hn : 0 < n) (W : Submodule ℂ (ℂ ⊗[ℚ] HQ X 1)) (e : Module.Basis (Fin m) ℂ W)
    (V : Submodule ℂ (ℂ ⊗[ℚ] HQ X 1)) (hV : V ≤ W) (x : ⋀[ℂ]^n (ℂ ⊗[ℚ] HQ X 1))
    (hx : x ∈ LinearMap.range (exteriorPower.map n V.subtype)) :
    letI := hT.finite
    μ.cupC h
      (f1575ExteriorCohomology hT m (exteriorPower.ιMulti ℂ m (fun i => (e i : ℂ ⊗[ℚ] HQ X 1))))
      (f1575ExteriorCohomology hT n x) = 0 :=
  (cupC_eq_zero_iff_wedge_eq_zero hT h _ _).2
    (WedgeComplementFrame.wedge_basis_eq_zero_of_le hn W e V hV x hx)

/-- **Nonvanishing component on a torus.** For a basis `e` of `m` vectors of a subspace
`W ⊆ ℂ ⊗ H¹`, a subspace `V` disjoint from `W` and `m + n = 2g`, the cup of the wedge class of `e`
with the wedge class of any nonzero element of the image of `⋀^n V` is nonzero. Source: G34 v1.5
(weil-qsqrt3-v1.5.tex), §4.2, Proposition 4.6, Step 3 (lines 306-310); Birkenhake–Lange, Complex
Abelian Varieties, 2nd ed. (2004), Lemma 1.3.1 (citation not checked against the text);
`cupC_eq_zero_iff_wedge_eq_zero`, `WedgeComplementFrame.wedge_basis_ne_zero_of_disjoint`. -/
theorem cupC_basis_ne_zero_of_disjoint (hT : TorusCohomology μ) {m n c : ℕ} (h : m + n = c)
    (W : Submodule ℂ (ℂ ⊗[ℚ] HQ X 1)) (e : Module.Basis (Fin m) ℂ W)
    (V : Submodule ℂ (ℂ ⊗[ℚ] HQ X 1)) (hdisj : Disjoint W V)
    (hdim : m + n = 2 * TopologicalSpace.dim X.left) (x : ⋀[ℂ]^n (ℂ ⊗[ℚ] HQ X 1))
    (hx : x ∈ LinearMap.range (exteriorPower.map n V.subtype)) (hx0 : x ≠ 0) :
    letI := hT.finite
    μ.cupC h
      (f1575ExteriorCohomology hT m (exteriorPower.ιMulti ℂ m (fun i => (e i : ℂ ⊗[ℚ] HQ X 1))))
      (f1575ExteriorCohomology hT n x) ≠ 0 := by
  letI := hT.finite
  rw [Ne, cupC_eq_zero_iff_wedge_eq_zero hT h]
  exact WedgeComplementFrame.wedge_basis_ne_zero_of_disjoint W e V hdisj
    (hdim.trans (finrank_complexH1 hT).symm) x hx hx0

#print axioms cupC_eq_zero_iff_wedge_eq_zero
#print axioms finrank_complexH1
#print axioms cupC_basis_eq_zero_of_le
#print axioms cupC_basis_ne_zero_of_disjoint

end HodgeLean.Foundations.TorusWedgeCup
