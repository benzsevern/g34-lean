module

public import HodgeLean.Foundations.Program.G34Native.QuotientCurveGenusProofs

@[expose] public section

/-! # Genus of an intermediate quotient of a Galois cover of the sphere

Unit GG (a).

**Claimed.** Let `D : GaloisCurveCover G n` be a Galois cover `C → ℙ¹` with branch values `p_j`
and local generators `g_j = D.root j`, and let `H ≤ G`. For every complex structure on the orbit
space `C/H` for which the quotient map `C → C/H` is holomorphic (one exists by
`rsq_exists_manifold`), the genus `q = dim Ω¹(C/H)` satisfies the coset Riemann–Hurwitz formula
`2q − 2 = −2·[G:H] + Σ_j ([G:H] − #(⟨g_j⟩-orbits on G/H))`.
The points of `C/H` over `p_j` are the double cosets `H\G/⟨g_j⟩`, equinumerous with the
`⟨g_j⟩`-orbits on `G/H`. The second statement is an implication from the fields of a
`SupplierCyclicChartTower` to the holomorphy of `C → C/H'` for the tower's own complex structure
on `C/H'` (`chartZ`): the quotient map is `eZ⁻¹ ∘ (p₀ ∘ q_C)(ℂ) ∘ eC`.

**Not claimed.** No statement on the ramification of the induced map `C/H → ℙ¹` point by point;
no comparison of the tower's structure on `C/H'` with any other one beyond holomorphy of the
quotient map; nothing about `C/ker χ`.
-/

noncomputable section
open scoped Manifold ContDiff BigOperators
namespace HodgeLean.Foundations.Program.G34Native
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

/-- **Coset Riemann–Hurwitz for `C/H`.** For a Galois cover `D : C → ℙ¹` with local generators `g_j`
and a subgroup `H`, and any complex structure on `C/H` making `C → C/H` holomorphic,
`2 g(C/H) − 2 = −2·[G:H] + Σ_j ([G:H] − #(⟨g_j⟩-orbits on G/H))`. Source: G34 v1.5
(weil-qsqrt3-v1.5.tex), §4.1, line 234 (points of `C/H'` over `p_j` are the double cosets
`H'\G/⟨g_j⟩`) and proof of Lemma 4.3 (`lem:classdatum`), line 241 ("Riemann–Hurwitz for `C → C/H'`
gives `q`"), checked against source; Miranda, *Algebraic Curves and Riemann Surfaces*, AMS 1995, Ch.
III, Theorem 3.4 and Corollary 3.7, citation not checked against the text; Forster, *Lectures on
Riemann Surfaces*, GTM 81 (1981), Theorem 17.14, citation not checked against the text. -/
theorem rsq_quotient_genus_eq {G : Type} [Group G] [Finite G] {n : ℕ}
    (D : GaloisCurveCover G n) (H : Subgroup G)
    [ChartedSpace ℂ (rsq_Quot H D.C)] [IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot H D.C)]
    (hπ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (rsq_proj H D.C)) :
    2 * (Module.finrank ℂ (b3_HolForm ℂ (rsq_Quot H D.C)) : ℤ) - 2 =
      -2 * (Nat.card (G ⧸ H) : ℤ) + ∑ j : Fin n, ((Nat.card (G ⧸ H) : ℤ) -
        Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers (D.root j)) (G ⧸ H)))) :=
  rsq_quotient_genus_eq_aux D H hπ

/-- The coset count is at least `−2`: the genus is a natural number. -/
example {G : Type} [Group G] [Finite G] {n : ℕ} (D : GaloisCurveCover G n) (H : Subgroup G)
    [ChartedSpace ℂ (rsq_Quot H D.C)] [IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot H D.C)]
    (hπ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (rsq_proj H D.C)) :
    -2 ≤ -2 * (Nat.card (G ⧸ H) : ℤ) + ∑ j : Fin n, ((Nat.card (G ⧸ H) : ℤ) -
        Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers (D.root j)) (G ⧸ H)))) := by
  rw [← rsq_quotient_genus_eq D H hπ]
  omega

/-- **The tower's quotient map to `C/H'` is holomorphic** for the tower's structure `chartZ`: by
`q_square` and `p_square`, `eZ ∘ π = (q_C ≫ p₀)(ℂ) ∘ eC`, and the map on ℂ-points of a morphism of
smooth complex schemes is holomorphic (`spec_contMDiff_pointMap`). Source: G34 v1.5
(weil-qsqrt3-v1.5.tex), §4.1, line 228 (`C → C' → C/H'`), checked against source; Serre, *Géométrie
algébrique et géométrie analytique*, Ann. Inst. Fourier 6 (1956), §2, citation not checked against
the text; fields `q_square`, `p_square`, `eC_holomorphic`, `eZ_inv_holomorphic` of
`SupplierCyclicChartTower`. -/
theorem _root_.HodgeLean.Foundations.Program.SupplierCyclicChartTower.proj_holomorphic {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : GaloisCurveCover G n} {S : SupplierChartData G} (R : SupplierCyclicChartTower D S h) :
    letI := R.chartZ
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (rsq_proj S.H D.C) :=
  supplierCyclicChartTower_proj_holomorphic_aux R

/-- The tower's structure on `C/H'` meets the hypotheses of `rsq_quotient_genus_eq`. -/
example {G : Type} [Group G] [Finite G] {n h : ℕ} {D : GaloisCurveCover G n}
    {S : SupplierChartData G} (R : SupplierCyclicChartTower D S h) :
    letI := R.chartZ
    letI := R.manifoldZ
    2 * (Module.finrank ℂ (b3_HolForm ℂ (rsq_Quot S.H D.C)) : ℤ) - 2 =
      -2 * (Nat.card (G ⧸ S.H) : ℤ) + ∑ j : Fin n, ((Nat.card (G ⧸ S.H) : ℤ) -
        Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers (D.root j)) (G ⧸ S.H)))) :=
  letI := R.chartZ
  letI := R.manifoldZ
  rsq_quotient_genus_eq D S.H R.proj_holomorphic

end HodgeLean.Foundations.Program.G34Native
