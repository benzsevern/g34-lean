module

public import HodgeLean.Foundations.Library.Families.ThetaAmpleDegreeOneProofs

/-! # Degree-one core of the positive Appell–Humbert classification

The core of `PositiveAppellHumbertClassification` used for the Rosati positivity (`k = 1`, one
uniformization, no cube): `exists_riemannCharacterFactor_of_closedImmersionBySections`. For `L`
invertible with `ClosedImmersionBySections L X.hom` and a marked uniformization `u`, there are a
Riemann form `Q` and a unitary character `χ` with
`Nonempty (HasCharacterFactorCoordinates X L u Q χ 1)`. Its propositional form is
`PositiveAppellHumbertClassification.DegreeOneCore`
(`PositiveAppellHumbertClassification.degreeOneCore_holds`).

Route (the bh8 curvature route through the section atlas, then main's `dc1_*` factor normal form):
* C1 `MarkedUniformization.exists_sectionAtlas` (in `ThetaAmpleDegreeOneAtlas`): a periodic projective
  atlas of the cover whose lifts are the coordinate ratios of a presentation of `L`;
* C2 `MarkedUniformization.atlasRiemannForm_pos`: the averaged Fubini–Study curvature of any atlas
  gives a positive real form `B` of type (1,1) whose lattice values `E` are the curvature periods;
* C3 `exists_atlasFactor` and `MarkedUniformization.hasCocycleCoordinates_of_sectionAtlas`: a global
  lift `S` (main's `bh8_chern_global_lift`) transforms by a holomorphic factor `a`, and `L` has
  cocycle coordinates for `a`;
* C4 `chernForm_atlasFactor`: the Chern form of `a` is minus the curvature period;
* C5a-1 `isRiemannForm_of_positive_typeOneOne`, C5a-2 `exists_log_b5_factor` and C5a-3
  `exists_character_coboundary_of_logForm_eq_zero`: the three general steps C5a is assembled from;
* C5 `MarkedUniformization.exists_riemannForm_normalForm` and
  `MarkedUniformization.exists_unitary_character_coboundary`: after a coboundary, `a` is
  `c · b5_factor Q` for a Riemann form `Q` and a character `c`, and `c` is a unitary character after
  a second coboundary;
* C6 `HasCocycleCoordinates.nonempty_twist`: cocycle coordinates twist by a coboundary.

Claimed: implications from the displayed binders; every hypothesis is an explicit binder. Not
claimed: the cube conjunct, `IsAmpleBySections` with `k > 1`, or a statement for `L` not embedding
by its own sections.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open HodgeLean.Foundations.Program HodgeLean.Adapters HodgeLean.Foundations.AppellHumbert
open HodgeLean.Foundations.AutomorphyChernClass
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- **Positive Riemann form of a projective atlas (C2).** The translation average `B` of the
normalized curvature of an atlas over `Λu` is positive and of type (1,1), and its lattice values `E`
are the integral curvature periods. Source: Griffiths–Harris, *Principles of Algebraic Geometry*
(1978), Ch. 0 §2 (Fubini–Study form; citation not checked against the text); Birkenhake–Lange,
*Complex Abelian Varieties*, 2nd ed. (2004), §4.3 (citation not checked against the text);
`bh8_projective_riemann_form` for the exponential cover. -/
theorem MarkedUniformization.atlasRiemannForm_pos (u : MarkedUniformization X)
    (A : bh8_ProjectiveAtlas u.dim u.lattice) :
    ∃ (E : u.lattice →+ u.lattice →+ ℤ)
      (B : (Fin u.dim → ℂ) →ₗ[ℝ] (Fin u.dim → ℂ) →ₗ[ℝ] ℝ),
      (∀ l, E l l = 0) ∧ (∀ l m : u.lattice, B l m = E l m) ∧
      IsTypeOneOne (fun v w ↦ B v w) ∧ (∀ v, v ≠ 0 → 0 < B v (Complex.I • v)) ∧
      ∀ l m : u.lattice,
        (E l m : ℝ) = bh8_surfacePeriod u.dim (bh8_curvature u.dim u.lattice A) 0 l m :=
  MarkedUniformization.atlasRiemannForm_pos_aux u A

example (u : MarkedUniformization X) (A : bh8_ProjectiveAtlas u.dim u.lattice) :
    ∃ B : (Fin u.dim → ℂ) →ₗ[ℝ] (Fin u.dim → ℂ) →ₗ[ℝ] ℝ, IsTypeOneOne (fun v w ↦ B v w) := by
  obtain ⟨_, B, -, -, h11, -⟩ := MarkedUniformization.atlasRiemannForm_pos u A
  exact ⟨B, h11⟩

/-- **The factor of a global lift (C3a).** A global analytic lift `S = v p • A.s p` of a periodic
projective atlas transforms under the lattice by a holomorphic nowhere-vanishing cocycle `a`.
Source: Griffiths–Harris, *Principles of Algebraic Geometry* (1978), Ch. 0 §4 and Ch. 1 §1 (factors
of automorphy; citation not checked against the text); Birkenhake–Lange, *Complex Abelian
Varieties*, 2nd ed. (2004), Appendix B (citation not checked against the text). -/
theorem exists_atlasFactor {n : ℕ} (Λ : Submodule ℤ (Fin n → ℂ))
    (A : bh8_ProjectiveAtlas n Λ) (S : (Fin n → ℂ) → (Fin (A.N + 1) → ℂ))
    (hS : AnalyticOnNhd ℂ S Set.univ) (v : (Fin n → ℂ) → (Fin n → ℂ) → ℂ)
    (hv : ∀ p, AnalyticOnNhd ℂ (v p) (A.U p)) (hv0 : ∀ p z, z ∈ A.U p → v p z ≠ 0)
    (hSv : ∀ p z, z ∈ A.U p → S z = v p z • A.s p z) :
    ∃ a : Λ → (Fin n → ℂ) → ℂ, (∀ l, Differentiable ℂ (a l)) ∧ (∀ l z, a l z ≠ 0) ∧
      (∀ (l m : Λ) z, a (l + m) z = a l (z + m) * a m z) ∧
      ∀ (l : Λ) z, S (z + l) = a l z • S z :=
  exists_atlasFactor_aux Λ A S hS v hv hv0 hSv

example {n : ℕ} (Λ : Submodule ℤ (Fin n → ℂ)) (A : bh8_ProjectiveAtlas n Λ)
    (S : (Fin n → ℂ) → (Fin (A.N + 1) → ℂ)) (hS : AnalyticOnNhd ℂ S Set.univ)
    (v : (Fin n → ℂ) → (Fin n → ℂ) → ℂ) (hv : ∀ p, AnalyticOnNhd ℂ (v p) (A.U p))
    (hv0 : ∀ p z, z ∈ A.U p → v p z ≠ 0) (hSv : ∀ p z, z ∈ A.U p → S z = v p z • A.s p z) :
    ∃ a : Λ → (Fin n → ℂ) → ℂ, ∀ (l : Λ) z, S (z + l) = a l z • S z := by
  obtain ⟨a, -, -, -, ha⟩ := exists_atlasFactor Λ A S hS v hv hv0 hSv
  exact ⟨a, ha⟩

/-- **Cocycle coordinates from a section atlas (C3b).** For a section atlas of a closed-immersion
presentation of an invertible `M` and a global lift `S` with factor `a`, the analytic line of `M`
has cocycle coordinates for `a`: a section `τ` goes to `z ↦ (τ / σ (i p)) (u.cover z) · S z (i p)`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §§2.1 and 4.5 (citation not
checked against the text); Griffiths–Harris, *Principles of Algebraic Geometry* (1978), Ch. 1 §1
(citation not checked against the text). -/
theorem MarkedUniformization.hasCocycleCoordinates_of_sectionAtlas
    (u : MarkedUniformization X) {M : X.left.Modules} (hM : Scheme.Modules.IsInvertible M) {N : ℕ}
    (𝔓 : M.ProjPresentation X.hom N) [IsClosedImmersion 𝔓.toProj]
    (A : bh8_ProjectiveAtlas u.dim u.lattice)
    (i : b5_V (Fin u.rank → ℤ) u.filtration → Fin (N + 1)) (hA : u.IsSectionAtlas 𝔓 A i)
    (S : (Fin u.dim → ℂ) → (Fin (A.N + 1) → ℂ)) (hS : AnalyticOnNhd ℂ S Set.univ)
    (v : (Fin u.dim → ℂ) → (Fin u.dim → ℂ) → ℂ) (hv : ∀ p, AnalyticOnNhd ℂ (v p) (A.U p))
    (hv0 : ∀ p z, z ∈ A.U p → v p z ≠ 0) (hSv : ∀ p z, z ∈ A.U p → S z = v p z • A.s p z)
    (a : u.lattice → (Fin u.dim → ℂ) → ℂ) (ha : ∀ (l : u.lattice) z, S (z + l) = a l z • S z) :
    Nonempty (HasCocycleCoordinates X M u (fun l z ↦ a (u.latticePoint l) z)) :=
  MarkedUniformization.hasCocycleCoordinates_of_sectionAtlas_aux u hM 𝔓 A i hA S hS v hv hv0 hSv a ha

example (u : MarkedUniformization X) {M : X.left.Modules} (hM : Scheme.Modules.IsInvertible M)
    {N : ℕ} (𝔓 : M.ProjPresentation X.hom N) [IsClosedImmersion 𝔓.toProj]
    (A : bh8_ProjectiveAtlas u.dim u.lattice)
    (i : b5_V (Fin u.rank → ℤ) u.filtration → Fin (N + 1)) (hA : u.IsSectionAtlas 𝔓 A i)
    (S : (Fin u.dim → ℂ) → (Fin (A.N + 1) → ℂ)) (hS : AnalyticOnNhd ℂ S Set.univ)
    (v : (Fin u.dim → ℂ) → (Fin u.dim → ℂ) → ℂ) (hv : ∀ p, AnalyticOnNhd ℂ (v p) (A.U p))
    (hv0 : ∀ p z, z ∈ A.U p → v p z ≠ 0) (hSv : ∀ p z, z ∈ A.U p → S z = v p z • A.s p z)
    (a : u.lattice → (Fin u.dim → ℂ) → ℂ) (ha : ∀ (l : u.lattice) z, S (z + l) = a l z • S z) :
    ∃ e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ,
      Nonempty (HasCocycleCoordinates X M u e) :=
  ⟨_, u.hasCocycleCoordinates_of_sectionAtlas hM 𝔓 A i hA S hS v hv hv0 hSv a ha⟩

/-- **Chern form of the atlas factor (C4).** The Chern form of the factor `a` of a global lift is
minus the period of the normalized curvature over the lattice parallelogram (Green's formula on the
parallelogram for the potential `log ‖S‖²`, whose translate differs by `-4π Im (dc1_factorLog a)`).
Source: Griffiths–Harris, *Principles of Algebraic Geometry* (1978), Ch. 1 §1 (curvature represents
the first Chern class; citation not checked against the text); Birkenhake–Lange, *Complex Abelian
Varieties*, 2nd ed. (2004), Thm. 2.1.2 (citation not checked against the text);
`bh8_chern_surfacePeriod_in_chart` for the boundary form. -/
theorem chernForm_atlasFactor {n : ℕ} (Λ : Submodule ℤ (Fin n → ℂ))
    (A : bh8_ProjectiveAtlas n Λ) (S : (Fin n → ℂ) → (Fin (A.N + 1) → ℂ))
    (hS : AnalyticOnNhd ℂ S Set.univ) (v : (Fin n → ℂ) → (Fin n → ℂ) → ℂ)
    (hv : ∀ p, AnalyticOnNhd ℂ (v p) (A.U p)) (hv0 : ∀ p z, z ∈ A.U p → v p z ≠ 0)
    (hSv : ∀ p z, z ∈ A.U p → S z = v p z • A.s p z)
    (a : Λ → (Fin n → ℂ) → ℂ) (ha : ∀ l, Differentiable ℂ (a l)) (ha0 : ∀ l z, a l z ≠ 0)
    (hSa : ∀ (l : Λ) z, S (z + l) = a l z • S z) (l m : Λ) :
    (chernForm (dc1_factorLog a) l m : ℝ) = -bh8_surfacePeriod n (bh8_curvature n Λ A) 0 l m :=
  chernForm_atlasFactor_aux Λ A S hS v hv hv0 hSv a ha ha0 hSa l m

example {n : ℕ} (Λ : Submodule ℤ (Fin n → ℂ)) (A : bh8_ProjectiveAtlas n Λ)
    (S : (Fin n → ℂ) → (Fin (A.N + 1) → ℂ)) (hS : AnalyticOnNhd ℂ S Set.univ)
    (v : (Fin n → ℂ) → (Fin n → ℂ) → ℂ) (hv : ∀ p, AnalyticOnNhd ℂ (v p) (A.U p))
    (hv0 : ∀ p z, z ∈ A.U p → v p z ≠ 0) (hSv : ∀ p z, z ∈ A.U p → S z = v p z • A.s p z)
    (a : Λ → (Fin n → ℂ) → ℂ) (ha : ∀ l, Differentiable ℂ (a l)) (ha0 : ∀ l z, a l z ≠ 0)
    (hSa : ∀ (l : Λ) z, S (z + l) = a l z • S z) (l : Λ) :
    (chernForm (dc1_factorLog a) l l : ℝ) = -bh8_surfacePeriod n (bh8_curvature n Λ A) 0 l l :=
  chernForm_atlasFactor Λ A S hS v hv hv0 hSv a ha ha0 hSa l l

/-- **Riemann form from a positive real form of type (1,1) (C5a-1).** For a weight-one filtration
`F` of `ℂ ⊗ Λ`, an alternating integral form `Q` is a Riemann form for `F` as soon as its values on
the lattice are those of a real form `B` on the cover with `B(iv, iw) = B(v, w)` and `B(v, iv) > 0`
for `v ≠ 0`: `F` is the `-i`-eigenspace of the complex structure on `ℂ ⊗ Λ`, so type (1,1) is
isotropy of `F` and `i Q_ℂ(x, x̄) = 2 B(v, iv)` for `x ∈ F` over `v`. Source: Birkenhake–Lange,
*Complex Abelian Varieties*, 2nd ed. (2004), §2.1 Lemma 2.1.7 and §4.2 (Riemann relations; citation
not checked against the text); Griffiths, Amer. J. Math. 90 (1968), §2 (weight-one Hodge–Riemann
relations; citation not checked against the text). -/
theorem isRiemannForm_of_positive_typeOneOne (Λ : Type*) [AddCommGroup Λ] [Module.Finite ℤ Λ]
    [Module.Free ℤ Λ] (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (hQ : ∀ l, Q l l = 0)
    (B : b5_V Λ F →ₗ[ℝ] b5_V Λ F →ₗ[ℝ] ℝ)
    (hB : ∀ l m, B (b5_lattice Λ F l) (b5_lattice Λ F m) = Q l m)
    (hB11 : IsTypeOneOne (fun v w ↦ B v w)) (hBpos : ∀ v, v ≠ 0 → 0 < B v (Complex.I • v)) :
    b2_IsRiemannForm Λ F Q :=
  isRiemannForm_of_positive_typeOneOne_aux Λ F hF Q hQ B hB hB11 hBpos

example (Λ : Type*) [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F) (Q : LinearMap.BilinForm ℤ Λ)
    (hQ : ∀ l, Q l l = 0) (B : b5_V Λ F →ₗ[ℝ] b5_V Λ F →ₗ[ℝ] ℝ)
    (hB : ∀ l m, B (b5_lattice Λ F l) (b5_lattice Λ F m) = Q l m)
    (hB11 : IsTypeOneOne (fun v w ↦ B v w)) (hBpos : ∀ v, v ≠ 0 → 0 < B v (Complex.I • v)) :
    ∀ x, Q x x = 0 :=
  (isRiemannForm_of_positive_typeOneOne Λ F hF Q hQ B hB hB11 hBpos).alt

/-- **A logarithm of the canonical factor (C5a-2).** For a Riemann form `Q`, `b5_factor Q` has a
continuous logarithm `f` (`b5_factor = exp(2πi f)`) whose alternating expression on lattice vectors
is `-Q`: with `f_l(z) = (π H(λ_l, z) + (π/2) H(λ_l, λ_l)) / 2πi` plus a constant for the
semicharacter, the expression is `(H(λ_m, λ_l) - H(λ_l, λ_m)) / 2i = -Im H(λ_l, λ_m) = -Q l m`
(`b5_hermitian`, `b5_imaginary_lattice`). Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd
ed. (2004), Thm. 2.1.2 and §2.2 (canonical factor of a Hermitian form; citation not checked against
the text); `b5_hermitian`, `b5_imaginary_lattice`. -/
theorem exists_log_b5_factor (Λ : Type*) [AddCommGroup Λ] [Module.Finite ℤ Λ]
    [Module.Free ℤ Λ] (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (hQ : b2_IsRiemannForm Λ F Q) :
    ∃ f : Λ → b5_V Λ F → ℂ, (∀ l, Continuous (f l)) ∧
      (∀ l z, b5_factor Λ F hF Q l z = Complex.exp (2 * Real.pi * Complex.I * f l z)) ∧
      ∀ l m, f m (b5_lattice Λ F l) + f l 0 - f l (b5_lattice Λ F m) - f m 0 = -(Q l m : ℂ) :=
  exists_log_b5_factor_aux Λ F hF Q hQ

example (Λ : Type*) [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F) (Q : LinearMap.BilinForm ℤ Λ)
    (hQ : b2_IsRiemannForm Λ F Q) :
    ∃ f : Λ → b5_V Λ F → ℂ, ∀ l z, b5_factor Λ F hF Q l z =
      Complex.exp (2 * Real.pi * Complex.I * f l z) := by
  obtain ⟨f, -, hf, -⟩ := exists_log_b5_factor Λ F hF Q hQ
  exact ⟨f, hf⟩

/-- **A factor with zero Chern form is a character after a coboundary (C5a-3).** A holomorphic
cocycle `e` on the lattice of a weight-one filtration whose continuous logarithm has alternating
expression `0` on lattice vectors is `c l` after multiplying by `g (z + λ_l) / g z` for an entire
nowhere-vanishing `g`, with `c` a character: `dc1_linearization` makes the logarithm affine, the
zero alternating part makes the linear term symmetric, hence the coboundary of a quadratic form, and
a cocycle constant in `z` is a character. Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd
ed. (2004), §2.2, proof of Thm. 2.2.3 (citation not checked against the text); Mumford, *Abelian
Varieties*, 2nd ed. (1974), §2 (Appell–Humbert; citation not checked against the text);
`dc1_linearization`. -/
theorem exists_character_coboundary_of_logForm_eq_zero (Λ : Type*) [AddCommGroup Λ]
    [Module.Finite ℤ Λ] [Module.Free ℤ Λ] (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (e : Λ → b5_V Λ F → ℂ) (he : ∀ l, Differentiable ℂ (e l))
    (hcoc : ∀ l m z, e (l + m) z = e l (z + b5_lattice Λ F m) * e m z)
    (f : Λ → b5_V Λ F → ℂ) (hlog : ∀ l z, e l z = Complex.exp (2 * Real.pi * Complex.I * f l z))
    (hf : ∀ l, Continuous (f l))
    (hzero : ∀ l m, f m (b5_lattice Λ F l) + f l 0 - f l (b5_lattice Λ F m) - f m 0 = 0) :
    ∃ (c : AddChar Λ ℂ) (g : b5_V Λ F → ℂ), Differentiable ℂ g ∧ (∀ z, g z ≠ 0) ∧
      ∀ l z, e l z * g (z + b5_lattice Λ F l) / g z = c l :=
  exists_character_coboundary_of_logForm_eq_zero_aux Λ F hF e he hcoc f hlog hf hzero

example (Λ : Type*) [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F) :
    ∃ (c : AddChar Λ ℂ) (g : b5_V Λ F → ℂ), Differentiable ℂ g ∧ (∀ z, g z ≠ 0) ∧
      ∀ l z, (1 : ℂ) * g (z + b5_lattice Λ F l) / g z = c l :=
  exists_character_coboundary_of_logForm_eq_zero Λ F hF (fun _ _ ↦ 1)
    (fun _ ↦ differentiable_const _) (fun _ _ _ ↦ by simp) (fun _ _ ↦ 0)
    (fun _ _ ↦ by simp) (fun _ ↦ continuous_const) (fun _ _ ↦ by simp)

/-- **Normal form with a Riemann form (C5a).** A holomorphic nowhere-vanishing cocycle `a` whose Chern
form is `-E`, for the lattice values `E` of a positive real form `B` of type (1,1), is equivalent by a
coboundary to `c · b5_factor Q` for a Riemann form `Q` and a character `c`. Source: Mumford, *Abelian
Varieties*, 2nd ed. (1974), §2 (Appell–Humbert normal form; citation not checked against the text);
Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Thm. 2.2.3 and Lemma 1.3.1 (citation
not checked against the text); `dc1_linearization` and `dc1_typeOneOne_of_affine`. -/
theorem MarkedUniformization.exists_riemannForm_normalForm (u : MarkedUniformization X)
    (a : u.lattice → (Fin u.dim → ℂ) → ℂ) (ha : ∀ l, Differentiable ℂ (a l))
    (ha0 : ∀ l z, a l z ≠ 0) (hcoc : ∀ (l m : u.lattice) z, a (l + m) z = a l (z + m) * a m z)
    (E : u.lattice →+ u.lattice →+ ℤ) (B : (Fin u.dim → ℂ) →ₗ[ℝ] (Fin u.dim → ℂ) →ₗ[ℝ] ℝ)
    (hB : ∀ l m : u.lattice, B l m = E l m) (hB11 : IsTypeOneOne (fun v w ↦ B v w))
    (hBpos : ∀ v, v ≠ 0 → 0 < B v (Complex.I • v))
    (hchern : ∀ l m : u.lattice, chernForm (dc1_factorLog a) l m = -E l m) :
    ∃ (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)) (c : AddChar (Fin u.rank → ℤ) ℂ)
      (g : b5_V (Fin u.rank → ℤ) u.filtration → ℂ),
      b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q ∧ Differentiable ℂ g ∧ (∀ z, g z ≠ 0) ∧
      ∀ l z, a (u.latticePoint l) z * g (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) / g z =
        c l * b5_factor (Fin u.rank → ℤ) u.filtration u.weightOne Q l z :=
  MarkedUniformization.exists_riemannForm_normalForm_aux u a ha ha0 hcoc E B hB hB11 hBpos hchern

example (u : MarkedUniformization X)
    (a : u.lattice → (Fin u.dim → ℂ) → ℂ) (ha : ∀ l, Differentiable ℂ (a l))
    (ha0 : ∀ l z, a l z ≠ 0) (hcoc : ∀ (l m : u.lattice) z, a (l + m) z = a l (z + m) * a m z)
    (E : u.lattice →+ u.lattice →+ ℤ) (B : (Fin u.dim → ℂ) →ₗ[ℝ] (Fin u.dim → ℂ) →ₗ[ℝ] ℝ)
    (hB : ∀ l m : u.lattice, B l m = E l m) (hB11 : IsTypeOneOne (fun v w ↦ B v w))
    (hBpos : ∀ v, v ≠ 0 → 0 < B v (Complex.I • v))
    (hchern : ∀ l m : u.lattice, chernForm (dc1_factorLog a) l m = -E l m) :
    ∃ Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ), b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q := by
  obtain ⟨Q, -, -, hQ, -⟩ :=
    u.exists_riemannForm_normalForm a ha ha0 hcoc E B hB hB11 hBpos hchern
  exact ⟨Q, hQ⟩

/-- **Unitary character after a coboundary (C5b).** Every character `c` of the lattice becomes a
unitary character after multiplying by the coboundary of `exp ℓ` for a complex-linear `ℓ` whose real
part is `-log ‖c‖` on the lattice.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 2.2.1 and proof of
Thm. 2.2.3 (citation not checked against the text). -/
theorem MarkedUniformization.exists_unitary_character_coboundary (u : MarkedUniformization X)
    (c : AddChar (Fin u.rank → ℤ) ℂ) :
    ∃ (χ : AddChar (Fin u.rank → ℤ) ℂ) (g : b5_V (Fin u.rank → ℤ) u.filtration → ℂ),
      (∀ l, ‖χ l‖ = 1) ∧ Differentiable ℂ g ∧ (∀ z, g z ≠ 0) ∧
      ∀ l z, c l * g (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) / g z = χ l :=
  MarkedUniformization.exists_unitary_character_coboundary_aux u c

example (u : MarkedUniformization X) (c : AddChar (Fin u.rank → ℤ) ℂ) :
    ∃ χ : AddChar (Fin u.rank → ℤ) ℂ, ∀ l, ‖χ l‖ = 1 := by
  obtain ⟨χ, -, hχ, -⟩ := u.exists_unitary_character_coboundary c
  exact ⟨χ, hχ⟩

/-- **Twisting cocycle coordinates by a coboundary (C6).** Multiplying coordinates by an entire
nowhere-vanishing `g` changes the factor `e` to `e l z · g (z + l) / g z`. Source: Birkenhake–Lange,
*Complex Abelian Varieties*, 2nd ed. (2004), §2.1 (equivalent factors give isomorphic line bundles;
citation not checked against the text); the private `translateSectionsOn`. -/
theorem HasCocycleCoordinates.nonempty_twist (M : X.left.Modules) (u : MarkedUniformization X)
    (e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ)
    (h : HasCocycleCoordinates X M u e) (g : b5_V (Fin u.rank → ℤ) u.filtration → ℂ)
    (hg : Differentiable ℂ g) (hg0 : ∀ z, g z ≠ 0) :
    Nonempty (HasCocycleCoordinates X M u
      (fun l z ↦ e l z * g (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) / g z)) :=
  HasCocycleCoordinates.nonempty_twist_aux M u e h g hg hg0

example (M : X.left.Modules) (u : MarkedUniformization X)
    (e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ)
    (h : HasCocycleCoordinates X M u e) :
    Nonempty (HasCocycleCoordinates X M u
      (fun l z ↦ e l z * (fun _ ↦ (1 : ℂ)) (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) /
        (fun _ ↦ (1 : ℂ)) z)) :=
  h.nonempty_twist M u e (fun _ ↦ 1) (differentiable_const _) (fun _ ↦ one_ne_zero)

/-- **The degree-one core (wrapper).** For an invertible sheaf embedding `X` by its own sections and
any marked uniformization `u`, there are a Riemann form `Q` and a unitary character `χ` such that the
analytic line has character-factor coordinates for `(Q, χ)` in degree one. Source: Birkenhake–Lange,
*Complex Abelian Varieties*, 2nd ed. (2004), Thm. 2.2.3 and Prop. 4.5.2 (citation not checked against
the text); Mumford, *Abelian Varieties*, 2nd ed. (1974), §2 (citation not checked against the text).
-/
theorem exists_riemannCharacterFactor_of_closedImmersionBySections
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (L : X.left.Modules) (hL : Scheme.Modules.IsInvertible L)
    (h : Scheme.Modules.ClosedImmersionBySections L X.hom) (u : MarkedUniformization X) :
    ∃ (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)) (χ : AddChar (Fin u.rank → ℤ) ℂ),
      b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q ∧ (∀ l, ‖χ l‖ = 1) ∧
      Nonempty (HasCharacterFactorCoordinates X L u Q χ 1) :=
  exists_riemannCharacterFactor_of_closedImmersionBySections_aux X L hL h u

/-- The degree-one core holds, as a proposition.
Source: `exists_riemannCharacterFactor_of_closedImmersionBySections`. -/
theorem PositiveAppellHumbertClassification.degreeOneCore_holds :
    PositiveAppellHumbertClassification.DegreeOneCore :=
  fun X _ _ _ L hL h u ↦ exists_riemannCharacterFactor_of_closedImmersionBySections X L hL h u

example (L : X.left.Modules) (hL : Scheme.Modules.IsInvertible L)
    (h : Scheme.Modules.ClosedImmersionBySections L X.hom) (u : MarkedUniformization X) :
    ∃ Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ), b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q := by
  obtain ⟨Q, -, hQ, -⟩ := exists_riemannCharacterFactor_of_closedImmersionBySections X L hL h u
  exact ⟨Q, hQ⟩

end HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
