module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveTwistSectionsProofs
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf

/-! # Global sections of the twisting sheaves on projective space

Over any commutative ring `R`, every global section of the twisting sheaf
`𝒪(d) = (ProjSpace.twistingSheaf R n).tensorPow d` on `ℙⁿ_R` is the glued section
`ProjSpace.polynomialTwistingSection R n d p` of a homogeneous polynomial `p` of degree
`d`; together with the injectivity this identifies `Γ(ℙⁿ_R, 𝒪(d))` with the
degree-`d` homogeneous polynomials, `R`-linearly for the action through the structure
morphism `ProjSpace.π R n`. Over a field `K` the dimension is `(n + d).choose d`, so
`Γ(ℙⁿ_K, 𝒪)` has dimension one and `Γ(ℙ¹_K, 𝒪(d))` has dimension `d + 1`.
The structure morphism of `ℙ⁰_R` is an isomorphism.

The algebraic step of the surjectivity, the cross relation `x_j^{k_j} fᵢ = xᵢ^{kᵢ} f_j`
forcing `fᵢ = xᵢ^{kᵢ} p` for one form `p`, is stated on its own
(`homogeneous_eq_X_pow_mul_of_cross`).

Scope: nonnegative twists `d : ℕ` only; the vanishing of the sections of negative twists is not
stated here. Implication from the four proofs in `ProjectiveTwistSectionsProofs.lean`; the
linearity, the linear equivalence and the dimension formulas below are derived here.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MvPolynomial Opposite HomogeneousLocalization

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Every global section of `𝒪(d)` on `ℙⁿ_R` comes from a homogeneous polynomial of
degree `d`.
Source: Stacks Project, Tag 01XT (Lemma 30.8.1, Section 30.8 "Cohomology of projective
space"; `R` any ring, `n ≥ 0`), the case `q = 0`, `d ≥ 0`. -/
theorem projectiveTwistSection_surjective (R : Type u) [CommRing R] (n d : ℕ) :
    Function.Surjective (ProjSpace.polynomialTwistingSection R n d) :=
  projectiveTwistSection_surjective_aux R n d

example : Function.Surjective (ProjSpace.polynomialTwistingSection ℤ 1 1) :=
  projectiveTwistSection_surjective ℤ 1 1

/-- Forms `fᵢ` of degree `d + kᵢ` in `n + 1` variables with `x_j^{k_j} fᵢ = xᵢ^{kᵢ} f_j` for
all `i, j` are `fᵢ = xᵢ^{kᵢ} p` for one form `p` of degree `d`, over any commutative ring.
Source: Stacks Project, Tag 01XT (Lemma 30.8.1, Section 30.8 "Cohomology of projective
space"; `R` any ring, `n ≥ 0`), the computation of `H⁰` in its
proof: the degree-`d` part of the kernel of `∏ᵢ S_{xᵢ} → ∏_{i,j} S_{xᵢxⱼ}` is `S_d`, written
with `fᵢ / xᵢ^{kᵢ}` for the component on `D₊(xᵢ)`; for `n ≥ 1` also Hartshorne, Algebraic
Geometry, GTM 52, Springer 1977, II, proof of Proposition 5.13 (`⋂ᵢ S_{xᵢ} = S` inside
`S_{x₀⋯xₙ}`). -/
theorem homogeneous_eq_X_pow_mul_of_cross (R : Type u) [CommRing R] (n d : ℕ)
    (k : Fin (n + 1) → ℕ) (f : ∀ i, homogeneousSubmodule (Fin (n + 1)) R (d + k i))
    (h : ∀ i j, X j ^ k j * (f i : MvPolynomial (Fin (n + 1)) R) =
      X i ^ k i * (f j : MvPolynomial (Fin (n + 1)) R)) :
    ∃ p : homogeneousSubmodule (Fin (n + 1)) R d,
      ∀ i, (f i : MvPolynomial (Fin (n + 1)) R) =
        X i ^ k i * (p : MvPolynomial (Fin (n + 1)) R) :=
  homogeneous_eq_X_pow_mul_of_cross_aux R n d k f h

example (k : Fin (1 + 1) → ℕ) (f : ∀ i, homogeneousSubmodule (Fin (1 + 1)) ℤ (1 + k i))
    (h : ∀ i j, X j ^ k j * (f i : MvPolynomial (Fin (1 + 1)) ℤ) =
      X i ^ k i * (f j : MvPolynomial (Fin (1 + 1)) ℤ)) :
    ∃ p : homogeneousSubmodule (Fin (1 + 1)) ℤ 1,
      ∀ i, (f i : MvPolynomial (Fin (1 + 1)) ℤ) = X i ^ k i * (p : MvPolynomial (Fin (1 + 1)) ℤ) :=
  homogeneous_eq_X_pow_mul_of_cross ℤ 1 1 k f h

/-- The homogeneous polynomials of degree `d` in `n + 1` variables over a field have
dimension `(n + d).choose d`.
Source: Stanley, Enumerative Combinatorics, Vol. 1, 2nd ed., Cambridge University Press
2012, §1.2 (the number of multisets of size
`d` from an `(n + 1)`-set is `(n + d).choose d`), applied to the monomial basis of the
degree-`d` component. -/
theorem finrank_homogeneousSubmodule_eq_choose (K : Type u) [Field K] (n d : ℕ) :
    Module.finrank K (homogeneousSubmodule (Fin (n + 1)) K d) = (n + d).choose d :=
  finrank_homogeneousSubmodule_aux K n d

example : Module.finrank ℚ (homogeneousSubmodule (Fin (1 + 1)) ℚ 1) = (1 + 1).choose 1 :=
  finrank_homogeneousSubmodule_eq_choose ℚ 1 1

/-- The structure morphism `ℙ⁰_R → Spec R` is an isomorphism.
Source: Hartshorne, Algebraic Geometry, GTM 52, Springer 1977, II, Proposition 2.5(b)
applied to `Proj R[x₀] = D₊(x₀) ≅ Spec R[x₀]₍ₓ₀₎ = Spec R`. -/
theorem projectiveSpaceZero_isIso (R : Type u) [CommRing R] : IsIso (ProjSpace.π R 0) :=
  projectiveSpaceZero_isIso_aux R

example : IsIso (ProjSpace.π ℚ 0) := projectiveSpaceZero_isIso ℚ

namespace ProjectiveTwistSections

/-- A constant of the base, pulled back along `ProjSpace.π`, is the chart constant on
each standard chart.
Source: Hartshorne, Algebraic Geometry, GTM 52, Springer 1977, II, Proposition 2.5(b)
(`D₊(xᵢ) ≅ Spec S₍ₓᵢ₎`), through which the structure morphism on the chart `D₊(xᵢ)` is
`Spec` of `R → S₍ₓᵢ₎`. -/
theorem π_const_standardOpen (R : Type u) [CommRing R] (n : ℕ) (i : Fin (n + 1)) (c : R) :
    ((ProjSpace.π R n).constToPresheaf.app (op (ProjSpace.standardOpen R n i))).hom c =
      (Proj.awayToSection (homogeneousSubmodule (Fin (n + 1)) R) (X i)).hom
        (algebraMap R _ c) := by
  let 𝒜 := homogeneousSubmodule (Fin (n + 1)) R
  have hIι : (Proj.basicOpen 𝒜 (X i : MvPolynomial (Fin (n + 1)) R)).ι ≫ ProjSpace.π R n
      = Proj.basicOpenToSpec 𝒜 _
        ≫ Spec.map (CommRingCat.ofHom ((HomogeneousLocalization.fromZeroRingHom 𝒜 _).comp
            (ProjSpace.grad0Equiv R n).toRingHom)) := by
    rw [← ProjSpace.awayι_comp_π R n i, ← Proj.basicOpenIsoSpec_inv_ι 𝒜 _
      (ProjSpace.X_mem_one R n i) one_pos,
      ← Category.assoc (Proj.basicOpenToSpec 𝒜 _),
      ← Proj.basicOpenIsoSpec_hom 𝒜 _ (ProjSpace.X_mem_one R n i) one_pos,
      Iso.hom_inv_id_assoc]
  have hres := (Scheme.ΓSpecIso (.of R)).inv ≫= congrArg Scheme.Hom.appTop hIι
    =≫ (Proj.basicOpen 𝒜 (X i : MvPolynomial (Fin (n + 1)) R)).topIso.hom
  simp only [Scheme.Hom.comp_appTop, CommRingCat.ofHom_comp, Spec.map_comp,
    Category.assoc] at hres
  rw [← Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.ΓSpecIso_inv_naturality_assoc,
    show (Proj.basicOpenToSpec 𝒜 (X i : MvPolynomial (Fin (n + 1)) R)).appTop
      = (Proj.basicOpenToSpec 𝒜 _).app ⊤ from rfl,
    Proj.basicOpenToSpec_app_top, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, Scheme.Opens.ι_appTop,
    Scheme.Opens.topIso_hom] at hres
  have hres' := congrArg (fun φ => CommRingCat.Hom.hom φ c) hres
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at hres'
  exact hres'

/-- Scaling a homogeneous polynomial scales its chart ratio by the chart constant. Source: Stacks
Project, Tag 01XT (Lemma 30.8.1): the chart component `p ↦ p / xᵢ^d` of its `R`-linear map
`R[T₀, …, Tₙ]_d → H⁰(ℙⁿ_R, 𝒪(d))`. -/
theorem ratio_smul (R : Type u) [CommRing R] (n d : ℕ) (i : Fin (n + 1)) (c : R)
    (p : homogeneousSubmodule (Fin (n + 1)) R d) :
    ProjSpace.homogeneousRatioSection R n d (c • p) i =
      Proj.awayToSection (homogeneousSubmodule (Fin (n + 1)) R) (X i)
        (algebraMap R _ c) * ProjSpace.homogeneousRatioSection R n d p i := by
  unfold ProjSpace.homogeneousRatioSection
  rw [← map_mul]
  apply congrArg (Proj.awayToSection (homogeneousSubmodule (Fin (n + 1)) R) (X i)).hom
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, ProjSpace.val_algebraMap, Away.val_mk, Away.val_mk,
    ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul]
  have hc : (c • p).val = C c * p.val := by
    change c • p.val = C c * p.val
    exact MvPolynomial.smul_eq_C_mul p.val c
  rw [hc]

/-- The polynomial section map is `R`-linear for the action through `ProjSpace.π`. Source: Stacks
Project, Tag 01XT (Lemma 30.8.1): the `R`-linearity of its map `R[T₀, …, Tₙ]_d → H⁰(ℙⁿ_R, 𝒪(d))`,
`q = 0`. -/
theorem polynomialTwistingSection_smul (R : Type u) [CommRing R] (n d : ℕ) (c : R)
    (p : homogeneousSubmodule (Fin (n + 1)) R d) :
    ProjSpace.polynomialTwistingSection R n d (c • p) =
      ((ProjSpace.π R n).constToPresheaf.app (op ⊤)).hom c •
        ProjSpace.polynomialTwistingSection R n d p := by
  let M := (ProjSpace.twistingSheaf R n).tensorPow d
  apply (Scheme.Modules.eq_of_forall_map_homOfLE_eq_and_exists_of_compatible M
    (ProjSpace.twistingCover R n) ⊤ (fun _ => le_top) (ProjSpace.iSup_twistingCover R n).ge).1
  intro i
  rw [M.map_smul, ProjSpace.polynomialTwistingSection_restrict,
    ProjSpace.polynomialTwistingSection_restrict, ProjSpace.homogeneousTwistingLocalSection,
    ProjSpace.homogeneousTwistingLocalSection, ratio_smul, mul_smul]
  congr 1
  have hnat := congrArg (fun k => k.hom c)
    ((ProjSpace.π R n).constToPresheaf.naturality
      (homOfLE (le_top : ProjSpace.standardOpen R n i.down ≤ ⊤)).op)
  simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
    CommRingCat.hom_comp, RingHom.comp_apply] at hnat
  exact (hnat.symm.trans (π_const_standardOpen R n i.down c)).symm

/-- The polynomial section map as an `R`-linear map into the global sections of `𝒪(d)` over the
base. Source: Stacks Project, Tag 01XT (Lemma 30.8.1), the `R`-linear map
`R[T₀, …, Tₙ]_d → H⁰(ℙⁿ_R, 𝒪(d))` of its `q = 0` case. -/
def polynomialTwistingSectionLinear (R : Type u) [CommRing R] (n d : ℕ) :
    homogeneousSubmodule (Fin (n + 1)) R d →ₗ[R]
      Scheme.Modules.sectionModuleOverBase (ProjSpace.π R n)
        ((ProjSpace.twistingSheaf R n).tensorPow d) ⊤ where
  toFun p := ProjSpace.polynomialTwistingSection R n d p
  map_add' p q := ProjSpace.polynomialTwistingSection_add R n d p q
  map_smul' c p := polynomialTwistingSection_smul R n d c p

/-- The linear map sends a homogeneous polynomial to its glued section. Source: Stacks Project, Tag
01XT (Lemma 30.8.1), the map `R[T₀, …, Tₙ]_d → H⁰(ℙⁿ_R, 𝒪(d))` of its `q = 0` case. -/
theorem polynomialTwistingSectionLinear_apply (R : Type u) [CommRing R] (n d : ℕ)
    (p : homogeneousSubmodule (Fin (n + 1)) R d) :
    polynomialTwistingSectionLinear R n d p = ProjSpace.polynomialTwistingSection R n d p :=
  rfl

example : ProjectiveTwistSections.polynomialTwistingSectionLinear ℤ 1 1 0 = 0 :=
  map_zero _

end ProjectiveTwistSections

/-- The global sections of `𝒪(d)` on `ℙⁿ_R`, as an `R`-module through the structure morphism, are
the homogeneous polynomials of degree `d`. Source: Stacks Project, Tag 01XT (Lemma 30.8.1), the case
`q = 0`, `d ≥ 0`. -/
def projectiveTwistSectionEquiv (R : Type u) [CommRing R] (n d : ℕ) :
    homogeneousSubmodule (Fin (n + 1)) R d ≃ₗ[R]
      Scheme.Modules.sectionModuleOverBase (ProjSpace.π R n)
        ((ProjSpace.twistingSheaf R n).tensorPow d) ⊤ :=
  LinearEquiv.ofBijective (ProjectiveTwistSections.polynomialTwistingSectionLinear R n d)
    ⟨ProjSpace.polynomialTwistingSection_injective R n d,
      projectiveTwistSection_surjective R n d⟩

/-- The equivalence sends a homogeneous polynomial to its glued section. Source: Stacks Project, Tag
01XT (Lemma 30.8.1), the isomorphism `R[T₀, …, Tₙ]_d → H⁰(ℙⁿ_R, 𝒪(d))` of its `q = 0` case. -/
theorem projectiveTwistSectionEquiv_apply (R : Type u) [CommRing R] (n d : ℕ)
    (p : homogeneousSubmodule (Fin (n + 1)) R d) :
    projectiveTwistSectionEquiv R n d p = ProjSpace.polynomialTwistingSection R n d p :=
  rfl

example (p : homogeneousSubmodule (Fin (1 + 1)) ℤ 1) :
    projectiveTwistSectionEquiv ℤ 1 1 p = ProjSpace.polynomialTwistingSection ℤ 1 1 p :=
  projectiveTwistSectionEquiv_apply ℤ 1 1 p

/-- Over a field `K`, `Γ(ℙⁿ_K, 𝒪(d))` has dimension `(n + d).choose d`. Source: Stacks Project, Tag
01XT (Lemma 30.8.1), the case `q = 0`, `d ≥ 0`, with Stanley, Enumerative Combinatorics, Vol. 1, 2nd
ed. 2012, §1.2. -/
theorem finrank_projectiveTwistSections (K : Type u) [Field K] (n d : ℕ) :
    Module.finrank K (Scheme.Modules.sectionModuleOverBase (ProjSpace.π K n)
      ((ProjSpace.twistingSheaf K n).tensorPow d) ⊤) = (n + d).choose d :=
  (projectiveTwistSectionEquiv K n d).finrank_eq.symm.trans
    (finrank_homogeneousSubmodule_eq_choose K n d)

/-- Over a field `K`, `Γ(ℙⁿ_K, 𝒪)` is one-dimensional (`𝒪 = 𝒪(0)`, the tensor unit). Source: Stacks
Project, Tag 01XT (Lemma 30.8.1), the case `q = 0`, `d = 0`. -/
theorem finrank_projectiveStructureSections (K : Type u) [Field K] (n : ℕ) :
    Module.finrank K (Scheme.Modules.sectionModuleOverBase (ProjSpace.π K n)
      ((ProjSpace.twistingSheaf K n).tensorPow 0) ⊤) = 1 := by
  rw [finrank_projectiveTwistSections, Nat.choose_zero_right]

/-- Over a field `K`, `Γ(ℙ¹_K, 𝒪(d))` has dimension `d + 1`. Source: Stacks Project, Tag 01XT (Lemma
30.8.1), the case `q = 0`, `n = 1`. -/
theorem finrank_projectiveLineTwistSections (K : Type u) [Field K] (d : ℕ) :
    Module.finrank K (Scheme.Modules.sectionModuleOverBase (ProjSpace.π K 1)
      ((ProjSpace.twistingSheaf K 1).tensorPow d) ⊤) = d + 1 := by
  rw [finrank_projectiveTwistSections, add_comm 1 d, Nat.choose_succ_self_right]

example : Module.finrank ℚ (Scheme.Modules.sectionModuleOverBase (ProjSpace.π ℚ 1)
    ((ProjSpace.twistingSheaf ℚ 1).tensorPow 1) ⊤) = 2 :=
  finrank_projectiveLineTwistSections ℚ 1

/-- Over a field `K`, the global sections of the pushforward of `𝒪(d)` to `Spec K`, as a module over
`Γ(Spec K, ⊤)` (the form of `HasGeometricHilbertPolynomial`), have dimension `(n + d).choose d`.
Source: Stacks Project, Tag 01XT (Lemma 30.8.1), the case `q = 0`, `d ≥ 0`, read through
`Γ(Spec K, 𝒪) = K` (Hartshorne, Algebraic Geometry, GTM 52, Springer 1977, II, Proposition 2.2(c)).
-/
theorem finrank_pushforwardProjectiveTwistSections (K : Type u) [Field K] (n d : ℕ) :
    Module.finrank Γ(Spec (CommRingCat.of K), ⊤)
      Γ((Scheme.Modules.pushforward (ProjSpace.π K n)).obj
        ((ProjSpace.twistingSheaf K n).tensorPow d), ⊤) = (n + d).choose d := by
  rw [← finrank_projectiveTwistSections K n d]
  let N := (ProjSpace.twistingSheaf K n).tensorPow d
  let j : Γ((Scheme.Modules.pushforward (ProjSpace.π K n)).obj N, ⊤) ≃+
      Scheme.Modules.sectionModuleOverBase (ProjSpace.π K n) N ⊤ := AddEquiv.refl _
  have hc : ∀ (r : Γ(Spec (CommRingCat.of K), ⊤))
      (m : Γ((Scheme.Modules.pushforward (ProjSpace.π K n)).obj N, ⊤)),
      j (r • m) = (Scheme.ΓSpecIso (CommRingCat.of K)).hom r • j m := by
    intro r m
    have h2 : (Scheme.ΓSpecIso (CommRingCat.of K)).hom ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
        (ProjSpace.π K n).appLE ⊤ ⊤ le_top = (ProjSpace.π K n).app ⊤ := by
      rw [Iso.hom_inv_id_assoc]
      exact Scheme.Hom.appLE_eq_app _
    have key : ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
        (ProjSpace.π K n).appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of K)).hom r) =
        ((ProjSpace.π K n).app ⊤).hom r :=
      congrArg (fun φ => φ.hom r) h2
    change _ = ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
        (ProjSpace.π K n).appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of K)).hom r) •
      (show Γ(N, ⊤) from m)
    rw [key]
    rfl
  exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv _ j
    (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.bijective hc)

example : Module.finrank Γ(Spec (CommRingCat.of ℚ), ⊤)
    Γ((Scheme.Modules.pushforward (ProjSpace.π ℚ 1)).obj
      ((ProjSpace.twistingSheaf ℚ 1).tensorPow 1), ⊤) = 2 :=
  finrank_pushforwardProjectiveTwistSections ℚ 1 1

end HodgeLean.Foundations.Library.Hilbert
