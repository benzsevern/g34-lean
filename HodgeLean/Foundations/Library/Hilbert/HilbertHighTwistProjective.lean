module

public import HodgeLean.Foundations.Library.BaseChange.FlatKernel
public import HodgeLean.Foundations.Library.BaseChange.BoundedFlatCech
public import HodgeLean.Foundations.Library.BaseChange.OrderedGlobalSections
public import HodgeLean.Foundations.Library.BaseChange.CechSchemeIsoTransport
public import HodgeLean.Foundations.Library.Hilbert.ClosedSubschemeSerreVanishing
public import HodgeLean.Foundations.Library.Hilbert.GradedTwistSections
public import HodgeLean.Foundations.Library.Hilbert.HilbertProjectiveChartsDefs
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Sheaves.ModulePresheafDCompD

/-! # Projectivity of high-twist sections (H-hilb U9, gap G3)

Implication from flat Čech terms and vanishing positive Čech cohomology to projectivity of global
sections, in four steps:
* `flat_ker_zero_of_exact`: a bounded complex of flat modules that is exact in positive degrees
  has flat degree-zero cocycles (downward induction with `TwoChartCech.flat_kernel_of_surjective`);
* `sections_flat_of_HSucc_subsingleton`: for a separated `f : X ⟶ Spec R` and a sheaf with
  `R`-flat sections on affine opens, vanishing of positive Čech cohomology on one ordered affine
  cover makes the global sections flat;
* `sections_projective_of_projective`: for `f` projective, `R` Noetherian and the sheaf coherent,
  the global sections are then projective (finite, so finitely presented, and flat);
* `finite_twist_sections_projective`: the twists `F ⊗ ι^* 𝒪(d)` on a finite scheme over `ℙⁿ_R`
  have projective global sections from some `d` on (Serre vanishing from
  `finite_twist_serreHypothesis`).

`chartIdeal_highTwist_projective_of_chartEmbedding` is the U9 projectivity body
(`HilbertHighTwistStepsProofs.chartIdeal_highTwist_projective_aux`) from a closed immersion
`ι : W ⟶ Proj Γ(H, U)[x₀, …, x_N]` whose saturated ideal is `chartIdeal`, with flat twist sections
on `W`. Not claimed: G1 itself; base change of the graded comparison (gap G2).
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules MvPolynomial
open AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace.ClosedImmCech
  (J)

universe u

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A bounded complex of flat modules that is exact in every positive degree has flat degree-zero
cocycles. Source: Hartshorne, Algebraic Geometry, GTM 52 (1977), Ch. III, proof of Prop. 12.2 and
Thm. 12.11(b) (splitting a bounded flat resolution into short exact sequences), citation not checked
against the text; Mumford, Abelian Varieties, 2nd ed. (1974), §5, Cor. 2, citation not checked
against the text. -/
theorem flat_ker_zero_of_exact {R : Type u} [CommRing R] (C : ℕ → Type u)
    [∀ q, AddCommGroup (C q)] [∀ q, Module R (C q)] [∀ q, Module.Flat R (C q)]
    (d : ∀ q, C q →ₗ[R] C (q + 1)) (hdd : ∀ q, d (q + 1) ∘ₗ d q = 0) (n : ℕ)
    (hbound : ∀ q, n ≤ q → Subsingleton (C q))
    (hexact : ∀ q, LinearMap.ker (d (q + 1)) ≤ LinearMap.range (d q)) :
    Module.Flat R (LinearMap.ker (d 0)) := by
  have key : ∀ m q, n ≤ q + m → Module.Flat R (LinearMap.ker (d q)) := by
    intro m
    induction m with
    | zero =>
      intro q hq
      haveI := hbound q (by omega)
      exact Module.Flat.of_linearEquiv
        (LinearEquiv.ofSubsingleton (LinearMap.ker (d q)) (C q))
    | succ m ih =>
      intro q hq
      haveI := ih (q + 1) (by omega)
      have hmem : ∀ x, d q x ∈ LinearMap.ker (d (q + 1)) := fun x =>
        LinearMap.mem_ker.mpr (LinearMap.congr_fun (hdd q) x)
      let e : C q →ₗ[R] LinearMap.ker (d (q + 1)) := LinearMap.codRestrict _ (d q) hmem
      have he : Function.Surjective e := by
        rintro ⟨y, hy⟩
        obtain ⟨x, rfl⟩ := hexact q hy
        exact ⟨x, rfl⟩
      haveI := TwoChartCech.flat_kernel_of_surjective e he
      exact Module.Flat.of_linearEquiv
        (LinearEquiv.ofEq _ _ (LinearMap.ker_codRestrict _ (d q) hmem)).symm
  exact key n 0 (by omega)

/-- Vanishing of the positive Čech cohomology of a sheaf with `R`-flat sections on affine opens,
on one ordered affine cover of a separated `R`-scheme, makes its global sections flat over `R`.
Source: Hartshorne, Algebraic Geometry, GTM 52 (1977), Ch. III, Prop. 12.2 and Thm. 12.11(b),
citation not checked against the text. -/
theorem sections_flat_of_HSucc_subsingleton {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsSeparated f] (M : X.Modules)
    (hflat : ∀ U : X.Opens, IsAffineOpen U → Module.Flat R (sectionModuleOverBase f M U))
    (K : X.OrderedAffineCover)
    (hvan : ∀ q : ℕ, Subsingleton ((toOModulePresheaf f M).HSucc K q)) :
    Module.Flat R (sectionModuleOverBase f M ⊤) := by
  let F := toOModulePresheaf f M
  haveI : ∀ q, Module.Flat R (F.cochain K q) := Scheme.Modules.orderedCech_flat f M hflat K
  have hexact : ∀ q, LinearMap.ker (F.d K (q + 1)) ≤ LinearMap.range (F.d K q) := by
    intro q x hx
    have htop := Submodule.Quotient.subsingleton_iff.mp (hvan q)
    have hx' : (⟨x, hx⟩ : LinearMap.ker (F.d K (q + 1))) ∈
        (LinearMap.range (F.d K q)).comap (LinearMap.ker (F.d K (q + 1))).subtype := by
      rw [htop]
      trivial
    exact hx'
  haveI : Module.Flat R (F.H0 K) :=
    flat_ker_zero_of_exact (F.cochain K) (F.d K) (F.d_comp_d K) (Fintype.card K.ι)
      (fun q hq => F.cochain_subsingleton_of_card_le K q hq) hexact
  exact Module.Flat.of_linearEquiv (globalSectionsEquivOrderedH0 f M K)

/-- For a projective `f : X ⟶ Spec R` over a Noetherian ring and a coherent sheaf with `R`-flat
sections on affine opens, vanishing of positive Čech cohomology on one ordered affine cover makes
the global sections a projective `R`-module. Source: Hartshorne, Algebraic Geometry, GTM 52 (1977),
Ch. III, Thm. 5.2(a) (finiteness) and Thm. 12.11(b), citation not checked against the text; Mumford,
Abelian Varieties, 2nd ed. (1974), §5, Cor. 2, citation not checked against the text. -/
theorem sections_projective_of_projective {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProjective f] (M : X.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType]
    (hflat : ∀ U : X.Opens, IsAffineOpen U → Module.Flat R (sectionModuleOverBase f M U))
    (K : X.OrderedAffineCover)
    (hvan : ∀ q : ℕ, Subsingleton ((toOModulePresheaf f M).HSucc K q)) :
    Module.Projective R (sectionModuleOverBase f M ⊤) := by
  haveI := projective_finite_globalSections f M
  haveI := Module.finitePresentation_of_finite R (sectionModuleOverBase f M ⊤)
  haveI := sections_flat_of_HSucc_subsingleton f M hflat K hvan
  exact Module.Flat.projective_of_finitePresentation

/-- On a finite scheme `ι : W ⟶ ℙⁿ_R` over a Noetherian ring with `ι ≫ π` projective, a coherent `F`
whose twists `F ⊗ ι^* 𝒪(d)` have `R`-flat sections on affine opens has projective global sections of
`F ⊗ ι^* 𝒪(d)` for every `d` from some bound on. Source: Hartshorne, Algebraic Geometry, GTM 52
(1977), Ch. III, Thm. 5.2(b) and Thm. 12.11(b), citation not checked against the text; Mumford,
Abelian Varieties, 2nd ed. (1974), §5, Cor. 2, citation not checked against the text. -/
theorem finite_twist_sections_projective {R : Type u} [CommRing R] [IsNoetherianRing R]
    {n : ℕ} {W : Scheme.{u}}
    (ι : W ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) R)) [IsFinite ι]
    [IsProjective (ι ≫ ProjSpace.π R n)]
    (F : W.Modules) [F.IsQuasicoherent] [F.IsFiniteType]
    (hflat : ∀ d (U : W.Opens), IsAffineOpen U →
      Module.Flat R (sectionModuleOverBase (ι ≫ ProjSpace.π R n)
        (F ⊗ (Scheme.Modules.pullback ι).obj
          ((ProjSpace.twistingSheaf R n).tensorPow d)) U)) :
    ∃ m₀ : ℕ, ∀ d ≥ m₀,
      Module.Projective R (sectionModuleOverBase (ι ≫ ProjSpace.π R n)
        (F ⊗ (Scheme.Modules.pullback ι).obj
          ((ProjSpace.twistingSheaf R n).tensorPow d)) ⊤) := by
  obtain ⟨D, hD⟩ := finite_twist_serreHypothesis ι F
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨L, hL⟩ := hD d hd
  haveI := ClosedSubschemeSerreVanishingProofs.twist_isQuasicoherent ι F d
  haveI := ClosedSubschemeSerreVanishingProofs.twist_isFiniteType ι F d
  exact sections_projective_of_projective (ι ≫ ProjSpace.π R n) _ (hflat d) L hL

/-- The degree-`d` part `(R[x]/J ι)_d` of the homogeneous coordinate ring of a closed subscheme
`ι : W ⟶ ℙⁿ_R` over a Noetherian ring, whose twists `ι^* 𝒪(d)` have `R`-flat sections on affine
opens, is a projective `R`-module for every `d` from some bound on.
Source: Hartshorne, Algebraic Geometry, GTM 52 (1977), Ex. II.5.9(b), Thm. III.5.2(b) and
Thm. III.12.11(b), citation not checked against the text. -/
theorem gradedTwistQuotient_projective_eventually (R : Type) [CommRing R] [IsNoetherianRing R]
    {n : ℕ} {W : Scheme.{0}} (ι : W ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) R))
    [IsClosedImmersion ι]
    (hflat : ∀ d (U : W.Opens), IsAffineOpen U →
      Module.Flat R (sectionModuleOverBase (ι ≫ ProjSpace.π R n)
        (QuotientTwistComparison.restrictedTwist ι d) U)) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, Module.Projective R
      (homogeneousSubmodule (Fin (n + 1)) R d ⧸
        (J ι).comap (homogeneousSubmodule (Fin (n + 1)) R d).subtype) := by
  obtain ⟨d₁, he⟩ := gradedTwistQuotient_equiv_eventually R ι
  haveI hOqc : SheafOfModules.IsQuasicoherent (R := W.ringCatSheaf) (𝟙_ W.Modules) :=
    isQuasicoherent_unit_module W
  haveI hOft : SheafOfModules.IsFiniteType (R := W.ringCatSheaf) (𝟙_ W.Modules) :=
    isFiniteType_unit_module W
  obtain ⟨D, hD⟩ := finite_twist_serreHypothesis ι (𝟙_ W.Modules)
  refine ⟨max d₁ D, fun d hd => ?_⟩
  obtain ⟨e, -⟩ := he d (le_of_max_le_left hd)
  obtain ⟨L, hL⟩ := hD d (le_of_max_le_right hd)
  have hvan : ∀ q : ℕ, Subsingleton ((toOModulePresheaf (ι ≫ ProjSpace.π R n)
      (QuotientTwistComparison.restrictedTwist ι d)).HSucc L q) := fun q =>
    CechSchemeIsoTransport.hSucc_subsingleton_of_iso (ι ≫ ProjSpace.π R n)
      (λ_ (QuotientTwistComparison.restrictedTwist ι d)).symm L q (hL q)
  haveI := sections_flat_of_HSucc_subsingleton (ι ≫ ProjSpace.π R n)
    (QuotientTwistComparison.restrictedTwist ι d) (hflat d) L hvan
  haveI : Module.Flat R (homogeneousSubmodule (Fin (n + 1)) R d ⧸
      (J ι).comap (homogeneousSubmodule (Fin (n + 1)) R d).subtype) :=
    Module.Flat.of_linearEquiv e
  haveI : Module.Finite R (homogeneousSubmodule (Fin (n + 1)) R d) :=
    Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg (σ := Fin (n + 1)) (R := R) d)
  haveI := Module.finitePresentation_of_finite R (homogeneousSubmodule (Fin (n + 1)) R d ⧸
      (J ι).comap (homogeneousSubmodule (Fin (n + 1)) R d).subtype)
  exact Module.Flat.projective_of_finitePresentation

/-- Named step G1 → U9 projectivity: the conclusion of the proof
`HilbertHighTwistStepsProofs.chartIdeal_highTwist_projective_aux`, from a closed immersion
`ι : W ⟶ Proj Γ(H, U)[x₀, …, x_N]` whose saturated homogeneous ideal is `chartIdeal p h Z U` and
whose twists have flat sections on affine opens. Gap G1 is to supply
`ι`, `hJ` and `hflat` for `W ≅ Z_U`.
Source: Hartshorne, Algebraic Geometry, GTM 52 (1977), Ex. II.5.9(b), Thm. III.5.2(b) and
Thm. III.12.11(b), citation not checked against the text. -/
theorem chartIdeal_highTwist_projective_of_chartEmbedding {S A H : Scheme.{0}} (p : A ⟶ S)
    [IsProjective p] (h : H ⟶ S) [IsLocallyNoetherian H] (Z : (Limits.pullback p h).IdealSheafData)
    (U : H.affineOpens) {W : Scheme.{0}}
    (ι : W ⟶ Proj (homogeneousSubmodule
      (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U)))
    [IsClosedImmersion ι]
    (hJ : J ι = (chartIdeal p h Z U).restrictScalars Γ(H, U))
    (hflat : ∀ d (V : W.Opens), IsAffineOpen V →
      Module.Flat Γ(H, U) (sectionModuleOverBase
        (ι ≫ ProjSpace.π Γ(H, U) (chartPresentation p).ambientDimension)
        (QuotientTwistComparison.restrictedTwist ι d) V)) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      Module.Projective Γ(H, U)
        (twistQuotient Γ(H, U) (chartPresentation p).ambientDimension m (chartIdeal p h Z U)) := by
  haveI : IsNoetherianRing Γ(H, U) := IsLocallyNoetherian.component_noetherian U
  obtain ⟨d₀, hd₀⟩ := gradedTwistQuotient_projective_eventually Γ(H, U) ι hflat
  refine ⟨d₀, fun m hm => ?_⟩
  have h := hd₀ m hm
  rw [hJ] at h
  exact h

#print axioms flat_ker_zero_of_exact
#print axioms sections_flat_of_HSucc_subsingleton
#print axioms sections_projective_of_projective
#print axioms finite_twist_sections_projective
#print axioms gradedTwistQuotient_projective_eventually
#print axioms chartIdeal_highTwist_projective_of_chartEmbedding

end HodgeLean.Foundations.Library.Hilbert
