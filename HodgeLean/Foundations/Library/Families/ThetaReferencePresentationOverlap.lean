module

public import HodgeLean.Foundations.Library.Families.ThetaAmpleCube

/-! # Normalized transitions and local descent for the reference theta presentation -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open HodgeLean.Foundations.Analytic HodgeLean.Foundations.AutomorphyLineBundle
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeCubeThetaComparison
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeThetaReferenceSections

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Families.ThetaReferencePresentationOverlap

variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
  {u : MarkedUniformization X} {Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)}
  {hQ : b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q}
  {a : b5_V (Fin u.rank → ℤ) u.filtration}
  {e : X ≅ b5_model (Fin u.rank → ℤ) u.filtration u.weightOne Q}
  {n : ℕ} {b : Module.Basis (Fin (n + 1)) ℂ
    (b5_sections (Fin u.rank → ℤ) u.filtration u.weightOne Q 3)}
  {M : X.left.Modules} (P : M.ProjPresentation X.hom n)

local notation "Λ" => (Fin u.rank → ℤ)
local notation "V" => (b5_V Λ u.filtration)
local notation "theta" => (b5_thetaCover Λ u.filtration u.weightOne Q hQ)

/-- The analytic open on which the indicated projective coordinate gives a frame. -/
abbrev chart (i : Fin (n + 1)) : Opens (ComplexPoint X) :=
  complexPointOpen X (P.toProj ⁻¹ᵁ Proj.basicOpen
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) (MvPolynomial.X i))

/-- The actual analytified coordinate section restricted to an analytic open. -/
abbrev generator (i : Fin (n + 1)) (U : Opens (ComplexPoint X)) :
    ((analytifyModules X).obj M).val.obj (op U) :=
  ((analytifyModules X).obj M).val.map (homOfLE (le_top : U ≤ ⊤)).op
    (analytifyGlobalSection X M (P.σ i))

/-- Evaluation of a holomorphic scalar as a function on its analytic open. -/
abbrev scalarValue {U : Opens (ComplexPoint X)}
    (g : (analyticRing X).obj.obj (op U)) (x : U) : ℂ :=
  (show (f4_analytification X).atlas.holSubring (U : Set (ComplexPoint X)) from g).val x

private theorem referenceCover_eq
    (he : ∀ z, Point.map e.hom (u.cover (z + a)) = theta z) (z : V) :
    referenceCover hQ e z = u.cover (z + a) := by
  change Point.map e.inv (theta z) = _
  rw [← he]
  change (u.cover (z + a) ≫ e.hom) ≫ e.inv = _
  rw [Category.assoc, e.hom_inv_id, Category.comp_id]

/-- A lift belongs to a projective chart exactly where its theta coordinate is nonzero.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §§3.2 and 4.5
(checked against source). -/
theorem mem_chart_iff
    (he : ∀ z, Point.map e.hom (u.cover (z + a)) = theta z)
    (hP : P.toProj = e.hom.left ≫ thetaBasisMap Λ u.filtration u.weightOne Q hQ b)
    (i : Fin (n + 1)) (z : V) :
    u.cover (z + a) ∈ chart P i ↔ (b i).val z ≠ 0 := by
  change u.cover (z + a) ∈ Point.overOpen (P.toProj ⁻¹ᵁ Proj.basicOpen
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) (MvPolynomial.X i)) ↔ _
  rw [← referenceCover_eq he z, hP]
  exact (referenceThetaCharts hQ e).chart_mem b i z

/-- The coefficient of coordinate section `j` in frame `i` evaluates to the normalized
theta ratio on the translated cover, including where coordinate `j` vanishes.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §§3.2 and 4.5
(checked against source). -/
theorem exists_chart_ratio
    (he : ∀ z, Point.map e.hom (u.cover (z + a)) = theta z)
    (hP : P.toProj = e.hom.left ≫ thetaBasisMap Λ u.filtration u.weightOne Q hQ b)
    (i j : Fin (n + 1)) :
    ∃ g : (analyticRing X).obj.obj (op (chart P i)),
      g • generator P i (chart P i) = generator P j (chart P i) ∧
      ∀ z : u.domain a (chart P i),
        scalarValue g ⟨u.cover (z.val + a), z.2⟩ = (b j).val z / (b i).val z := by
  let W := P.toProj ⁻¹ᵁ Proj.basicOpen
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) (MvPolynomial.X i)
  let c : Γ(X.left, W) := P.toProj.app
    (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) (MvPolynomial.X i))
    (Proj.awayToSection _ (MvPolynomial.X i) (ProjSpace.ratio ℂ n i j))
  obtain ⟨g, hg, hm⟩ := analytifyGlobalSection_restrict_smul X M W c
    (P.σ i) (P.σ j) (P.app_ratio_smul i j)
  refine ⟨g, hm, fun z ↦ (hg ⟨u.cover (z.val + a), z.2⟩).trans ?_⟩
  have hz := (mem_chart_iff P he hP i z.val).mp z.2
  have hv := (referenceThetaCharts hQ e).ratio_value b i j z.val hz
  rw [referenceCover_eq he z.val] at hv
  change Point.evaluate (P.toProj ⁻¹ᵁ Proj.basicOpen
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) (MvPolynomial.X i))
    (P.toProj.app _ (Proj.awayToSection _ (MvPolynomial.X i) (ProjSpace.ratio ℂ n i j)))
    (u.cover (z.val + a)) = _
  rw [hP]
  exact hv

/-- Every point has a lift through the translated marking.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 1.1.1
(checked against source). -/
theorem translated_cover_surjective (u : MarkedUniformization X)
    (a : b5_V (Fin u.rank → ℤ) u.filtration) :
    Function.Surjective (fun z : b5_V (Fin u.rank → ℤ) u.filtration ↦ u.cover (z + a)) := by
  intro x
  obtain ⟨v, hv⟩ := u.surjective_cover x
  refine ⟨v - a, ?_⟩
  change u.cover (v - a + a) = x
  rwa [sub_add_cancel]

/-- Holomorphic scalars are characterized by pullback through the translated marking.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 1.1.1 and
Prop. 1.1.2 (checked against source). -/
theorem holomorphic_iff_translated (u : MarkedUniformization X)
    (a : b5_V (Fin u.rank → ℤ) u.filtration)
    (U : Opens (ComplexPoint X)) (s : U → ℂ) :
    (f4_analytification X).IsHolFun s ↔
      (fun z : u.domain a U ↦ s ⟨u.cover (z.val + a), z.2⟩) ∈ holomorphicOn (u.domain a U) := by
  rw [u.holomorphic_iff]
  constructor
  · rintro ⟨g, hg, hval⟩
    exact ⟨fun z ↦ g (z + a), hg.comp (differentiable_id.add_const a).differentiableOn
      (fun _ hz ↦ hz), fun z ↦ hval ⟨z.val + a, z.2⟩⟩
  · rintro ⟨g, hg, hval⟩
    have hmaps (z : u.cover ⁻¹' (U : Set (ComplexPoint X))) : z.val - a ∈ u.domain a U := by
      change u.cover (z.val - a + a) ∈ U
      rw [sub_add_cancel]
      exact z.2
    refine ⟨fun z ↦ g (z - a), hg.comp (differentiable_id.sub_const a).differentiableOn
      (fun z hz ↦ hmaps ⟨z, hz⟩), fun z ↦ ?_⟩
    exact (congrArg s (Subtype.ext (congrArg u.cover (sub_add_cancel z.val a).symm))).trans
      (hval ⟨z.val - a, hmaps z⟩)

/-- Dividing a factor section by a theta section nonzero on the lifted open
cancels the common factor and gives a holomorphic scalar on the base open.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Thm. 2.2.3
and §3.2 (checked against source). -/
theorem exists_descended_quotient (u : MarkedUniformization X)
    (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
    (a : b5_V (Fin u.rank → ℤ) u.filtration) (U : Opens (ComplexPoint X))
    (s : u.factorSectionsOn Q 3 a U)
    (t : b5_sections (Fin u.rank → ℤ) u.filtration u.weightOne Q 3)
    (ht : ∀ z : u.domain a U, t.val z ≠ 0) :
    ∃ g : (analyticRing X).obj.obj (op U),
      ∀ z : u.domain a U, scalarValue g ⟨u.cover (z.val + a), z.2⟩ = s.val z / t.val z := by
  classical
  let q : u.domain a U → U := fun z ↦ ⟨u.cover (z.val + a), z.2⟩
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨z, hz⟩ := translated_cover_surjective u a x.val
    change u.cover (z + a) = x.val at hz
    have hzU : z ∈ u.domain a U := by
      change u.cover (z + a) ∈ U
      rw [hz]
      exact x.2
    exact ⟨⟨z, hzU⟩, Subtype.ext hz⟩
  let f : u.domain a U → ℂ := fun z ↦ s.val z / t.val z
  have hshift (l : (Fin u.rank → ℤ)) (z : u.domain a U) : f (u.shift l z) = f z := by
    have hs := s.prop.2 l z
    have ht' := t.prop.2 l z.val
    change s.val (u.shift l z) / t.val (z.val + b5_lattice (Fin u.rank → ℤ) u.filtration l) = _
    rw [hs, ht']
    exact mul_div_mul_left _ _
      (pow_ne_zero 3 (mul_ne_zero (b5_chi (Fin u.rank → ℤ) Q l).coe_ne_zero (Complex.exp_ne_zero _)))
  let g : U → ℂ := fun x ↦ f (hq x).choose
  have hg (z : u.domain a U) : g (q z) = f z := by
    let w := (hq (q z)).choose
    have h : q w = q z := (hq (q z)).choose_spec
    obtain ⟨l, hl⟩ := (u.fibres (z.val + a) (w.val + a)).mp (congrArg Subtype.val h.symm)
    have hw : w = u.shift l z := Subtype.ext (add_right_cancel
      (hl.trans (add_right_comm z.val a _)))
    change f w = f z
    rw [hw, hshift]
  obtain ⟨S, hS, hval⟩ := s.prop.1
  have hinv : DifferentiableOn ℂ (t.val)⁻¹ (u.domain a U) :=
    t.prop.1.differentiableOn.inv (fun z hz ↦ ht ⟨z, hz⟩)
  have hdiff : DifferentiableOn ℂ (fun z ↦ S z / t.val z) (u.domain a U) := by
    simp only [div_eq_mul_inv]
    exact hS.mul hinv
  have hhol := (holomorphic_iff_translated u a U g).mpr
    ⟨_, hdiff, fun z ↦ (hg z).trans (congrArg (· / t.val z) (hval z))⟩
  exact ⟨(⟨g, hhol⟩ : (f4_analytification X).atlas.holSubring (U : Set (ComplexPoint X))), hg⟩

end HodgeLean.Foundations.Library.Families.ThetaReferencePresentationOverlap

#print axioms HodgeLean.Foundations.Library.Families.ThetaReferencePresentationOverlap.mem_chart_iff
#print axioms HodgeLean.Foundations.Library.Families.ThetaReferencePresentationOverlap.exists_chart_ratio
#print axioms HodgeLean.Foundations.Library.Families.ThetaReferencePresentationOverlap.translated_cover_surjective
#print axioms HodgeLean.Foundations.Library.Families.ThetaReferencePresentationOverlap.holomorphic_iff_translated
#print axioms HodgeLean.Foundations.Library.Families.ThetaReferencePresentationOverlap.exists_descended_quotient
