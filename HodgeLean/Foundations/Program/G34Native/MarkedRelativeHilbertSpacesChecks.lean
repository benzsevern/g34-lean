module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedSpreadAssembly

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveTwistSections

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory CategoryTheory.Limits MvPolynomial Set
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.Algebraic HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.WeilPower HodgeLean.Foundations.Symplectic
open HodgeLean.Adapters HodgeLean.Foundations.Analytic
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native

local notation "B" => wtr_Domain 4
local macro "HPoly" n:term:arg I:term:arg P:term:arg : term =>
  `(∃ d₀ : ℕ, ∀ d ≥ d₀, (quotientHilbertFunction $n $I d : ℚ) = Polynomial.eval (d : ℚ) $P)

local notation "F" => boundary_g34_universalFamily

set_option maxHeartbeats 400000 in
/-- The amended consumer on the boundary marked family.
Source: G34 v1.5, Lemma 6.1. -/
theorem boundaryMarkedSpread_of_relativeHilbertSpaces
    (L : d1_LocalSystem B)
    (mark : ∀ m, HQ ((F).univ m).X (2 * f1_weilDegree ((F).univ m)) ≃ₗ[ℚ] L.fiber m)
    (hflat : ∀ {m m'} (path : Path.Homotopic.Quotient m m'),
      (weilClassOf (finiteBetti_abelian ((F).univ m).X)
        (spec_bettiDeRhamIso_abelian ((F).univ m).X)
        (hodgeDecomposition_of_abelian ((F).univ m).X)
        (torusCohomology_cupProductOf ((F).univ m).X) ((F).univ m).W (((F).member m).polarized.isWeilType)).map
        ((mark m).trans (L.transport path)).toLinearMap =
      (weilClassOf (finiteBetti_abelian ((F).univ m').X)
        (spec_bettiDeRhamIso_abelian ((F).univ m').X)
        (hodgeDecomposition_of_abelian ((F).univ m').X)
        (torusCohomology_cupProductOf ((F).univ m').X) ((F).univ m').W
        (((F).member m').polarized.isWeilType)).map (mark m').toLinearMap)
    (minimumDegree : ℕ → Polynomial ℚ → ℕ)
    (hGrowth : ∀ (n D k s : ℕ) (P : Polynomial ℚ),
      (∃ I : SaturatedIdeal n, HPoly n I.ideal P) → minimumDegree n P ≤ D →
      (k : ℚ) = P.eval (D : ℚ) → (s : ℚ) = P.eval ((D + 1 : ℕ) : ℚ) →
      (∀ I : SaturatedIdeal n, HPoly n I.ideal P →
        ∀ d ≥ D, (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ)) →
      ∀ K : Submodule ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ D),
        Module.finrank ℂ (_ ⧸ K) = k →
        s ≤ Module.finrank ℂ (_ ⧸ nextDegreeProducts n D K) →
        ∃ I : SaturatedIdeal n, HPoly n I.ideal P ∧ equationSpace n I.ideal D = K)
    (M : Over (Spec ↧ℂ))
    [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [IsSeparated M.hom]
    (A : RelativeAbelianScheme M.left)
    (q : B → ComplexPoint M)
    (hqOrbit : an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B)
      (f4_analytification M) q)
    (hRelative : ∀ (frame : ∀ m, HQ ((F).univ m).X (2 * f1_weilDegree ((F).univ m)) ≃ₗ[ℚ]
        L.fiber (⟨0, wtr_zero_mem 4⟩ : B)),
      (∀ m (path : Path.Homotopic.Quotient m (⟨0, wtr_zero_mem 4⟩ : B)),
        frame m = (mark m).trans (L.transport path)) →
      (∀ (n : ℕ) (P : Polynomial ℚ), (∃ I : SaturatedIdeal n, HPoly n I.ideal P) →
        ∃ (D k N : ℕ)
          (e : homogeneousSubmodule (Fin (n + 1)) ℂ D ≃ₗ[ℂ] (Fin N → ℂ))
          (J : (f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure).left.IdealSheafData),
          (∀ I : SaturatedIdeal n, HPoly n I.ideal P →
            I.ideal = Ideal.span {a | a ∈ I.ideal ∧ ∃ d ≤ D, a.IsHomogeneous d} ∧
            quotientHilbertFunction n I.ideal D = k) ∧
          (∀ g : ComplexPoint (f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure), J ≤ g.left.ker ↔
            ∃ I : SaturatedIdeal n, HPoly n I.ideal P ∧
              (f5rep_complexEquiv g : Submodule ℂ (Fin N → ℂ)) =
                (equationSpace n I.ideal D).map e.toLinearMap)) →
      MarkedRelativeHilbertSpaces F M A q ×
        f1_CycleParametrization (Fin (4 ^ 2) → ℂ) B (f1_fibreClasses (F).univ frame)) :
    ∃ C : Set (Set B), C.Countable ∧
      (∀ Z ∈ C, IsClosedAnalytic (Fin (4 ^ 2) → ℂ) Z) ∧
        {m | wtr_WeilAlg ((F).univ m)} = ⋃₀ C :=
  markedPrintedSpread_of_hilbert F L mark hflat minimumDegree hGrowth M A q hqOrbit hRelative

/-- At the origin, the supplied algebraic moduli family has the specified boundary fibre.
Source: G34 v1.5, §2.2 and Lemma 6.1. -/
theorem boundaryModuliFibreAtOrigin {M : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [IsSeparated M.hom]
    {A : RelativeAbelianScheme M.left} {q : B → ComplexPoint M}
    (H : MarkedRelativeHilbertSpaces F M A q) :
    Nonempty ((b1_complexFiber A (q (⟨0, wtr_zero_mem 4⟩ : B))).total ≅
      ((F).univ (⟨0, wtr_zero_mem 4⟩ : B)).X) :=
  ⟨H.fibreIso ⟨0, wtr_zero_mem 4⟩⟩

/-- A class-only parametrization cannot be padded with an empty moduli base. The
origin of the actual period domain would have to map to a complex point there.
Source: G34 v1.5, §2.2. -/
theorem boundaryHilbertSpaces_reject_empty_base {M : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [IsSeparated M.hom]
    {A : RelativeAbelianScheme M.left} {q : B → ComplexPoint M}
    (_H : MarkedRelativeHilbertSpaces F M A q) :
    ¬ IsEmpty (ComplexPoint M) :=
  fun h ↦ h.false (q (⟨0, wtr_zero_mem 4⟩ : B))

/-- The section dimension and polynomial value on the projective line in degree one.
Source: G34 v1.5, Lemma 6.1, for the Hilbert polynomial convention. -/
theorem relativeHilbert_projectiveLine_twistOne :
    Module.finrank Γ(Spec (CommRingCat.of ℂ), ⊤)
        Γ((Scheme.Modules.pushforward (degreeProjectiveSpace 1).hom).obj
          (projectiveDegreeTwist 1 1), ⊤) = 2 ∧
      (Polynomial.X + 1 : Polynomial ℚ).eval 1 = 2 := by
  refine ⟨finrank_pushforwardProjectiveTwistSections ℂ 1 1, ?_⟩
  norm_num

/-- The zero dimension function of the empty subscheme cannot eventually agree
with the polynomial of the projective line.
Source: G34 v1.5, Lemma 6.1, for the fixed-polynomial condition. -/
theorem relativeHilbert_emptyFunction_reject_linePolynomial :
    ¬ ∃ N : ℕ, ∀ d ≥ N, (0 : ℚ) = (Polynomial.X + 1 : Polynomial ℚ).eval (d : ℚ) := by
  rintro ⟨N, h⟩
  have hN := h N le_rfl
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at hN
  have hnonneg : (0 : ℚ) ≤ (N : ℚ) := Nat.cast_nonneg N
  linarith

set_option maxHeartbeats 400000 in
/-- The empty ideal-family witness fails the projective line's polynomial over the complex test point.
Source: G34 v1.5, Lemma 6.1, for the fixed-polynomial condition. -/
theorem relativeHilbert_emptyIdeal_reject_linePolynomial :
    ¬ IsRelativeHilbertFamily (degreeProjectiveSpace 1).hom (𝟙 (Spec ↧ℂ))
      (projectiveDegreeTwist 1) (Polynomial.X + 1) ⊤ := by
  intro h
  apply relativeHilbert_emptyFunction_reject_linePolynomial
  let f := (degreeProjectiveSpace 1).hom
  let t : Spec ↧ℂ ⟶ Spec ↧ℂ := 𝟙 _
  let a := pullback.map f (t ≫ t) f t (𝟙 _) t (𝟙 _) (by simp [t]) (by simp [t])
  let J := (⊤ : (pullback f t).IdealSheafData).comap a
  let p := J.subschemeι ≫ pullback.snd f (t ≫ t)
  let j := J.subschemeι ≫ pullback.fst f (t ≫ t)
  have hJ : J = ⊤ := Scheme.IdealSheafData.comap_top _
  haveI : IsEmpty J.subscheme := by rw [hJ]; infer_instance
  obtain ⟨N, hN⟩ := h.2.2.2.2 ℂ t
  refine ⟨N, fun d hd ↦ ?_⟩
  let M := (Scheme.Modules.pushforward p).obj
    ((Scheme.Modules.pullback j).obj (projectiveDegreeTwist 1 d))
  haveI : Subsingleton Γ(M, ⊤) :=
    Module.subsingleton Γ(J.subscheme, p ⁻¹ᵁ ⊤)
      Γ((Scheme.Modules.pullback j).obj (projectiveDegreeTwist 1 d), p ⁻¹ᵁ ⊤)
  have hrank : (Module.finrank Γ(Spec ↧ℂ, ⊤) Γ(M, ⊤) : ℚ) =
      (Polynomial.X + 1 : Polynomial ℚ).eval (d : ℚ) := (hN d hd).2
  simpa only [Module.finrank_zero_of_subsingleton, Nat.cast_zero] using hrank

#print axioms relativeHilbert_emptyIdeal_reject_linePolynomial
#print axioms relativeHilbert_projectiveLine_twistOne
#print axioms relativeHilbert_emptyFunction_reject_linePolynomial
#print axioms boundaryMarkedSpread_of_relativeHilbertSpaces
#print axioms boundaryModuliFibreAtOrigin
#print axioms boundaryHilbertSpaces_reject_empty_base

end HodgeLean.Foundations.Program.G34Native
