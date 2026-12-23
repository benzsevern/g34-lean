module

public import HodgeLean.Foundations.Motives.CorrespondenceInjectiveEtaleOrientation
public import HodgeLean.Foundations.Motives.CorrespondenceFibreContributionEmbeddingSquare
public import HodgeLean.Foundations.Motives.CorrespondenceSmoothEtaleContribution
public import HodgeLean.Foundations.Motives.CorrespondenceFiniteFibreCanonicalTransport
public import HodgeLean.Foundations.Motives.CorrespondenceEtaleGenericDegree

@[expose] public section

/-! # Original top-cycle transport from actual etale fibre neighbourhoods
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- An actual etale neighbourhood containing the whole original fibre
computes transport of the original global canonical top cycle. The degree
is that of the actual restricted map, with no orientation comparison premise.
Source: Fulton, Intersection Theory, §§1.4 and 19.1; Hatcher, Proposition 2.30. -/
theorem canonicalTopCycle_pushforward_of_etale_neighbourhood
    (X Y U V : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [IsSeparated U.hom]
    [LocallyOfFiniteType V.hom] [QuasiCompact V.hom] [IsSeparated V.hom]
    [IsIntegral U.left] [IsIntegral V.left] [Smooth U.hom] [Smooth V.hom]
    [T1Space (ComplexPoint U)]
    (n : ℕ) [SmoothOfRelativeDimension n X.hom] [SmoothOfRelativeDimension n Y.hom]
    [SmoothOfRelativeDimension n U.hom] [SmoothOfRelativeDimension n V.hom]
    (hX : dim X.left = n) (hY : dim Y.left = n)
    (f : X ⟶ Y) (g : U ⟶ V) [IsFinite g.left] [Etale g.left]
    (u : U ⟶ X) (v : V ⟶ Y) [Etale u.left] [Etale v.left]
    (hu : Function.Injective (Point.map u)) (hv : Function.Injective (Point.map v))
    (hcomm : u ≫ f = g ≫ v) (y : ComplexPoint V)
    (hfull : ∀ x : ComplexPoint X, Point.map f x = Point.map v y →
      ∃ z : ComplexPoint U, Point.map u z = x ∧ Point.map g z = y) :
    homologyMap ℚ (2 * n) (TopCat.ofHom (Point.continuousMap f))
      (canonicalTopCycle X n hX) =
      (a1p_degree g.left (genericPoint U.left) : ℚ) • canonicalTopCycle Y n hY := by
  letI : T2Space (ComplexPoint V) := HodgeLean.Foundations.Analytic.f4_t2Space V
  let A := (Point.map g) ⁻¹' {y}
  let B := (Point.map f) ⁻¹' {Point.map v y}
  have hc (z : ComplexPoint U) : Point.map f (Point.map u z) = Point.map v (Point.map g z) := by
    rw [← Point.map_comp_apply, hcomm, Point.map_comp_apply]
  have hA : A.Finite :=
    (HodgeLean.Foundations.Program.s2e_c1_finite_etale_analytic_cover U V g).2 y
  have hB : B.Finite := (hA.image (Point.map u)).subset (by
    intro x hx
    obtain ⟨z, hzx, hzy⟩ := hfull x hx
    exact ⟨z, hzy, hzx⟩)
  letI := hA.fintype
  letI := hB.fintype
  let φ : A → B := fun z => ⟨Point.map u z.val, (hc z.val).trans (congrArg (Point.map v) z.property)⟩
  have hφ : Function.Bijective φ := by
    constructor
    · intro z w h
      exact Subtype.ext (hu (congrArg Subtype.val h))
    · intro x
      obtain ⟨z, hzx, hzy⟩ := hfull x.val x.property
      exact ⟨⟨z, hzy⟩, Subtype.ext hzx⟩
  let E := Equiv.ofBijective φ hφ
  have hcTop : TopCat.ofHom (Point.continuousMap u) ≫ TopCat.ofHom (Point.continuousMap f) =
      TopCat.ofHom (Point.continuousMap g) ≫ TopCat.ofHom (Point.continuousMap v) := by
    ext z : 1
    exact hc z
  have hlocal (x : B) :
      relativeHomologyMap ℚ (2 * n)
        (fibreComplementPairMap (TopCat.ofHom (Point.continuousMap f)) (Point.map v y))
        (finiteSupportContribution (TopCat.of (ComplexPoint X)) B (Set.toFinite _) (2 * n) x
          (complexLocalOrientation X n x.val)) = complexLocalOrientation Y n (Point.map v y) := by
    rcases x with ⟨x, hx⟩
    obtain ⟨z, rfl, hzy⟩ := hfull x hx
    have hg : relativeHomologyMap ℚ (2 * n)
        (fibreComplementPairMap (TopCat.ofHom (Point.continuousMap g)) y)
        (finiteSupportContribution (TopCat.of (ComplexPoint U)) A hA (2 * n) ⟨z, hzy⟩
          (complexLocalOrientation U n z)) = complexLocalOrientation V n y := by
      subst y
      exact finite_etale_smooth_local_contribution U V n g z hA
    have hs := fibre_contribution_embedding_square
      (TopCat.ofHom (Point.continuousMap f)) (TopCat.ofHom (Point.continuousMap g))
      (TopCat.ofHom (Point.continuousMap u)) (TopCat.ofHom (Point.continuousMap v))
      hu hv hcTop y hA hB (2 * n) z hzy (complexLocalOrientation U n z)
    rw [injective_etale_complexLocalOrientation U X n u hu z] at hs
    change relativeHomologyMap ℚ (2 * n)
        (fibreComplementPairMap (TopCat.ofHom (Point.continuousMap f)) (Point.map v y))
        (finiteSupportContribution (TopCat.of (ComplexPoint X)) B hB (2 * n)
          ⟨Point.map u z, (hc z).trans (congrArg (Point.map v) hzy)⟩
          (complexLocalOrientation X n (Point.map u z))) =
      relativeHomologyMap ℚ (2 * n)
        (injectivePointPairMap (TopCat.ofHom (Point.continuousMap v)) hv y)
        (relativeHomologyMap ℚ (2 * n)
          (fibreComplementPairMap (TopCat.ofHom (Point.continuousMap g)) y)
          (finiteSupportContribution (TopCat.of (ComplexPoint U)) A hA (2 * n) ⟨z, hzy⟩
            (complexLocalOrientation U n z))) at hs
    rw [hg, injective_etale_complexLocalOrientation V Y n v hv y] at hs
    exact hs
  have ht := canonicalTopCycle_pushforward_of_finite_fibre_units X Y n hX hY f (Point.map v y) hlocal
  have hcard : Fintype.card B = Nat.card A := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_congr E).symm
  rw [hcard, finite_etale_complex_fibre_card_eq_generic_degree U V g y] at ht
  exact ht

end HodgeLean.Foundations.Motives
