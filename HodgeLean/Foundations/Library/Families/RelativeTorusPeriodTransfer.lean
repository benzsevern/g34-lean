module

public import HodgeLean.Adapters.LatticeClassHQDefs
public import HodgeLean.Foundations.Library.Topology.RationalSheafComparisonFunctorial

@[expose] public section

/-! # Transfer of a period marking along fibre homeomorphisms

For abelian varieties `X i` over `ℂ` indexed by `ι`, lattice markings `μ i : W ≃+ Λ(X i)` of
their S12 period lattices by one abelian group `W`, and homeomorphisms
`φ i : X_{i₀}(ℂ) ≃ₜ X_i(ℂ)` from one reference fibre, suppose each `φ i` carries the marking in
degree one: the periods of `φ_i^* x` at `μ i₀ w` are those of `x` at `μ i w`. Then every
transition `φ_i ∘ φ_{i'}⁻¹ : X_{i'}(ℂ) → X_i(ℂ)` carries the marking in degree one
(`relTorus_period_transfer`). The identity carries a marking to itself (`relTorus_period_refl`,
the concrete instance), and the identity never carries a marking to its negative at a nonzero
lattice vector (`relTorus_period_neg_false`, the falsifier).
Bodies here use `sheafPullback_comp` and `sheafPullback_id`. -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Topology.RationalSheafComparison (sheafPullback sheafPullback_comp sheafPullback_id)

namespace HodgeLean.Foundations.Library.Families

/-- **Transfer of a degree-one marking to transitions.** If every fibre homeomorphism `φ i` from the
reference fibre carries the marking in degree one, so does every transition
`(φ i').symm.trans (φ i)`. Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), §1.1
(`H¹(X, ℤ) = Hom(Λ, ℤ)`, citation not checked against the text); Bredon, Sheaf Theory, 2nd ed.
(1997), II.4 (functoriality of pullback, citation not checked against the text);
`sheafPullback_comp`. -/
theorem relTorus_period_transfer {ι : Type} (X : ι → Over (Spec (CommRingCat.of ℂ)))
    [∀ i, GrpObj (X i)] [∀ i, IsIntegral (X i).left] [∀ i, Smooth (X i).hom]
    [∀ i, IsProjective (X i).hom] {W : Type} [AddCommGroup W]
    (μ : ∀ i, W ≃+ abelianPeriodLattice (X i)) (i₀ : ι)
    (φ : ∀ i, ComplexPoint (X i₀) ≃ₜ ComplexPoint (X i))
    (hφ : ∀ i (x : HQ (X i) 1) (w : W),
      abelianPeriodEquiv (X i₀) (sheafPullback (TopCat.ofHom ⟨φ i, (φ i).continuous⟩) 1 x)
          (μ i₀ w) =
        abelianPeriodEquiv (X i) x (μ i w))
    (i i' : ι) (x : HQ (X i) 1) (w : W) :
    abelianPeriodEquiv (X i')
        (sheafPullback (TopCat.ofHom ⟨(φ i').symm.trans (φ i),
          ((φ i').symm.trans (φ i)).continuous⟩) 1 x) (μ i' w) =
      abelianPeriodEquiv (X i) x (μ i w) := by
  have hcomp : (TopCat.ofHom ⟨φ i', (φ i').continuous⟩ :
        TopCat.of (ComplexPoint (X i₀)) ⟶ TopCat.of (ComplexPoint (X i'))) ≫
      TopCat.ofHom ⟨(φ i').symm.trans (φ i), ((φ i').symm.trans (φ i)).continuous⟩ =
        TopCat.ofHom ⟨φ i, (φ i).continuous⟩ :=
    TopCat.ext fun y ↦ congrArg (φ i) ((φ i').symm_apply_apply y)
  have h := (sheafPullback_comp (TopCat.ofHom ⟨φ i', (φ i').continuous⟩)
    (TopCat.ofHom ⟨(φ i').symm.trans (φ i), ((φ i').symm.trans (φ i)).continuous⟩) 1 x).symm
  rw [hcomp] at h
  refine (hφ i' _ w).symm.trans ?_
  refine (congrArg (fun y ↦ abelianPeriodEquiv (X i₀) y (μ i₀ w)) h).trans ?_
  exact hφ i x w

/-- **Concrete instance.** The identity homeomorphism carries any marking to itself in degree
one.
Source: `sheafPullback_id`. -/
theorem relTorus_period_refl (X : Over (Spec (CommRingCat.of ℂ))) [GrpObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (x : HQ X 1)
    (l : abelianPeriodLattice X) :
    abelianPeriodEquiv X
        (sheafPullback (TopCat.ofHom ⟨Homeomorph.refl (ComplexPoint X),
          (Homeomorph.refl (ComplexPoint X)).continuous⟩) 1 x) l =
      abelianPeriodEquiv X x l := by
  have hid : (TopCat.ofHom ⟨Homeomorph.refl (ComplexPoint X),
      (Homeomorph.refl (ComplexPoint X)).continuous⟩ :
        TopCat.of (ComplexPoint X) ⟶ TopCat.of (ComplexPoint X)) = 𝟙 _ :=
    TopCat.ext fun _ ↦ rfl
  rw [hid]
  exact congrArg (fun y ↦ abelianPeriodEquiv X y l) (sheafPullback_id _ 1 x)

/-- **Falsifier.** The identity does not carry a marking to its negative at a nonzero lattice
vector: some degree-one class has a nonzero period there. Source: Birkenhake–Lange, Complex Abelian
Varieties, 2nd ed. (2004), §1.1 (citation not checked against the text); `abelianPeriodEquiv`,
`abelianLatticeBasis`. -/
theorem relTorus_period_neg_false (X : Over (Spec (CommRingCat.of ℂ))) [GrpObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (l : abelianPeriodLattice X)
    (hl : l ≠ 0) :
    ¬ ∀ x : HQ X 1, abelianPeriodEquiv X x l = abelianPeriodEquiv X x (-l) := by
  intro h
  obtain ⟨j, hj⟩ : ∃ j, (abelianLatticeBasis X).repr l j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hl
    apply (abelianLatticeBasis X).repr.injective
    ext j
    simpa using hcon j
  let f : abelianPeriodLattice X →+ ℚ :=
    (Int.castAddHom ℚ).comp ((abelianLatticeBasis X).coord j).toAddMonoidHom
  have h1 := h ((abelianPeriodEquiv X).symm f)
  rw [LinearEquiv.apply_symm_apply, map_neg] at h1
  have h2 : f l = 0 := by linarith
  have h3 : ((abelianLatticeBasis X).repr l j : ℚ) = 0 := h2
  exact hj (by exact_mod_cast h3)

end HodgeLean.Foundations.Library.Families
