module

public import HodgeLean.Foundations.Library.Curves.JacobianDeck
public import HodgeLean.Foundations.Library.Curves.JacobianDeckAssignment
public import HodgeLean.Foundations.Program.HurwitzPrym
public import HodgeLean.Foundations.Program.PrymFamilyAssemblyProofs
public import HodgeLean.Foundations.Program.PrymFamilyPositivityProofs
public import HodgeLean.Foundations.Program.LimitMixedHodgeBorSiegel

/-! # Deck invariance of the canonical polarization form of a curve's Jacobian

For a compact Riemann surface `C` with a holomorphic group action, the inverse-deck representation
`curveJacobianRepresentation C ha` on `H¹(J(C); ℚ)` preserves the rational Riemann form
`E_ω = polarizationForm` of the canonical class `b63g_modelClass … (curveIntersection C) …`.

The input is the lattice statement `b4_intersectionForm_invariant` (holomorphic automorphisms
preserve intersection numbers). It is carried to `H¹` through the row classes
`l ↦ P⁻¹ (Q (l, ·))`, on which `E_ω` is `Q` (`b63g4_polarizationForm_column_aux`), and which span
`H¹(J(C); ℚ)` because `Q` is unimodular (`b3_intersectionForm_bijective`).

Implication from `b4_intersectionForm_invariant`, `b63g4_polarizationForm_column_aux` and
`b3_intersectionForm_bijective`. -/
@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
open scoped Manifold ContDiff TensorProduct
namespace HodgeLean.Foundations
open Program Program.G34Native Symplectic
variable (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
  [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C] [CompactSpace C] [ConnectedSpace C]
variable {G : Type} [Group G] [MulAction G C]
variable (ha : ∀ g : G, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : C => g • x))
local instance : Module.Finite ℤ (b3_periodLattice ℂ C) := b3_periodLattice_finite (by simp)
local instance : Module.Free ℤ (b3_periodLattice ℂ C) := b3_periodLattice_free

/-- The row class of a period of `C` in `H¹(J(C); ℚ)`: the class whose periods are
`m ↦ curveIntersection C l m`. Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004),
§§1.1, 4.1 (citation not checked against the text); `b63g4_column`, `curveJacobian_mark`. -/
def curveJacobianRow (l : b3_periodLattice ℂ C) : HQ (curveJacobian C).X 1 :=
  b63g4_column (curveJacobian C).X
    (b63g_modelForm _ _ (b3_isWeightOne (Module.finrank_self ℂ)) (curveIntersection C)
      (curveIntersection_riemann C)) (curveJacobian_mark C l)

set_option maxHeartbeats 400000 in
/-- The marked characters of a row class are the intersection numbers.
Source: `b63g4_column`, `b63g_modelForm`, `curveJacobian_h1`. -/
theorem curveJacobianRow_h1 (l m : b3_periodLattice ℂ C) :
    curveJacobian_h1 C (curveJacobianRow C l) m = (curveIntersection C l m : ℚ) := by
  change abelianPeriodEquiv (curveJacobian C).X (curveJacobianRow C l)
    (curveJacobian_mark C m) = _
  simp only [curveJacobianRow, b63g4_column, AddMonoidHom.mk'_apply]
  erw [LinearEquiv.apply_symm_apply]
  show ((curveIntersection C ((curveJacobian_mark C).symm (curveJacobian_mark C l))
    ((curveJacobian_mark C).symm (curveJacobian_mark C m)) : ℤ) : ℚ) = _
  rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]

/-- The row class of `l` pairs with the period `m` to the intersection number `Q(l, m)`. -/
example (l m : b3_periodLattice ℂ C) :
    curveJacobian_h1 C (curveJacobianRow C l) m = (curveIntersection C l m : ℚ) :=
  curveJacobianRow_h1 C l m

set_option maxHeartbeats 400000 in
/-- The polarization form takes the value `curveIntersection C l m` on row classes.
Source: `b63g4_polarizationForm_column_aux`, `b63g_modelForm_riemann_aux`. -/
theorem curveJacobianRow_polarizationForm
    (hnd : IsNondegenerate (polarizationVec (torusCohomology_cupProductOf (curveJacobian C).X)
      (b63g_modelClass _ _ (b3_isWeightOne (Module.finrank_self ℂ)) (curveIntersection C)
        (curveIntersection_riemann C))))
    (l m : b3_periodLattice ℂ C) :
    polarizationForm (torusCohomology_cupProductOf (curveJacobian C).X) hnd
      (curveJacobianRow C l) (curveJacobianRow C m) = (curveIntersection C l m : ℚ) := by
  have h := b63g4_polarizationForm_column_aux (curveJacobian C).X
    (b63g_modelForm _ _ (b3_isWeightOne (Module.finrank_self ℂ)) (curveIntersection C)
      (curveIntersection_riemann C))
    (b63g_modelForm_riemann_aux _ _ (b3_isWeightOne (Module.finrank_self ℂ))
      (curveIntersection C) (curveIntersection_riemann C))
    (curveJacobian_mark C l) (curveJacobian_mark C m)
  refine h.trans ?_
  show ((curveIntersection C ((curveJacobian_mark C).symm (curveJacobian_mark C l))
    ((curveJacobian_mark C).symm (curveJacobian_mark C m)) : ℤ) : ℚ) = _
  rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]

set_option maxHeartbeats 400000 in
/-- The inverse deck representation moves row classes by the deck action on periods.
Source: `b4_intersectionForm_invariant`, `curveJacobianRow_h1`. -/
theorem curveJacobianRepresentation_row (g : G) (l : b3_periodLattice ℂ C) :
    curveJacobianRepresentation C ha g (curveJacobianRow C l) =
      curveJacobianRow C (b4_latticeAct ℂ g l) := by
  apply (curveJacobian_h1 C).injective
  change curveJacobian_h1 C ((curveJacobian_h1 C).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  ext m
  change curveJacobian_h1 C (curveJacobianRow C l) (b4_latticeAct ℂ g⁻¹ m) =
    curveJacobian_h1 C (curveJacobianRow C (b4_latticeAct ℂ g l)) m
  rw [curveJacobianRow_h1, curveJacobianRow_h1]
  have hinv : b4_latticeAct ℂ g (b4_latticeAct ℂ g⁻¹ m) = m := by
    rw [← AddMonoidHom.comp_apply, ← b4_latticeAct_mul ha, mul_inv_cancel, b4_latticeAct_one ha]
    rfl
  have h := b4_intersectionForm_invariant (Module.finrank_self ℂ) ha (curveIntersection C)
    (curveIntersection_spec C) g l (b4_latticeAct ℂ g⁻¹ m)
  rw [hinv] at h
  rw [h]

set_option maxHeartbeats 400000 in
/-- Row classes span `H¹(J(C); ℚ)`: every class is the combination
`x = ∑ᵢ xᵢ • row(lᵢ)` with `Q (lᵢ, ·)` the dual basis, by unimodularity of `Q`.
Source: `b3_intersectionForm_bijective`; Farkas–Kra, Riemann Surfaces, 2nd ed., Ch. III
(unimodularity of the intersection form, citation not checked against the text). -/
theorem curveJacobianRow_span :
    Submodule.span ℚ (Set.range (curveJacobianRow C)) = ⊤ := by
  let b := Module.Free.chooseBasis ℤ (b3_periodLattice ℂ C)
  have hbij := b3_intersectionForm_bijective (Module.finrank_self ℂ) (curveIntersection C)
    (curveIntersection_spec C)
  choose l hl using fun i => hbij.2 (b.coord i)
  refine eq_top_iff.2 fun x _ => ?_
  have hsum : ∀ (s : Finset (Module.Free.ChooseBasisIndex ℤ (b3_periodLattice ℂ C)))
      (f : Module.Free.ChooseBasisIndex ℤ (b3_periodLattice ℂ C) → (b3_periodLattice ℂ C →+ ℚ)) (m : b3_periodLattice ℂ C),
      (∑ i ∈ s, f i) m = ∑ i ∈ s, f i m := fun s f m => by
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, AddMonoidHom.add_apply, ih]
  have hx : x = ∑ i, (curveJacobian_h1 C x (b i)) • curveJacobianRow C (l i) := by
    apply (curveJacobian_h1 C).injective
    ext m
    rw [map_sum, hsum]
    simp only [map_smul, AddMonoidHom.smul_apply, curveJacobianRow_h1, hl, smul_eq_mul]
    conv_lhs => rw [← b.sum_repr m]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
    simp [b]
  rw [hx]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨l i, rfl⟩)

set_option maxHeartbeats 400000 in
/-- **The canonical polarization form of `J(C)` is deck invariant.** For the canonical class
`b63g_modelClass … (curveIntersection C) …` and every nondegeneracy witness, the inverse deck
representation preserves the rational Riemann form `E_ω`. Source: Birkenhake–Lange, Complex Abelian
Varieties, 2nd ed. (2004), §11.4 (automorphisms of `C` preserve the canonical polarization of
`J(C)`, citation not checked against the text); Farkas–Kra, Riemann Surfaces, 2nd ed., Ch. III
(citation not checked against the text); `b4_intersectionForm_invariant`. -/
theorem curveJacobian_polarizationForm_deck
    (hnd : IsNondegenerate (polarizationVec (torusCohomology_cupProductOf (curveJacobian C).X)
      (b63g_modelClass _ _ (b3_isWeightOne (Module.finrank_self ℂ)) (curveIntersection C)
        (curveIntersection_riemann C))))
    (g : G) (x y : HQ (curveJacobian C).X 1) :
    polarizationForm (torusCohomology_cupProductOf (curveJacobian C).X) hnd
        (curveJacobianRepresentation C ha g x) (curveJacobianRepresentation C ha g y) =
      polarizationForm (torusCohomology_cupProductOf (curveJacobian C).X) hnd x y := by
  let B := polarizationForm (torusCohomology_cupProductOf (curveJacobian C).X) hnd
  let R := curveJacobianRepresentation C ha g
  have hB : B.compl₁₂ R R = B := by
    refine LinearMap.ext_on_range (curveJacobianRow_span C) fun l => ?_
    refine LinearMap.ext_on_range (curveJacobianRow_span C) fun m => ?_
    simp only [LinearMap.compl₁₂_apply, R, B, curveJacobianRepresentation_row C ha,
      curveJacobianRow_polarizationForm]
    exact_mod_cast b4_intersectionForm_invariant (Module.finrank_self ℂ) ha (curveIntersection C)
      (curveIntersection_spec C) g l m
  exact LinearMap.congr_fun₂ hB x y

set_option maxHeartbeats 400000 in
/-- **The complexified canonical theta form of `J(C)` is deck invariant**, stated for the algebraic
deck endomorphisms `curveJacobianAlgebraicDeck` and for any class `η` equal to the canonical class
`b63g_modelClass … (curveIntersection C) …`. Source: Birkenhake–Lange, Complex Abelian Varieties,
2nd ed. (2004), §11.4 (citation not checked against the text);
`curveJacobian_polarizationForm_deck`, `curveJacobian_algebraicDeck_pullback`,
`e1bor_baseChange_isometry`. -/
theorem curveJacobian_deck_polarizationForm_baseChange {η : HQ (curveJacobian C).X 2}
    (hη : η = b63g_modelClass _ _ (b3_isWeightOne (Module.finrank_self ℂ)) (curveIntersection C)
        (curveIntersection_riemann C))
    (hnd : IsNondegenerate (polarizationVec (torusCohomology_cupProductOf (curveJacobian C).X) η))
    (g : G) (x y : ℂ ⊗[ℚ] HQ (curveJacobian C).X 1) :
    (polarizationForm (torusCohomology_cupProductOf (curveJacobian C).X) hnd).baseChange ℂ
        ((homPullback (curveJacobianAlgebraicDeck C ha g).hom 1).baseChange ℂ x)
        ((homPullback (curveJacobianAlgebraicDeck C ha g).hom 1).baseChange ℂ y) =
      (polarizationForm (torusCohomology_cupProductOf (curveJacobian C).X) hnd).baseChange ℂ
        x y := by
  subst hη
  refine e1bor_baseChange_isometry _ (fun a b => ?_) x y
  rw [curveJacobian_algebraicDeck_pullback C ha g]
  exact curveJacobian_polarizationForm_deck C ha hnd g a b

#print axioms curveJacobianRow
#print axioms curveJacobianRow_h1
#print axioms curveJacobianRow_polarizationForm
#print axioms curveJacobianRepresentation_row
#print axioms curveJacobianRow_span
#print axioms curveJacobian_polarizationForm_deck
#print axioms curveJacobian_deck_polarizationForm_baseChange
end HodgeLean.Foundations
