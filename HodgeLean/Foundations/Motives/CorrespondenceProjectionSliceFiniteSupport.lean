module

public import HodgeLean.Foundations.Motives.CorrespondenceProjectionSupportFibreCardinality
public import HodgeLean.Foundations.Motives.CorrespondenceCompressedNormalDiskSupport
public import HodgeLean.Foundations.Motives.CorrespondenceCompressedNormalDiskCenter
public import HodgeLean.Foundations.Motives.CorrespondenceFiniteSliceSupport

@[expose] public section

/-! # Exact finite supports for the original compressed projection slices
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open HodgeLean.Adapters AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Every original compressed projection slice off the algebraic boundary
has an exact finite support of the original residue degree. Its normal
coordinates are zero and its ambient points are retained literally.
Source: Fulton, Intersection Theory, §1.4 and Proposition 7.1. -/
theorem projection_prime_compressed_slice_finite_support_off_boundary
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (w : (gagam_product X Y).left)
    (hdeg : a1p_degree (CartesianMonoidalCategory.snd X Y).left w ≠ 0) :
    let Γ := a3b4_cycleSupport (gagam_product X Y).hom
      (Function.locallyFinsuppWithin.single w (1 : ℚ))
    let T := (complexPointProdHomeomorph X Y) '' Γ
    let S := a3b4_cycleSupport Y.hom (Function.locallyFinsuppWithin.single
      ((CartesianMonoidalCategory.snd X Y).left w) (1 : ℚ))
    ∃ B : Closeds Y.left,
      (B : Set Y.left) ⊆ closure ({(CartesianMonoidalCategory.snd X Y).left w} : Set Y.left) ∧
      (CartesianMonoidalCategory.snd X Y).left w ∉ B ∧
      ∀ (hTS : ∀ a ∈ T, a.2 ∈ S) (x : ComplexPoint Y), x ∈ S → x.underlying ∉ B →
      ∀ (r p : ℕ)
      (e : OpenPartialHomeomorph (ComplexPoint Y) ((Fin r → ℂ) × (Fin p → ℂ)))
      (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
      (hx : x ∈ e.source) (hx0 : (e x).2 = 0)
      (V : Set (Fin p → ℂ)) (hV : ∀ v ∈ V, ((e x).1, v) ∈ e.target)
      (ρ : ℝ) (hρ : 0 < ρ) (hball : Metric.ball (0 : Fin p → ℂ) ρ ⊆ V),
      let D := compressedNormalDiskMap r p e S hS x V hV ρ hρ hball
      let F := fun z : ComplexPoint X × (Fin p → ℂ) =>
        (complexPointProdHomeomorph X Y).symm (z.1, D z.2)
      ∃ A : Finset (ComplexPoint X × (Fin p → ℂ)),
        (∀ z, F z ∈ Γ ↔ z ∈ A) ∧ (∀ z ∈ A, z.2 = 0) ∧
        A.card = a1p_degree (CartesianMonoidalCategory.snd X Y).left w := by
  dsimp only
  obtain ⟨B, hB, hwB, hcard⟩ := projection_prime_support_fibre_cardinality_off_boundary X Y w hdeg
  refine ⟨B, hB, hwB, ?_⟩
  intro hTS x hxS hxB r p e hS hx hx0 V hV ρ hρ hball
  let Γ := a3b4_cycleSupport (gagam_product X Y).hom
    (Function.locallyFinsuppWithin.single w (1 : ℚ))
  let T := (complexPointProdHomeomorph X Y) '' Γ
  let S := a3b4_cycleSupport Y.hom (Function.locallyFinsuppWithin.single
    ((CartesianMonoidalCategory.snd X Y).left w) (1 : ℚ))
  let D := compressedNormalDiskMap r p e S hS x V hV ρ hρ hball
  let F := fun z : ComplexPoint X × (Fin p → ℂ) =>
    (complexPointProdHomeomorph X Y).symm (z.1, D z.2)
  have hpre : F ⁻¹' Γ = {a : ComplexPoint X | (a, x) ∈ T} ×ˢ ({0} : Set (Fin p → ℂ)) := by
    have hc := compressedNormalDiskMap_product_support_preimage r p e S hS x hx hx0
      V hV ρ hρ hball T hTS
    rw [← hc]
    ext z
    change (complexPointProdHomeomorph X Y).symm (z.1, D z.2) ∈ Γ ↔ (z.1, D z.2) ∈ T
    exact (Set.mem_image_equiv (S := Γ) (f := (complexPointProdHomeomorph X Y).toEquiv)
      (x := (z.1, D z.2))).symm
  have hzero : ∀ z, F z ∈ Γ → z.2 = 0 := by
    intro z hz
    exact ((Set.ext_iff.mp hpre z).mp hz).2
  have hD0 : D 0 = x := compressedNormalDiskMap_zero r p e S hS x hx hx0 V hV ρ hρ hball
  have hsets : {a : ComplexPoint X | F (a, 0) ∈ Γ} =
      {a : ComplexPoint X | (a, x) ∈ T} := by
    ext a
    change (complexPointProdHomeomorph X Y).symm (a, D 0) ∈ Γ ↔ _
    rw [hD0]
    exact (Set.mem_image_equiv (f := (complexPointProdHomeomorph X Y).toEquiv)).symm
  have hc := hcard x hxS hxB
  have hfinite : {a : ComplexPoint X | F (a, 0) ∈ Γ}.Finite := by
    rw [hsets]
    letI := Nat.finite_of_card_ne_zero (hc.trans_ne hdeg)
    exact Set.toFinite _
  obtain ⟨A, hA, hA0, hAc⟩ := finite_slice_support 0 F Γ hzero hfinite
  refine ⟨A, hA, hA0, ?_⟩
  rw [hsets] at hAc
  exact hAc.trans hc

example : ∃ A : Finset (Fin 3 × Unit), A.card = 3 ∧ A.card ≠ 0 := by
  obtain ⟨A, _, _, hA⟩ := finite_slice_support () id (Set.univ : Set (Fin 3 × Unit))
    (fun z _ => Subsingleton.elim _ _) (Set.toFinite _)
  have hcard : A.card = 3 := by simpa [Nat.card_eq_fintype_card] using hA
  exact ⟨A, hcard, by omega⟩

end HodgeLean.Foundations.Motives
