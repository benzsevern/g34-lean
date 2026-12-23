module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPhiSlitTransportProofs
public import HodgeLean.Foundations.Program.G34Native.MarkedPhiCycleInputsProofs

/-! Implications from chart-piece compatibility, geometric cycle displacements and
normalized coordinate powers to the transport and sign inputs of the marked limit. -/

@[expose] public section

noncomputable section
open CategoryTheory
open scoped BigOperators Matrix TensorProduct UpperHalfPlane
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Foundations.Program.G34Native

/-- Compare continuation in each chart and across each slit on generating cycles.
The resulting comparison intertwines transport along concatenations of the chart pieces.
Source: Mathlib, `MorphismProperty.multiplicativeClosure` in CategoryTheory/MorphismProperty/Composition. -/
theorem path_comparison_of_chart_pieces
    {B C : Type*} [TopologicalSpace B] [Category C]
    (L M : FundamentalGroupoid B ⥤ C)
    (piece : MorphismProperty (FundamentalGroupoid B))
    (F : ∀ b : B, M.obj (FundamentalGroupoid.mk b) ⟶ L.obj (FundamentalGroupoid.mk b))
    (Cycle : B → C)
    (cycles : ∀ b, Cycle b ⟶ M.obj (FundamentalGroupoid.mk b))
    (hspan : ∀ b, Epi (cycles b))
    (hpiece : ∀ (b d : B) (p : Path.Homotopic.Quotient b d),
      piece (show FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d from p) →
      let a : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d := p
      cycles b ≫ (F b ≫ L.map a) = cycles b ≫ (M.map a ≫ F d))
    {b d : B} (p : Path.Homotopic.Quotient b d) (hp : piece.multiplicativeClosure
      (show FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d from p)) :
    let a : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d := p
    F b ≫ L.map a = M.map a ≫ F d :=
  path_comparison_of_chart_pieces_aux L M piece F Cycle cycles hspan hpiece p hp

example
    {B C : Type*} [TopologicalSpace B] [Category C]
    (L M : FundamentalGroupoid B ⥤ C)
    (piece : MorphismProperty (FundamentalGroupoid B))
    (F : ∀ b : B, M.obj (FundamentalGroupoid.mk b) ⟶ L.obj (FundamentalGroupoid.mk b))
    (Cycle : B → C)
    (cycles : ∀ b, Cycle b ⟶ M.obj (FundamentalGroupoid.mk b))
    (hspan : ∀ b, Epi (cycles b))
    (hpiece : ∀ (b d : B) (p : Path.Homotopic.Quotient b d),
      piece (show FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d from p) →
      let a : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d := p
      cycles b ≫ (F b ≫ L.map a) = cycles b ≫ (M.map a ≫ F d))
    {b d : B} (p : Path.Homotopic.Quotient b d) (hp : piece.multiplicativeClosure
      (show FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d from p)) :
    let a : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d := p
    F b ≫ L.map a = M.map a ≫ F d :=
  path_comparison_of_chart_pieces L M piece F Cycle cycles hspan hpiece p hp

/-- Compute each positive turn in one marking over the character field or its complex embedding from the fixed and displaced cycles.
The displacement of a lower cycle is a linear combination of upper cycles.
Source: G34 v1.5, Lemma 8.2 and Appendix A for the block data `g34b_X` and `g34b_N`.
The extension from cycles to all vectors uses Mathlib basis extensionality. -/
theorem marked_plumbing_positive_matrix_of_cycles
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ι : ParabolicK →+* K)
    (mark : (Fin 4 ⊕ Fin 4 → K) ≃ₗ[K] V)
    (A : Fin 17 → V →ₗ[K] V)
    (hfixed : ∀ j i, A j (mark (Pi.basisFun K (Fin 4 ⊕ Fin 4) (Sum.inl i))) =
      mark (Pi.basisFun K (Fin 4 ⊕ Fin 4) (Sum.inl i)))
    (hslide : ∀ j i, A j (mark (Pi.basisFun K (Fin 4 ⊕ Fin 4) (Sum.inr i))) -
      mark (Pi.basisFun K (Fin 4 ⊕ Fin 4) (Sum.inr i)) =
      ∑ k : Fin 4, ι (g34b_X j k i) • mark (Pi.basisFun K (Fin 4 ⊕ Fin 4) (Sum.inl k))) :
    ∀ j (x : Fin 4 ⊕ Fin 4 → K),
      mark.symm (A j (mark x)) =
        x + Sum.elim (Matrix.toLin' ((g34b_X j).map ι) (x ∘ Sum.inr)) 0 :=
  marked_plumbing_positive_matrix_of_cycles_aux ι mark A hfixed hslide

example
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ι : ParabolicK →+* K)
    (mark : (Fin 4 ⊕ Fin 4 → K) ≃ₗ[K] V)
    (A : Fin 17 → V →ₗ[K] V)
    (hfixed : ∀ j i, A j (mark (Pi.basisFun K (Fin 4 ⊕ Fin 4) (Sum.inl i))) =
      mark (Pi.basisFun K (Fin 4 ⊕ Fin 4) (Sum.inl i)))
    (hslide : ∀ j i, A j (mark (Pi.basisFun K (Fin 4 ⊕ Fin 4) (Sum.inr i))) -
      mark (Pi.basisFun K (Fin 4 ⊕ Fin 4) (Sum.inr i)) =
      ∑ k : Fin 4, ι (g34b_X j k i) • mark (Pi.basisFun K (Fin 4 ⊕ Fin 4) (Sum.inl k))) :
    ∀ j (x : Fin 4 ⊕ Fin 4 → K),
      mark.symm (A j (mark x)) =
        x + Sum.elim (Matrix.toLin' ((g34b_X j).map ι) (x ∘ Sum.inr)) 0 :=
  marked_plumbing_positive_matrix_of_cycles ι mark A hfixed hslide

/-- A chart given by normalized coordinate powers on the reference torus sends each boundary loop to
the corresponding power of the positive braid, with reversal under conjugation.
Source: G34 v1.5, Lemma 8.2 and Appendix A; the exponential covering in `boundary_loop`. -/
theorem marked_plumbing_signed_meridian
    (z₀ : Fin 17 → ℍ) (c : Fin 17 → ℕ) (rev : Bool)
    (f : C(boundary_punctured 17, {q : marked_plumbing_neighborhood // ∀ j, q.val j ≠ 0}))
    (hbase : f (boundary_cover 17 z₀) = marked_plumbing_basepoint)
    (hpower : ∀ (b : boundary_punctured 17),
      (∀ k : Fin 17, ‖b.val k‖ = ‖(boundary_cover 17 z₀).val k‖) →
      ∀ k : Fin 17,
        (f b).val.val k =
          (let u := b.val k / (boundary_cover 17 z₀).val k
           if rev then starRingEnd ℂ u else u) ^ c k) :
    ∀ j, markedPhiBoundaryBraid f hbase (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (boundary_loop z₀ j))) =
      (if rev then (markedPhiPositiveBraid j)⁻¹ else markedPhiPositiveBraid j) ^ c j :=
  marked_plumbing_signed_meridian_aux z₀ c rev f hbase hpower

/-- The based boundary braid induced by the explicit signed phase normalization.
Source: G34 v1.5, Lemma 8.2 and Appendix A; `markedPhiBoundaryBraid`. -/
def markedPhiReferenceTorusBraid (z₀ : Fin 17 → ℍ) (c : Fin 17 → ℕ) (rev : Bool) :
    FundamentalGroup (boundary_punctured 17) (boundary_cover 17 z₀) →*
      FundamentalGroup _ (marked_plumbing_configuration marked_plumbing_basepoint) :=
  let chart := markedPhiReferenceTorusPowerMap z₀ c rev
  markedPhiBoundaryBraid chart.val chart.property.1

/-- The explicit based braid sends each meridian to its signed plumbing power.
Source: `marked_plumbing_signed_meridian`. -/
theorem marked_phi_reference_torus_braid_meridian
    (z₀ : Fin 17 → ℍ) (c : Fin 17 → ℕ) (rev : Bool) (j : Fin 17) :
    markedPhiReferenceTorusBraid z₀ c rev (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (boundary_loop z₀ j))) =
      (if rev then (markedPhiPositiveBraid j)⁻¹ else markedPhiPositiveBraid j) ^ c j :=
  let chart := markedPhiReferenceTorusPowerMap z₀ c rev
  marked_plumbing_signed_meridian z₀ c rev chart.val chart.property.1 chart.property.2 j

#print axioms markedPhiReferenceTorusBraid
#print axioms marked_phi_reference_torus_braid_meridian

-- Radial normalization gives a reversed double turn even at the reference i.
set_option maxHeartbeats 400000 in
example :
    let z₀ : Fin 17 → ℍ := fun _ ↦ UpperHalfPlane.I
    ∃ (f : C(boundary_punctured 17, {q : marked_plumbing_neighborhood // ∀ j, q.val j ≠ 0}))
      (hbase : f (boundary_cover 17 z₀) = marked_plumbing_basepoint),
      ∀ j, markedPhiBoundaryBraid f hbase (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (boundary_loop z₀ j))) =
        (markedPhiPositiveBraid j)⁻¹ ^ (2 : ℕ) := by
  dsimp only
  let z₀ : Fin 17 → ℍ := fun _ ↦ UpperHalfPlane.I
  let r := boundary_cover 17 z₀
  let u := fun (b : boundary_punctured 17) (k : Fin 17) ↦ b.val k / r.val k
  have hne (b : boundary_punctured 17) (k : Fin 17) : b.val k ≠ 0 :=
    norm_pos_iff.mp (show 0 < ‖b.val k‖ from (b.property k).1)
  have hu (b : boundary_punctured 17) (k : Fin 17) : u b k ≠ 0 :=
    div_ne_zero (hne b k) (hne r k)
  let q := fun (b : boundary_punctured 17) (k : Fin 17) ↦
    (starRingEnd ℂ (u b k / (‖u b k‖ : ℂ))) ^ (2 : ℕ)
  have hnorm (b : boundary_punctured 17) (k : Fin 17) : ‖q b k‖ = 1 := by
    change ‖(starRingEnd ℂ (u b k / (‖u b k‖ : ℂ))) ^ (2 : ℕ)‖ = 1
    rw [norm_pow, Complex.norm_conj, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr (hu b k)), one_pow]
  let f : C(boundary_punctured 17, {q : marked_plumbing_neighborhood // ∀ j, q.val j ≠ 0}) :=
    ⟨fun b ↦ ⟨⟨q b, by
      apply Set.mem_iInter.mpr
      intro k
      change ‖q b k‖ < (1001 / 1000 : ℝ)
      rw [hnorm]
      norm_num⟩, fun k ↦ norm_pos_iff.mp (by rw [hnorm]; exact zero_lt_one)⟩, by
      refine (continuous_pi fun k ↦ ?_).subtype_mk _ |>.subtype_mk _
      have h : Continuous (fun b ↦ u b k) :=
        ((continuous_apply k).comp continuous_subtype_val).div_const _
      exact (Complex.continuous_conj.comp
        (h.div (Complex.continuous_ofReal.comp h.norm)
          (fun b ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hu b k))))).pow 2⟩
  have hbase : f r = marked_plumbing_basepoint := by
    apply Subtype.ext
    apply Subtype.ext
    funext k
    change q r k = 1
    dsimp only [q, u]
    rw [div_self (hne r k)]
    simp
  refine ⟨f, hbase, ?_⟩
  refine marked_plumbing_signed_meridian z₀ (fun _ ↦ 2) true f hbase ?_
  intro b htorus k
  have hunit : ‖u b k‖ = 1 := by
    change ‖b.val k / r.val k‖ = 1
    rw [norm_div, htorus k, div_self (norm_ne_zero_iff.mpr (hne r k))]
  change q b k = (starRingEnd ℂ (u b k)) ^ (2 : ℕ)
  dsimp only [q]
  rw [hunit, Complex.ofReal_one, div_one]

end HodgeLean.Foundations.Program.G34Native
