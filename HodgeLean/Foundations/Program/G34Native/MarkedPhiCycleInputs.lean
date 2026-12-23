module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPhiCycleInputsProofs

/-! Implications from open chart coverage, from normalized coordinate phases,
and from rational fibre comparison on the boundary meridians. -/

@[expose] public section

noncomputable section
open CategoryTheory
open scoped Matrix UpperHalfPlane
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

set_option maxHeartbeats 400000 in
/-- An open cover whose internal paths are chart pieces generates every path class.
Source: Hatcher, Algebraic Topology, §1.2, proof of van Kampen;
`Path.Homotopic.subpath_trans_subpath` and finite subdivision of the interval. -/
theorem path_mem_multiplicativeClosure_of_open_cover
    {B I : Type*} [TopologicalSpace B] (U : I → TopologicalSpace.Opens B)
    (hcover : ∀ b : B, ∃ i, b ∈ U i)
    (piece : MorphismProperty (FundamentalGroupoid B))
    (hchart : ∀ {b d : B} (p : Path b d),
      (∃ i, ∀ t, p t ∈ U i) →
        piece (show FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d from
          Path.Homotopic.Quotient.mk p)) :
    ∀ {b d : B} (p : Path.Homotopic.Quotient b d),
      piece.multiplicativeClosure
        (show FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d from p) :=
  path_mem_multiplicativeClosure_of_open_cover_aux U hcover piece hchart

set_option maxHeartbeats 400000 in
example
    {B I : Type*} [TopologicalSpace B] (U : I → TopologicalSpace.Opens B)
    (hcover : ∀ b : B, ∃ i, b ∈ U i)
    (piece : MorphismProperty (FundamentalGroupoid B))
    (hchart : ∀ {b d : B} (p : Path b d),
      (∃ i, ∀ t, p t ∈ U i) →
        piece (show FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d from
          Path.Homotopic.Quotient.mk p)) :
    ∀ {b d : B} (p : Path.Homotopic.Quotient b d),
      piece.multiplicativeClosure
        (show FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d from p) :=
  path_mem_multiplicativeClosure_of_open_cover U hcover piece hchart

set_option maxHeartbeats 400000 in
/-- The phase of each normalized boundary coordinate defines a based plumbing map
whose signed powers agree with the normalized coordinate powers on the reference torus.
Source: G34 v1.5, Lemma 8.2 and Appendix A; `marked_plumbing_neighborhood`. -/
theorem marked_plumbing_reference_torus_power_map
    (z₀ : Fin 17 → ℍ) (c : Fin 17 → ℕ) (rev : Bool) :
    ∃ (f : C(boundary_punctured 17,
        {q : marked_plumbing_neighborhood // ∀ k, q.val k ≠ 0})),
      f (boundary_cover 17 z₀) = marked_plumbing_basepoint ∧
      ∀ (b : boundary_punctured 17),
        (∀ k : Fin 17, ‖b.val k‖ = ‖(boundary_cover 17 z₀).val k‖) →
        ∀ k : Fin 17,
          (f b).val.val k =
            (let u := b.val k / (boundary_cover 17 z₀).val k
             if rev then starRingEnd ℂ u else u) ^ c k :=
  marked_plumbing_reference_torus_power_map_aux z₀ c rev

set_option maxHeartbeats 400000 in
example
    (z₀ : Fin 17 → ℍ) (c : Fin 17 → ℕ) (rev : Bool) :
    ∃ (f : C(boundary_punctured 17,
        {q : marked_plumbing_neighborhood // ∀ k, q.val k ≠ 0})),
      f (boundary_cover 17 z₀) = marked_plumbing_basepoint ∧
      ∀ (b : boundary_punctured 17),
        (∀ k : Fin 17, ‖b.val k‖ = ‖(boundary_cover 17 z₀).val k‖) →
        ∀ k : Fin 17,
          (f b).val.val k =
            (let u := b.val k / (boundary_cover 17 z₀).val k
             if rev then starRingEnd ℂ u else u) ^ c k :=
  marked_plumbing_reference_torus_power_map z₀ c rev

set_option maxHeartbeats 400000 in
/-- Comparing the full rational transport on the coordinate meridians determines its
comparison on every based loop of the punctured polydisc.
Source: Hatcher, Algebraic Topology, Proposition 1.12; `boundary_loop_product`
and `boundary_product_loop_factorization`. -/
theorem boundary_based_matrix_action_of_meridians
    {G I K : Type} [Group G] [Fintype I] [DecidableEq I] [Field K] [Algebra ℚ K]
    (n : ℕ) (z₀ : Fin n → ℍ) (L : d1_LocalSystem (boundary_punctured n))
    (β : FundamentalGroup (boundary_punctured n) (boundary_cover n z₀) →* G)
    (R : G →* Matrix I I K)
    (e : L.fiber (boundary_cover n z₀) ≃ₗ[ℚ] (I → K))
    (hmeridian : ∀ j x,
      e (L.transport (Path.Homotopic.Quotient.mk (boundary_loop z₀ j)) x) =
        Matrix.toLin' (R (β (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (boundary_loop z₀ j))))⁻¹) (e x)) :
    ∀ (g : FundamentalGroup (boundary_punctured n) (boundary_cover n z₀)) x,
      e (L.transport (FundamentalGroup.toPath g) x) =
        Matrix.toLin' (R (β g)⁻¹) (e x) :=
  boundary_based_matrix_action_of_meridians_aux n z₀ L β R e hmeridian

set_option maxHeartbeats 400000 in
example
    {G I K : Type} [Group G] [Fintype I] [DecidableEq I] [Field K] [Algebra ℚ K]
    (n : ℕ) (z₀ : Fin n → ℍ) (L : d1_LocalSystem (boundary_punctured n))
    (β : FundamentalGroup (boundary_punctured n) (boundary_cover n z₀) →* G)
    (R : G →* Matrix I I K)
    (e : L.fiber (boundary_cover n z₀) ≃ₗ[ℚ] (I → K))
    (hmeridian : ∀ j x,
      e (L.transport (Path.Homotopic.Quotient.mk (boundary_loop z₀ j)) x) =
        Matrix.toLin' (R (β (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (boundary_loop z₀ j))))⁻¹) (e x)) :
    ∀ (g : FundamentalGroup (boundary_punctured n) (boundary_cover n z₀)) x,
      e (L.transport (FundamentalGroup.toPath g) x) =
        Matrix.toLin' (R (β g)⁻¹) (e x) :=
  boundary_based_matrix_action_of_meridians n z₀ L β R e hmeridian

end HodgeLean.Foundations.Program.G34Native
