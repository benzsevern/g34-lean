module

public import HodgeLean.Foundations.Library.Semialgebraic.CompatibleTriangulation
public import HodgeLean.Foundations.Library.Semialgebraic.SchoenCyclePairDeformationTransport

@[expose] public section

/-! # Deformation neighbourhoods of compact Boolean pair realizations
-/
noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory Topology
open HodgeLean.Foundations.Program
namespace HodgeLean.Foundations.Motives

/-- An exact Boolean realization of a compact pair supplies an actual open
neighbourhood, retraction and homotopy fixing its specified subspace.
Source: Rourke and Sanderson (1972), Chapter 3; Coste (2002), Theorem 4.4. -/
theorem boolean_pair_neighbourhood_deformation
    (X : TopCat.{0}) [CompactSpace X] (A : Set X) (hA : IsClosed A)
    {n : ℕ} (f b : s2v_t11b_Formula n) (h : X ≃ₜ f.realize)
    (hmark : ∀ x : X, x ∈ A ↔ (h x).val ∈ b.realize) :
    let Q := TopPair.ofSubset (X := X) A
    ∃ (U : TopCat.{0}) (j : Q.snd ⟶ U) (k : U ⟶ Q.fst),
      j ≫ k = Q.map ∧ IsOpenEmbedding k ∧
      ∃ q : U ⟶ Q.snd, j ≫ q = 𝟙 Q.snd ∧
        ∃ H : TopCat.Homotopy (𝟙 U) (q ≫ j),
          ∀ (t : unitInterval) (a : Q.snd), H (t, j a) = j a := by
  classical
  letI : CompactSpace f.realize := h.compactSpace
  have hf : IsCompact f.realize := isCompact_iff_compactSpace.mpr inferInstance
  have hmark' (y : f.realize) : y.val ∈ b.realize ↔ h.symm y ∈ A := by
    simpa only [h.apply_symm_apply] using (hmark (h.symm y)).symm
  have hb : IsClosed (Subtype.val ⁻¹' b.realize : Set f.realize) := by
    have he : (Subtype.val ⁻¹' b.realize : Set f.realize) = h.symm ⁻¹' A := by
      ext y
      exact hmark' y
    rw [he]
    exact hA.preimage h.symm.continuous
  let P := TopPair.ofSubset (X := TopCat.of f.realize) (Subtype.val ⁻¹' b.realize)
  let Q := TopPair.ofSubset (X := X) A
  let eX : P.fst ≅ Q.fst := TopCat.isoOfHomeo h.symm
  let eA : P.snd ≅ Q.snd := TopCat.isoOfHomeo (h.symm.subtype hmark')
  have hsquare : P.map ≫ eX.hom = eA.hom ≫ Q.map := rfl
  obtain ⟨U, j, k, hfactor, hk, q, hq, H, hfixed⟩ :=
    Semialgebraic.CompatibleTriangulation.compact_pair_neighbourhood_deformation f b hf hb
  obtain ⟨j', k', hfactor', hk', q', hq', H', hfixed'⟩ :=
    Semialgebraic.CompatibleTriangulation.Helpers.s2e_pair_neighbourhood_deformation_transport
      P Q eX eA hsquare U j k hfactor hk q hq H hfixed
  exact ⟨U, j', k', hfactor', hk', q', hq', H', hfixed'⟩

#print axioms boolean_pair_neighbourhood_deformation
end HodgeLean.Foundations.Motives
