module

public import HodgeLean.Foundations.Library.Hilbert.HilbertVanishingTwistDefs
public import HodgeLean.Foundations.Library.Hilbert.HilbertHighTwistSerre
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Noetherian
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeLean.Foundations.Library.Hilbert.HilbertVanishingTwistProofs

/-- Proofs for `highTwistVanishingDatum_exists` (sub-statement 3 of the U9 split): over an
affine open `U` of the locally Noetherian base, a flat family `Z` in the projective ambient
`A ×_S H` and an ideal `K` on `Z` have a high-twist datum. The charts of `Z_U ⊂ ℙᵈ_U` come from
`HilbertProjectiveChartsDefs` (`chartOpen`, `chartRingHom`, `chartIdeal`); finiteness, projectivity
and base change of `(R[x]/J)_m` from `chartIdeal_highTwist_baseChange`, and generation of `K` from
`chartIdeal_highTwist_generate`, at the larger of the two twists. -/
theorem highTwistVanishingDatum_exists_aux {S A H : Scheme.{0}} (p : A ⟶ S) [IsProjective p]
    (h : H ⟶ S) [IsLocallyNoetherian H] (Z : (pullback p h).IdealSheafData)
    (hflat : Flat (Z.subschemeι ≫ pullback.snd p h)) (K : Z.subscheme.IdealSheafData)
    (U : H.affineOpens) : Nonempty (HighTwistVanishingDatum p h Z K U) := by
  have hbc := chartIdeal_highTwist_baseChange p h Z hflat U
  obtain ⟨m₁, hm₁⟩ := hbc
  have hgen := chartIdeal_highTwist_generate p h Z K U
  obtain ⟨J', hJ', hle, m₂, hm₂⟩ := hgen
  have hfp := hm₁ (max m₁ m₂) (le_max_left _ _)
  obtain ⟨hfin, hproj, hbase⟩ := hfp
  exact ⟨{
    d := (chartPresentation p).ambientDimension
    m := max m₁ m₂
    J := chartIdeal p h Z U
    isHomogeneous_J := chartIdeal_isHomogeneous p h Z U
    J' := J'
    isHomogeneous_J' := hJ'
    le_J' := hle
    finite := hfin
    projective := hproj
    W := chartOpen p h Z U
    iSup_W := chartOpen_iSup p h Z U
    ψ := chartRingHom p h Z U
    ψ_C := fun i => chartRingHom_comp_C p h Z U i _
    ψ_X := chartRingHom_X_self p h Z U
    ψ_J := chartRingHom_of_mem_chartIdeal p h Z U
    baseChange_iff := hbase
    generate_iff := hm₂ (max m₁ m₂) (le_max_right _ _) }⟩

#print axioms highTwistVanishingDatum_exists_aux

end HodgeLean.Foundations.Library.Hilbert.HilbertVanishingTwistProofs
