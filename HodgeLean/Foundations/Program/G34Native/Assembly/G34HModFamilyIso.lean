module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34HModFamilyIsoDefs
public import HodgeLean.Foundations.Library.Families.RelativeTorusTrivializationDefs

/-! # H-mod family comparison from a trivialization and the data condition

`g34HModFamilyFibreIso_of_trivialization`: for H-mod data `(M, relativeA, q, fibreIso)`, a
trivialization `Φ` of the pulled-back family `B ×_{M(ℂ)} A(ℂ)` with fibre transports `φ m`, and
the data condition `G34FibreIsoMarked` for `φ`, the consumer proposition
`G34PDBridge.G34HModFamilyFibreIso` holds, with `θ m = g34FibreTransport m ∘ g34TorusFrame origin`.
It is an implication from the trivialization and the data condition; neither is asserted here
(the trivialization is the library statement `relTorus_pullback_trivialization`, the data
condition is a property of the H-mod data, open with them). -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Adapters
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Hilbert.FlatFamilyFibreClassProps (homeoHom)

namespace HodgeLean.Foundations.Program.G34Native

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)
local notation "FixedPeriods" =>
  b2_constLocalSystem B (weil_period_Lattice (Fin 4 ⊕ Fin 4))
local notation "FixedDual" => b2b_dualLocalSystem FixedPeriods
local macro "FixedMarkings" : term =>
  `(weilPeriodIntegralMarking 3 1 (by norm_num) (F).univ boundary_g34_universalFamily_fibres)

namespace G34HModFamilyIso

/-- The library fibre inclusion is the bridge's.
Source: `relTorus_fibreIncl`, `G34PDBridge.fibreIncl` (same bodies). -/
theorem fibreIncl_eq (M : Over (Spec (CommRingCat.of ℂ)))
    (relativeA : RelativeAbelianScheme M.left) :
    Library.Families.relTorus_fibreIncl M relativeA = G34PDBridge.fibreIncl M relativeA := rfl

/-- The G34 period domain is contractible: it is convex and contains `0`.
Source: `wtr_domain_coe`, `wtr_periodSet_convex`; Mathlib `Convex.contractibleSpace`. -/
theorem contractibleSpace_domain : ContractibleSpace B := by
  have hconv : Convex ℝ (wtr_Domain 4 : Set (Fin (4 ^ 2) → ℂ)) := by
    rw [wtr_domain_coe]
    exact wtr_periodSet_convex 4
  exact hconv.contractibleSpace ⟨0, wtr_zero_mem 4⟩

set_option maxHeartbeats 400000 in
/-- The degree-one marking at `m'` of a class whose periods at the fixed integral marking are those
of `v` at `m` is the marking of `v` at `m`, transported along the fixed dual system.
Source: `TopBetti.ingredients_periods`, `b2b_dualTransport_const`, `abelianPeriodEquiv`. -/
theorem degreeOneMark_eq_of_periods {m m' : B} (γ : Path.Homotopic.Quotient m m')
    (w : HQ ((F).univ m').X 1) (v : HQ ((F).univ m).X 1)
    (hf : ∀ l : weil_period_Lattice (Fin 4 ⊕ Fin 4),
      abelianPeriodEquiv ((F).univ m').X w (FixedMarkings m' l) =
        abelianPeriodEquiv ((F).univ m).X v (FixedMarkings m l)) :
    topBettiDegreeOneMark m' w = (FixedDual).transport γ (topBettiDegreeOneMark m v) := by
  rw [topBettiDegreeOneMark, topBettiDegreeOneMark, LinearEquiv.symm_apply_eq]
  apply (abelianPeriodEquiv ((F).univ m').X).injective
  ext lam
  obtain ⟨l, rfl⟩ := (FixedMarkings m').surjective lam
  refine (hf l).trans ?_
  have h1 := TopBetti.ingredients_periods m'
    ((FixedDual).transport γ ((TopBetti.ingredients.compare m).symm v)) l
  have h3 := congrArg (fun φ : b2b_dual ((FixedPeriods).fiber m') ↦ φ l) (b2b_dualTransport_const (weil_period_Lattice (Fin 4 ⊕ Fin 4))
    γ ((TopBetti.ingredients.compare m).symm v))
  have h2 := TopBetti.ingredients_periods m ((TopBetti.ingredients.compare m).symm v) l
  rw [LinearEquiv.apply_symm_apply] at h2
  exact h2.trans (h3.symm.trans h1.symm)

set_option maxHeartbeats 400000 in
/-- The degree-one marking at `m'` of a class pulled back along a homeomorphism that carries the
fixed integral period marking is the marking at `m`, transported along the fixed dual system.
Source: `degreeOneMark_eq_of_periods`. -/
theorem degreeOneMark_of_periods {m m' : B} (γ : Path.Homotopic.Quotient m m')
    (f : ComplexPoint ((F).univ m').X ≃ₜ ComplexPoint ((F).univ m).X) (v : HQ ((F).univ m).X 1)
    (hf : ∀ l : weil_period_Lattice (Fin 4 ⊕ Fin 4),
      abelianPeriodEquiv ((F).univ m').X
          (HodgeLean.Topology.RationalSheafComparison.sheafPullback (homeoHom f) 1 v)
          (FixedMarkings m' l) =
        abelianPeriodEquiv ((F).univ m).X v (FixedMarkings m l)) :
    topBettiDegreeOneMark m'
        (HodgeLean.Topology.RationalSheafComparison.sheafPullback (homeoHom f) 1 v) =
      (FixedDual).transport γ (topBettiDegreeOneMark m v) :=
  degreeOneMark_eq_of_periods γ _ v hf

set_option maxHeartbeats 400000 in
/-- **H-mod family comparison from a trivialization (G34 instance).** A trivialization `Φ` of the
pulled-back family over `B` with fibre transports `φ`, together with the data condition
`G34FibreIsoMarked` for `φ`, gives `G34HModFamilyFibreIso` at the same data. Source: G34 v1.5
(weil-qsqrt3-v1.5.tex), §6, Lemma 6.1 (lem:locus, TeX l.352-362; the family `A` over `M` and its
pullback; checked against source); Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), §1.1
(citation not checked against the text); `relTorus_period_transfer`, `degreeOneMark_of_periods`,
`g34TorusFrame`. -/
theorem g34HModFamilyFibreIso_of_trivialization (M : Over (Spec (CommRingCat.of ℂ)))
    (relativeA : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (fibreIso : ∀ m : B, (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X)
    (φ : ∀ m : B, ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
      ComplexPoint (b1_complexFiber relativeA (q m)).total)
    (Φ : B × ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
      {x : B × ComplexPoint (Over.mk (relativeA.total.hom ≫ M.hom)) //
        Point.map (G34PDBridge.totalProj M relativeA) x.2 = q x.1})
    (hΦ : ∀ m y, (Φ (m, y)).1 = (m, G34PDBridge.fibreIncl M relativeA (q m) (φ m y)))
    (hMarked : G34FibreIsoMarked M relativeA q fibreIso φ) :
    G34PDBridge.G34HModFamilyFibreIso M relativeA q fibreIso := by
  refine ⟨fun m ↦ (g34TorusFrame origin).trans (g34FibreTransport M relativeA q fibreIso φ m),
    (Homeomorph.prodCongr (Homeomorph.refl B)
      ((g34TorusFrame origin).trans (Point.isoMapHomeomorph (fibreIso origin).symm))).trans Φ,
    ?_, ?_⟩
  · intro m x
    change (Φ (m, Point.map (fibreIso origin).inv (g34TorusFrame origin x))).1 = _
    rw [hΦ]
    refine Prod.ext rfl (congrArg (G34PDBridge.fibreIncl M relativeA (q m)) ?_)
    change φ m (Point.map (fibreIso origin).inv (g34TorusFrame origin x)) =
      Point.map (fibreIso m).inv (Point.map (fibreIso m).hom
        (φ m (Point.map (fibreIso origin).inv (g34TorusFrame origin x))))
    rw [← Point.map_comp_apply, Iso.hom_inv_id, Point.map_id]
  · intro m m' γ v
    have hhom : ((g34TorusFrame origin).trans (g34FibreTransport M relativeA q fibreIso φ m')).symm.trans
        ((g34TorusFrame origin).trans (g34FibreTransport M relativeA q fibreIso φ m)) =
        (g34FibreTransport M relativeA q fibreIso φ m').symm.trans
          (g34FibreTransport M relativeA q fibreIso φ m) :=
      Homeomorph.ext fun y ↦ by simp
    rw [hhom]
    exact degreeOneMark_of_periods γ _ v fun l ↦
      Library.Families.relTorus_period_transfer (fun m : B ↦ ((F).univ m).X) FixedMarkings origin
        (g34FibreTransport M relativeA q fibreIso φ) hMarked m m' v l

end G34HModFamilyIso

end HodgeLean.Foundations.Program.G34Native
