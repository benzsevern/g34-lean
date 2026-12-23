module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisedAbelianScheme
public import HodgeLean.Ported.FLT.Definitions.Def_CerednikDrinfeld_QMModuli
public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawTranslate
public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawKernel
import all HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftStabilizerRank
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftStabilizerTorsion
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_exists_isPullback
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_coe_nsmul_eq_comp_schemeNsmul
meta import Batteries.Tactic.OpenPrivate

/-! # Geometric torsion of a closed polarization stabilizer

The fibrewise degree and the inherited group law imply annihilation on the universal
point of every geometric fibre.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open GoodReductionJacobian NeronModelInfra CerednikDrinfeld.QM

universe u

namespace HodgeLean.Foundations.Library.Families.RelativeAbelianStabilizerFibres

open private stabilizer_iff_of_isPullback
  from HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftStabilizerRank

public theorem geometric_stabilizer_factors_through_d_sq_torsion_aux
    {g d n : ℕ} {B : Type}
    [CommRing B] [IsNoetherianRing B] (X : PolarisedAbelianScheme g d n B)
    {K : Scheme.{0}} (i : K ⟶ X.A) (hi : IsClosedImmersion i)
    (hrep : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B))
      (x : SchemeHomOver t X.f),
      (∃ j : T ⟶ K, j ≫ i = x.1) ↔ X.L.IsInStabilizer X.pol t x)
    {k : Type} [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of B)) :
    ∃ j : pullback (i ≫ X.f) s ⟶ X.L.schemeKer (d ^ 2),
      j ≫ pullback.fst (X.L.schemeNsmul (d ^ 2)) (X.L.one (𝟙 (Spec (CommRingCat.of B)))).1 =
        pullback.fst (i ≫ X.f) s ≫ i := by
  let σ := (Spec.preimage s).hom
  have hs : Spec.map (CommRingCat.ofHom σ) = s := by
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  obtain ⟨Y, a, ha, hmul, -, ⟨ePol⟩⟩ := X.exists_isPullback σ
  letI : IsClosedImmersion i := hi
  let j := pullback.snd i a
  let p := pullback.fst i a
  let q := j ≫ Y.f
  have hj : IsPullback p j i a := IsPullback.of_hasPullback i a
  have hp : IsPullback p q (i ≫ X.f) s := by
    rw [← hs]
    exact hj.paste_vert ha
  let φ {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of k)} (y : SchemeHomOver t Y.f) :
      SchemeHomOver (t ≫ Spec.map (CommRingCat.ofHom σ)) X.f :=
    ⟨y.1 ≫ a, by rw [Category.assoc, ha.w, ← Category.assoc, y.2]⟩
  have hrepY {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)) (y : SchemeHomOver t Y.f) :
      (∃ l : T ⟶ pullback i a, l ≫ j = y.1) ↔ Y.L.IsInStabilizer Y.pol t y := by
    rw [stabilizer_iff_of_isPullback X Y σ a ha hmul ePol t y, ← hrep]
    constructor
    · rintro ⟨l, hl⟩
      exact ⟨l ≫ p, by rw [Category.assoc, hj.w, ← Category.assoc, hl]⟩
    · rintro ⟨l, hl⟩
      exact ⟨pullback.lift l y.1 hl, pullback.lift_snd _ _ _⟩
  obtain ⟨hfin, hrank⟩ :=
    WeilModuliSmallLiftStabilizerRank.isFinite_finrank_of_flat_stabilizer Y j inferInstance hrepY
  have hflat : Flat q := inferInstance
  obtain ⟨G, hcomm, hGmul, hGone⟩ :=
    WeilModuliSmallLiftStabilizerTorsion.exists_relativeGroupLaw_of_polarisation_stabilizer
      Y j inferInstance hrepY
  let u : SchemeHomOver q q := ⟨𝟙 _, Category.id_comp _⟩
  let y : SchemeHomOver q Y.f := ⟨j, rfl⟩
  have hGY (m : ℕ) : (nsmulPt G q m u).1 ≫ j = (nsmulPt Y.L q m y).1 := by
    induction m with
    | zero => exact hGone q
    | succ m ih =>
      exact (hGmul q (nsmulPt G q m u) u).trans
        (congrArg Subtype.val (congrArg₂ (Y.L.mul q) (Subtype.ext ih)
          (Subtype.ext (Category.id_comp j))))
  have hu := WeilModuliSmallLiftStabilizerTorsion.nsmulPt_eq_one_of_finite_flat_rank
    G hcomm hfin hflat (d ^ 2) (hrank hflat) q u
  have hy : nsmulPt Y.L q (d ^ 2) y = Y.L.one q :=
    Subtype.ext ((hGY _).symm.trans ((congrArg (fun z => z.1 ≫ j) hu).trans (hGone q)))
  let t := q ≫ Spec.map (CommRingCat.ofHom σ)
  have hφmul (v w : SchemeHomOver q Y.f) :
      φ (Y.L.mul q v w) = X.L.mul t (φ v) (φ w) :=
    Subtype.ext (hmul q v w)
  have hφone : φ (Y.L.one q) = X.L.one t := by
    letI := X.L.pointGroup t
    have he : φ (Y.L.one q) * φ (Y.L.one q) = 1 * φ (Y.L.one q) := by
      change X.L.mul t (φ (Y.L.one q)) (φ (Y.L.one q)) =
        X.L.mul t (X.L.one t) (φ (Y.L.one q))
      rw [← hφmul, Y.L.one_mul, X.L.one_mul]
    exact mul_right_cancel he
  have hφnsmul (m : ℕ) : φ (nsmulPt Y.L q m y) = X.L.nsmul t m (φ y) := by
    induction m with
    | zero => exact hφone
    | succ m ih =>
      change φ (Y.L.mul q (nsmulPt Y.L q m y) y) =
        X.L.mul t (X.L.nsmul t m (φ y)) (φ y)
      rw [hφmul, ih]
  let e := (X.L.one (𝟙 (Spec (CommRingCat.of B)))).1
  have hann : (p ≫ i) ≫ X.L.schemeNsmul (d ^ 2) = t ≫ e := calc
    _ = (φ y).1 ≫ X.L.schemeNsmul (d ^ 2) := by
      change (p ≫ i) ≫ _ = (j ≫ a) ≫ _
      rw [hj.w]
    _ = (X.L.nsmul t (d ^ 2) (φ y)).1 :=
      (X.L.coe_nsmul_eq_comp_schemeNsmul t (d ^ 2) (φ y)).symm
    _ = (φ (Y.L.one q)).1 := by rw [← hφnsmul, hy]
    _ = (X.L.one t).1 := congrArg Subtype.val hφone
    _ = _ := (congrArg Subtype.val (X.L.one_natural (𝟙 _) t t (Category.comp_id _))).symm
  let w := pullback.lift (p ≫ i) t hann
  refine ⟨hp.isoPullback.inv ≫ w, ?_⟩
  rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hp.isoPullback_inv_fst]

#print axioms geometric_stabilizer_factors_through_d_sq_torsion_aux

end HodgeLean.Foundations.Library.Families.RelativeAbelianStabilizerFibres
