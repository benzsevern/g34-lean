module

public import HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObjDefs
public import HodgeLean.Foundations.Library.Families.TorsionLevelBasis
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_natCard_torsionBy_algPoints_eq_pow_of_topologicalKrullDim_eq

/-! # A2-W, U3a-L: level bases on a complex abelian variety (body)

PAPER: weil-qsqrt3-v1.5.tex subsec:moduli l.148-150 (the level structure of the moduli `ℳ`).

Body of `exists_levelBasis_complex_target` (U3a-L). For a commutative relative group law `L` over an algebraically
closed field `K` whose `Ω`-points have `d`-torsion of order `d ^ (2g)` for every algebraically closed `Ω ⊇ K` and
`d > 0` (FLT's `natCard_torsionBy_algPoints_eq_pow_of_topologicalKrullDim_eq` in characteristic `0`), a level-`n`
basis is a `ℤ/n`-basis of the `n`-torsion of the `K`-points (`TorsionLevelBasis.exists_levelBasis_of_card_torsionBy`):
- `finComb_eq_toPoint_sum`: FLT's `finComb` of points is the sum in the additive group `AlgPoints`;
- `epi_specMap_of_field`: `Spec k → Spec K` is an epimorphism for a field extension (flat and surjective);
- base change `AlgPoints K → AlgPoints k` is injective (the epimorphism), so it is a bijection on `n`-torsion (equal
  orders), which gives independence and spanning on every geometric fibre (`exists_isLevelBasis_of_natCard`);
- `exists_isLevelBasis_complex`: the body for `K = ℂ` and the group law of a commutative group object.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObjLevel

open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObj

/-- **One step of `finComb` (body).** FLT's `finComb` over `Fin (m + 1)` is the first multiple times the `finComb`
of the rest.
Source: FLT port at 6e837e75, `Def_AlgebraicGeometry_PolarisedAbelianScheme.lean` (`finComb`) and
`Def_GoodReductionJacobian_RelativeGroupLawKernel.lean` (`nsmul`), checked against source. -/
theorem finComb_succ {S : Type u} [CommRing S] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of S)) {m : ℕ}
    (x : Fin (m + 1) → SchemeHomOver t f) (c : Fin (m + 1) → ℕ) :
    L.finComb t x c =
      L.mul t (L.nsmul t (c 0) (x 0)) (L.finComb t (fun i ↦ x i.succ) (fun i ↦ c i.succ)) := by
  let := L.pointGroup t
  have hpow : ∀ (y : SchemeHomOver t f) (k : ℕ), y ^ k = L.nsmul t k y := by
    intro y k
    induction k with
    | zero => exact pow_zero y
    | succ k ih => exact (pow_succ y k).trans (congrArg (· * y) ih)
  show (List.ofFn fun i ↦ x i ^ c i).prod =
    L.mul t (L.nsmul t (c 0) (x 0)) (List.ofFn fun i : Fin m ↦ x i.succ ^ c i.succ).prod
  rw [List.ofFn_succ, List.prod_cons]
  exact congrArg₂ (L.mul t) (hpow _ _) rfl

/-- **`finComb` of no points (body).**
Source: FLT port at 6e837e75, `Def_AlgebraicGeometry_PolarisedAbelianScheme.lean` (`finComb`), checked against
source. -/
theorem finComb_zero {S : Type u} [CommRing S] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of S))
    (x : Fin 0 → SchemeHomOver t f) (c : Fin 0 → ℕ) : L.finComb t x c = L.one t := by
  let := L.pointGroup t
  show (List.ofFn fun i ↦ x i ^ c i).prod = 1
  rw [List.ofFn_zero, List.prod_nil]

/-- **`finComb` is a sum of `AlgPoints` (body).** For points `x i` of the additive group `L.AlgPoints hc T`, FLT's
`finComb` of the underlying sections with coefficients `c` is the section of `∑ c i • x i`.
Source: FLT port at 6e837e75, `Def_GoodReductionJacobian_RelativeGroupLawAlgPointsV2.lean` (`toPoint_add`,
`toPoint_zero`, `toPoint_nsmul`), checked against source. -/
theorem finComb_eq_toPoint_sum {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (hc : L.IsCommutative) {T : Type} [CommRing T] [Algebra R T] :
    ∀ {m : ℕ} (x : Fin m → L.AlgPoints hc T) (c : Fin m → ℕ),
      L.finComb (Spec.map (CommRingCat.ofHom (algebraMap R T)))
          (fun i ↦ RelativeGroupLaw.AlgPoints.toPoint (x i)) c =
        RelativeGroupLaw.AlgPoints.toPoint (∑ i, c i • x i) := by
  intro m
  induction m with
  | zero =>
    intro x c
    rw [Fin.sum_univ_zero, RelativeGroupLaw.AlgPoints.toPoint_zero]
    exact finComb_zero L _ _ c
  | succ m ih =>
    intro x c
    rw [finComb_succ, Fin.sum_univ_succ, RelativeGroupLaw.AlgPoints.toPoint_add,
      RelativeGroupLaw.AlgPoints.toPoint_nsmul]
    exact congrArg (L.mul _ _) (ih (fun i ↦ x i.succ) (fun i ↦ c i.succ))

/-- **`Spec` of a field extension is an epimorphism (body).** For fields `K` and `k` and `sk : K →+* k`, the morphism
`Spec k ⟶ Spec K` is flat and surjective, hence an epimorphism of schemes.
Source: Mathlib `AlgebraicGeometry.Flat.epi_of_flat_of_surjective` (`Mathlib/AlgebraicGeometry/Morphisms/Flat.lean`),
`HasRingHomProperty.Spec_iff` and `RingHom.flat_algebraMap_iff`, checked against source. -/
theorem epi_specMap_of_field {K k : Type u} [Field K] [Field k] (sk : K →+* k) :
    Epi (Spec.map (CommRingCat.ofHom sk)) := by
  let : Algebra K k := sk.toAlgebra
  have : Flat (Spec.map (CommRingCat.ofHom sk)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact (RingHom.flat_algebraMap_iff (R := K) (S := k)).2 inferInstance
  have : Surjective (Spec.map (CommRingCat.ofHom sk)) :=
    ⟨fun _ ↦ ⟨IsLocalRing.closedPoint k, Subsingleton.elim _ _⟩⟩
  exact Flat.epi_of_flat_of_surjective _

/-- **Level bases from torsion counts (body).** Let `L` be a commutative relative group law over an algebraically
closed field `K` such that for every algebraically closed `Ω ⊇ K` and `d > 0` the `d`-torsion of the `Ω`-points has
`d ^ (2g)` elements. Then every level `n > 0` has a level basis: a `ℤ/n`-basis `e` of the `n`-torsion of the
`K`-points (`TorsionLevelBasis.exists_levelBasis_of_card_torsionBy`) stays independent and spanning after base change
to any geometric point `Spec k`, since base change of points is injective (`epi_specMap_of_field`) between
`n`-torsion groups of the same order. Source: Mumford, *Abelian Varieties*, 2nd ed. (1974), §4 and §6, Application 2
(citation not checked against the text); FLT port at 6e837e75,
`Def_GoodReductionJacobian_RelativeGroupLawAlgPointsV2.lean` (`AlgPoints.map`), checked against source. -/
theorem exists_isLevelBasis_of_natCard {K : Type} [Field K] [IsAlgClosed K] {A : Scheme.{0}}
    {f : A ⟶ Spec (CommRingCat.of K)} (L : RelativeGroupLaw K f) (hc : L.IsCommutative) {g : ℕ}
    (hcount : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] (d : ℕ), 0 < d →
      Nat.card (Submodule.torsionBy ℤ (L.AlgPoints hc Ω) (d : ℤ)) = d ^ (2 * g))
    {n : ℕ} (hn : 0 < n) :
    ∃ P : Fin (2 * g) → SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f, IsLevelBasis L g n P := by
  obtain ⟨e, he0, hinj, hspan⟩ :=
    TorsionLevelBasis.exists_levelBasis_of_card_torsionBy (hcount K) hn
  have hid : Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (CommRingCat.of K)) := by
    exact Spec.map_id (CommRingCat.of K)
  have hψ : 𝟙 (Spec (CommRingCat.of K)) ≫ Spec.map (CommRingCat.ofHom (algebraMap K K)) =
      𝟙 (Spec (CommRingCat.of K)) := by
    rw [Category.id_comp, hid]
  -- Base change of points along `K → k`, and the base change of the sections `P i`.
  have hbase : ∀ (k : Type) [Field k] [Algebra K k] (i : Fin (2 * g)),
      GoodReductionJacobian.schemeHomOverComp (Spec.map (CommRingCat.ofHom (algebraMap K k))) (Category.comp_id _)
          (GoodReductionJacobian.schemeHomOverComp (𝟙 _) hψ (RelativeGroupLaw.AlgPoints.toPoint (e i))) =
        RelativeGroupLaw.AlgPoints.toPoint
          (RelativeGroupLaw.AlgPoints.map (L := L) (hc := hc) (Algebra.ofId K k) (e i)) := by
    intro k _ _ i
    apply Subtype.ext
    show Spec.map (CommRingCat.ofHom (algebraMap K k)) ≫ (𝟙 _ ≫ (RelativeGroupLaw.AlgPoints.toPoint (e i)).1) =
      Spec.map (CommRingCat.ofHom (algebraMap K k)) ≫ (RelativeGroupLaw.AlgPoints.toPoint (e i)).1
    rw [Category.id_comp]
  have hcomb : ∀ (k : Type) [Field k] [Algebra K k] (c : Fin (2 * g) → ℕ),
        L.finComb (Spec.map (CommRingCat.ofHom (algebraMap K k)))
            (fun i ↦ GoodReductionJacobian.schemeHomOverComp (Spec.map (CommRingCat.ofHom (algebraMap K k)))
              (Category.comp_id _)
              (GoodReductionJacobian.schemeHomOverComp (𝟙 _) hψ (RelativeGroupLaw.AlgPoints.toPoint (e i))))
            c =
          RelativeGroupLaw.AlgPoints.toPoint
            (RelativeGroupLaw.AlgPoints.map (L := L) (hc := hc) (Algebra.ofId K k) (∑ i, c i • e i)) := by
    intro k _ _ c
    rw [map_sum]
    simp only [map_nsmul]
    exact (congrArg (fun x ↦ L.finComb (Spec.map (CommRingCat.ofHom (algebraMap K k))) x c)
      (funext (hbase k))).trans
      (finComb_eq_toPoint_sum L hc
        (fun i ↦ RelativeGroupLaw.AlgPoints.map (L := L) (hc := hc) (Algebra.ofId K k) (e i)) c)
  have hβinj : ∀ (k : Type) [Field k] [Algebra K k],
      Function.Injective (RelativeGroupLaw.AlgPoints.map (L := L) (hc := hc) (Algebra.ofId K k)) := by
    intro k _ _
    have : Epi (Spec.map (CommRingCat.ofHom (algebraMap K k))) := epi_specMap_of_field (algebraMap K k)
    intro x y hxy
    apply RelativeGroupLaw.AlgPoints.ext
    apply Subtype.ext
    have h1 : (RelativeGroupLaw.AlgPoints.toPoint
          (RelativeGroupLaw.AlgPoints.map (L := L) (hc := hc) (Algebra.ofId K k) x)).1 =
        (RelativeGroupLaw.AlgPoints.toPoint
          (RelativeGroupLaw.AlgPoints.map (L := L) (hc := hc) (Algebra.ofId K k) y)).1 :=
      congrArg (fun z ↦ (RelativeGroupLaw.AlgPoints.toPoint z).1) hxy
    rw [RelativeGroupLaw.AlgPoints.toPoint_map_coe, RelativeGroupLaw.AlgPoints.toPoint_map_coe] at h1
    exact (cancel_epi (Spec.map (CommRingCat.ofHom (algebraMap K k)))).1 h1
  refine ⟨fun i ↦ GoodReductionJacobian.schemeHomOverComp (𝟙 _) hψ
    (RelativeGroupLaw.AlgPoints.toPoint (e i)), ⟨fun i ↦ ?_, ?_, ?_⟩⟩
  · -- torsion
    calc L.nsmul _ n (GoodReductionJacobian.schemeHomOverComp (𝟙 _) hψ
          (RelativeGroupLaw.AlgPoints.toPoint (e i)))
        = GoodReductionJacobian.schemeHomOverComp (𝟙 _) hψ
            (L.nsmul _ n (RelativeGroupLaw.AlgPoints.toPoint (e i))) :=
          (L.nsmul_natural _ _ _ hψ n _).symm
      _ = GoodReductionJacobian.schemeHomOverComp (𝟙 _) hψ
            (RelativeGroupLaw.AlgPoints.toPoint (n • e i)) := by
          rw [RelativeGroupLaw.AlgPoints.toPoint_nsmul]
      _ = GoodReductionJacobian.schemeHomOverComp (𝟙 _) hψ
            (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc K)) := by
          rw [he0 i]
      _ = L.one _ := L.one_natural _ _ _ hψ
  · -- independence on geometric fibres
    intro k _ _ sk c c' hcc
    let : Algebra K k := sk.toAlgebra
    have h1 := ((hcomb k (fun i ↦ (c i : ℕ))).symm.trans hcc).trans (hcomb k (fun i ↦ (c' i : ℕ)))
    exact hinj c c' (hβinj k (RelativeGroupLaw.AlgPoints.toPoint_injective h1))
  · -- spanning on geometric fibres
    intro k _ _ sk Q hQ
    let : Algebra K k := sk.toAlgebra
    have hy : (n : ℤ) • (RelativeGroupLaw.AlgPoints.ofPoint (L := L) (hc := hc) (T := k) Q : L.AlgPoints hc k) = 0 :=
      (RelativeGroupLaw.AlgPoints.natCast_zsmul_eq_zero_iff n _).2 hQ
    have hmem : ∀ x : Submodule.torsionBy ℤ (L.AlgPoints hc K) (n : ℤ),
        RelativeGroupLaw.AlgPoints.map (L := L) (hc := hc) (Algebra.ofId K k) x ∈
          Submodule.torsionBy ℤ (L.AlgPoints hc k) (n : ℤ) := fun x ↦ by
      rw [Submodule.mem_torsionBy_iff,
        ← map_zsmul (RelativeGroupLaw.AlgPoints.map (L := L) (hc := hc) (Algebra.ofId K k)),
        (Submodule.mem_torsionBy_iff _ _).1 x.2, map_zero]
    let φ : Submodule.torsionBy ℤ (L.AlgPoints hc K) (n : ℤ) →
        Submodule.torsionBy ℤ (L.AlgPoints hc k) (n : ℤ) := fun x ↦ ⟨_, hmem x⟩
    have hφ : Function.Injective φ := fun x y hxy ↦
      Subtype.ext (hβinj k (congrArg Subtype.val hxy))
    have : Finite (Submodule.torsionBy ℤ (L.AlgPoints hc k) (n : ℤ)) :=
      Nat.finite_of_card_ne_zero (by rw [hcount k n hn]; exact pow_ne_zero _ hn.ne')
    have hφb : Function.Bijective φ :=
      hφ.bijective_of_nat_card_le (le_of_eq (by rw [hcount k n hn, hcount K n hn]))
    obtain ⟨x, hx⟩ := hφb.2 ⟨_, (Submodule.mem_torsionBy_iff _ _).2 hy⟩
    have hxn : n • (x : L.AlgPoints hc K) = 0 := by
      have h := (Submodule.mem_torsionBy_iff _ _).1 x.2
      rwa [natCast_zsmul] at h
    obtain ⟨c, hcx⟩ := hspan _ hxn
    refine ⟨c, (hcomb k (fun i ↦ (c i : ℕ))).trans ?_⟩
    have h2 : RelativeGroupLaw.AlgPoints.toPoint
        (RelativeGroupLaw.AlgPoints.map (L := L) (hc := hc) (Algebra.ofId K k) (x : L.AlgPoints hc K)) = Q :=
      congrArg (fun z ↦ RelativeGroupLaw.AlgPoints.toPoint z.1) hx
    rw [← h2, ← hcx]

/-- **U3a-L (body).** On a complex abelian variety of topological Krull dimension `g` (a commutative group object on
`Over.mk f`, `f : A ⟶ Spec ℂ` smooth and proper, `A` integral), every level `n > 0` has a level basis. The torsion
counts are FLT's `natCard_torsionBy_algPoints_eq_pow_of_topologicalKrullDim_eq` (`n ≠ 0` in `ℂ`). Source: FLT port at
6e837e75, `Thm_GoodReductionJacobian_RelativeGroupLaw_natCard_torsionBy_algPoints_eq_pow_of_topologicalKrullDim_eq.lean`
and `relativeGroupLawOfGrpObj_mul_comm_of_isCommMonObj`, checked against source; Mumford, *Abelian Varieties*, 2nd ed.
(1974), §4 and §6, Application 2 (citation not checked against the text). -/
theorem exists_isLevelBasis_complex : exists_levelBasis_complex_target := by
  intro A f _ _ _ _ _ g hdim n hn
  have hc : (relativeGroupLawOfGrpObj ℂ f).IsCommutative :=
    fun t x y ↦ relativeGroupLawOfGrpObj_mul_comm_of_isCommMonObj inferInstance t x y
  exact exists_isLevelBasis_of_natCard (relativeGroupLawOfGrpObj ℂ f) hc
    (fun Ω _ _ _ d hd ↦ RelativeGroupLaw.natCard_torsionBy_algPoints_eq_pow_of_topologicalKrullDim_eq
      (relativeGroupLawOfGrpObj ℂ f) hc (abelianSchemePropertyBundle_of_field f) g
      (topologicalKrullDim_preimage_eq f hdim) Ω d (Nat.cast_ne_zero.2 hd.ne')) hn

end HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObjLevel

#print axioms HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObjLevel.exists_isLevelBasis_of_natCard
#print axioms HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObjLevel.exists_isLevelBasis_complex
