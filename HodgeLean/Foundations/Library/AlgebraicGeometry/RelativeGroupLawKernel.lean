module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativeGroupLawEndDegree

/-! # The torsion kernel of a commutative relative group law

For a commutative relative group law `L` on `f : A ⟶ Spec R` and `n : ℕ`, the
kernel `L.schemeKer n` of `[n]` carries the restricted group law. Its inclusion
into `A` is a monomorphism respecting the group law. Its points over a test are
exactly the `n`-torsion points. Nothing is claimed about finiteness or
étaleness of the kernel. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian NeronModelInfra

namespace HodgeLean.Foundations.Library.RelativeGroupLawKernel

universe u

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
  (L : RelativeGroupLaw R f) (n : ℕ)

/-- The inclusion of the `n`-torsion kernel. -/
abbrev kerι : L.schemeKer n ⟶ A :=
  pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1

theorem kerι_over : kerι L n ≫ f = L.schemeKerStr n :=
  calc kerι L n ≫ f = kerι L n ≫ (L.schemeNsmul n ≫ f) :=
        congrArg (kerι L n ≫ ·) (L.schemeNsmul_over n).symm
    _ = (kerι L n ≫ L.schemeNsmul n) ≫ f := (Category.assoc _ _ _).symm
    _ = (L.schemeKerStr n ≫ (L.one (𝟙 (Spec (CommRingCat.of R)))).1) ≫ f :=
        congrArg (· ≫ f) pullback.condition
    _ = L.schemeKerStr n ≫ ((L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ f) :=
        Category.assoc _ _ _
    _ = L.schemeKerStr n ≫ 𝟙 _ := congrArg (L.schemeKerStr n ≫ ·) (L.one _).2
    _ = L.schemeKerStr n := Category.comp_id _

theorem kerι_mono : Mono (kerι L n) := by
  have : IsSplitMono (L.one (𝟙 (Spec (CommRingCat.of R)))).1 :=
    IsSplitMono.mk' { retraction := f, id := (L.one _).2 }
  infer_instance

theorem nsmul_val {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f) :
    (L.nsmul t n x).1 = x.1 ≫ L.schemeNsmul n := by
  have h := L.nsmul_natural f t x.1 x.2 n RelativeGroupLaw.idPoint
  have hx : GoodReductionJacobian.schemeHomOverComp x.1 x.2 (RelativeGroupLaw.idPoint (f := f)) = x :=
    Subtype.ext (Category.comp_id _)
  rw [hx] at h
  exact (congrArg Subtype.val h).symm

theorem one_val {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    (L.one t).1 = t ≫ (L.one (𝟙 (Spec (CommRingCat.of R)))).1 :=
  (congrArg Subtype.val (L.one_natural (𝟙 _) t t (Category.comp_id t))).symm

theorem mem_torsionSubset_iff {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (x : SchemeHomOver t f) :
    x ∈ L.torsionSubset t n ↔ x.1 ≫ L.schemeNsmul n = t ≫ (L.one (𝟙 (Spec (CommRingCat.of R)))).1 := by
  rw [RelativeGroupLaw.mem_torsionSubset, RelativeGroupLaw.isTorsionPoint_def, Subtype.ext_iff,
    nsmul_val, one_val]

/-- A torsion point, as a point of the kernel. -/
def kerLift {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (x : SchemeHomOver t f)
    (hx : x ∈ L.torsionSubset t n) : SchemeHomOver t (L.schemeKerStr n) :=
  ⟨pullback.lift x.1 t ((mem_torsionSubset_iff L n t x).1 hx), pullback.lift_snd _ _ _⟩

theorem kerLift_ι {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (x : SchemeHomOver t f)
    (hx : x ∈ L.torsionSubset t n) : (kerLift L n x hx).1 ≫ kerι L n = x.1 :=
  pullback.lift_fst _ _ _

/-- A point of the kernel, as a point of `A`. -/
def toPt {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    (e : SchemeHomOver t (L.schemeKerStr n)) : SchemeHomOver t f :=
  ⟨e.1 ≫ kerι L n, (Category.assoc _ _ _).trans ((congrArg (e.1 ≫ ·) (kerι_over L n)).trans e.2)⟩

theorem toPt_kerLift {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (x : SchemeHomOver t f)
    (hx : x ∈ L.torsionSubset t n) : toPt L n (kerLift L n x hx) = x :=
  Subtype.ext (kerLift_ι L n x hx)

theorem toPt_mem {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    (e : SchemeHomOver t (L.schemeKerStr n)) : toPt L n e ∈ L.torsionSubset t n := by
  refine (mem_torsionSubset_iff L n t _).2 ?_
  calc (e.1 ≫ kerι L n) ≫ L.schemeNsmul n = e.1 ≫ (kerι L n ≫ L.schemeNsmul n) :=
        Category.assoc _ _ _
    _ = e.1 ≫ (L.schemeKerStr n ≫ (L.one (𝟙 (Spec (CommRingCat.of R)))).1) :=
        congrArg (e.1 ≫ ·) pullback.condition
    _ = (e.1 ≫ L.schemeKerStr n) ≫ (L.one (𝟙 (Spec (CommRingCat.of R)))).1 :=
        (Category.assoc _ _ _).symm
    _ = t ≫ (L.one (𝟙 (Spec (CommRingCat.of R)))).1 := congrArg (· ≫ _) e.2

theorem ker_ext {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    {e e' : SchemeHomOver t (L.schemeKerStr n)} (h : toPt L n e = toPt L n e') : e = e' := by
  have := kerι_mono L n
  exact Subtype.ext ((cancel_mono (kerι L n)).1 (congrArg Subtype.val h))

theorem toPt_comp {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    {t' : T' ⟶ Spec (CommRingCat.of R)} (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (e : SchemeHomOver t (L.schemeKerStr n)) :
    toPt L n (GoodReductionJacobian.schemeHomOverComp ψ hψ e) =
      GoodReductionJacobian.schemeHomOverComp ψ hψ (toPt L n e) :=
  Subtype.ext (Category.assoc _ _ _)

theorem one_mem {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    L.one t ∈ L.torsionSubset t n :=
  L.nsmul_unit t n

theorem mul_mem (hc : L.IsCommutative) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    {x y : SchemeHomOver t f} (hx : x ∈ L.torsionSubset t n) (hy : y ∈ L.torsionSubset t n) :
    L.mul t x y ∈ L.torsionSubset t n := by
  let _ := L.pointCommGroup hc t
  have key (m : ℕ) (z : SchemeHomOver t f) : L.nsmul t m z = z ^ m := by
    induction m with
    | zero => rw [pow_zero]; rfl
    | succ m ih => rw [RelativeGroupLaw.nsmul_succ, ih, pow_succ]; rfl
  have hx0 : L.nsmul t n x = L.one t := hx
  have hy0 : L.nsmul t n y = L.one t := hy
  have hx' : x ^ n = 1 := (key n x).symm.trans hx0
  have hy' : y ^ n = 1 := (key n y).symm.trans hy0
  rw [RelativeGroupLaw.mem_torsionSubset, RelativeGroupLaw.isTorsionPoint_def, key]
  change (x * y) ^ n = 1
  rw [mul_pow, hx', hy', one_mul]

theorem inv_mem (hc : L.IsCommutative) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    {x : SchemeHomOver t f} (hx : x ∈ L.torsionSubset t n) :
    L.inv t x ∈ L.torsionSubset t n := by
  let _ := L.pointCommGroup hc t
  have key (m : ℕ) (z : SchemeHomOver t f) : L.nsmul t m z = z ^ m := by
    induction m with
    | zero => rw [pow_zero]; rfl
    | succ m ih => rw [RelativeGroupLaw.nsmul_succ, ih, pow_succ]; rfl
  have hx0 : L.nsmul t n x = L.one t := hx
  have hx' : x ^ n = 1 := (key n x).symm.trans hx0
  rw [RelativeGroupLaw.mem_torsionSubset, RelativeGroupLaw.isTorsionPoint_def, key]
  change x⁻¹ ^ n = 1
  rw [inv_pow, hx', inv_one]

/-- The restricted group law on the `n`-torsion kernel. -/
def kerLaw (hc : L.IsCommutative) : RelativeGroupLaw R (L.schemeKerStr n) where
  mul t a b := kerLift L n (L.mul t (toPt L n a) (toPt L n b))
    (mul_mem L n hc t (toPt_mem L n a) (toPt_mem L n b))
  one t := kerLift L n (L.one t) (one_mem L n t)
  inv t a := kerLift L n (L.inv t (toPt L n a)) (inv_mem L n hc t (toPt_mem L n a))
  mul_assoc t x y z := ker_ext L n (by
    simp only [toPt_kerLift]
    exact L.mul_assoc t _ _ _)
  one_mul t x := ker_ext L n (by
    simp only [toPt_kerLift]
    exact L.one_mul t _)
  mul_one t x := ker_ext L n (by
    simp only [toPt_kerLift]
    exact L.mul_one t _)
  inv_mul_cancel t x := ker_ext L n (by
    simp only [toPt_kerLift]
    exact L.inv_mul_cancel t _)
  mul_natural t t' ψ hψ x y := ker_ext L n (by
    simp only [toPt_comp, toPt_kerLift]
    exact L.mul_natural t t' ψ hψ _ _)

theorem kerLaw_mul_ι (hc : L.IsCommutative) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (a b : SchemeHomOver t (L.schemeKerStr n)) :
    ((kerLaw L n hc).mul t a b).1 ≫ kerι L n = (L.mul t (toPt L n a) (toPt L n b)).1 :=
  kerLift_ι L n _ (mul_mem L n hc t (toPt_mem L n a) (toPt_mem L n b))

theorem mem_torsionSubset_iff_exists {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (x : SchemeHomOver t f) :
    x ∈ L.torsionSubset t n ↔ ∃ e : SchemeHomOver t (L.schemeKerStr n), e.1 ≫ kerι L n = x.1 := by
  constructor
  · intro hx
    exact ⟨kerLift L n x hx, kerLift_ι L n x hx⟩
  · rintro ⟨e, he⟩
    have hxe : x = toPt L n e := Subtype.ext he.symm
    rw [hxe]
    exact toPt_mem L n e

end HodgeLean.Foundations.Library.RelativeGroupLawKernel
