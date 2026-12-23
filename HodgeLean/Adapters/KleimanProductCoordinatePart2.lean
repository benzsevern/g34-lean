module

public import HodgeLean.Adapters.KleimanProductCoordinatePart1

@[expose] public section

/-! # Coordinate products in every normal dimension

Associativity and the unit law of the relative cup `ccm15_relativeCup`, proved by evaluating
both sides on explicit relative cycles, and the induction from the divisor case
`ccm17_coordinate_product` to coordinate products of every normal dimension.
-/

noncomputable section
set_option maxHeartbeats 400000
-- File-wide: nine declarations here need definitional unfolding across the relative-cup and
-- supported-class wrappers, too many to scope one by one; this affects elaboration only, not
-- kernel checking.
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicTopology.Singular
open AlgebraicTopology.Simplicial HodgeLean.Foundations.Singular HodgeLean.RealDefs

namespace HodgeLean.Adapters

attribute [local implicit_reducible] ShortComplex.moduleCatMk

/-! ## Transport along equal supports and degrees -/

/-- Transport of a relative class along equalities of closed supports and of degrees.
Source: equality of supports in `TopPair.ofSubset`; equality of degrees in
`RelativeCohomology`. -/
def hc9kc_transport {Y : TopCat.{0}} {A B : Closeds Y} (hAB : A = B) {m n : ℕ} (hmn : m = n)
    (U : RelativeCohomology ℚ (TopPair.ofSubset (A : Set Y)ᶜ) m) :
    RelativeCohomology ℚ (TopPair.ofSubset (B : Set Y)ᶜ) n := by
  subst hAB
  subst hmn
  exact U

/-- Transport along reflexivity is the identity. -/
example (U : RelativeCohomology ℚ
    (TopPair.ofSubset (X := TopCat.of PUnit) ((⊤ : Closeds PUnit) : Set PUnit)ᶜ) 0) :
    hc9kc_transport rfl rfl U = U := rfl

private theorem hc9kc_transport_rfl {Y : TopCat.{0}} {A : Closeds Y} {m : ℕ}
    (U : RelativeCohomology ℚ (TopPair.ofSubset (A : Set Y)ᶜ) m) :
    hc9kc_transport rfl rfl U = U := rfl

private theorem hc9kc_transport_trans {Y : TopCat.{0}} {A B C : Closeds Y}
    (h₁ : A = B) (h₂ : B = C) {m n k : ℕ} (k₁ : m = n) (k₂ : n = k)
    (U : RelativeCohomology ℚ (TopPair.ofSubset (A : Set Y)ᶜ) m) :
    hc9kc_transport h₂ k₂ (hc9kc_transport h₁ k₁ U) = hc9kc_transport (h₁.trans h₂) (k₁.trans k₂) U := by
  subst h₁ h₂ k₁ k₂
  rfl

private theorem hc9kc_transport_eq_iff {Y : TopCat.{0}} {A B : Closeds Y}
    (h : A = B) {m n : ℕ} (k : m = n)
    (U : RelativeCohomology ℚ (TopPair.ofSubset (A : Set Y)ᶜ) m)
    (V : RelativeCohomology ℚ (TopPair.ofSubset (B : Set Y)ᶜ) n) :
    hc9kc_transport h k U = V ↔ U = hc9kc_transport h.symm k.symm V := by
  subst h k
  rfl

private theorem hc9kc_relativeCup_transport (Y : TopCat.{0}) {S S' T T' : Closeds Y}
    (hS : S = S') (hT : T = T') {p p' q q' : ℕ} (kp : p = p') (kq : q = q')
    (U : RelativeCohomology ℚ (TopPair.ofSubset (S : Set Y)ᶜ) p)
    (V : RelativeCohomology ℚ (TopPair.ofSubset (T : Set Y)ᶜ) q) :
    ccm15_relativeCup Y S' T' p' q' (hc9kc_transport hS kp U) (hc9kc_transport hT kq V) =
      hc9kc_transport (by rw [hS, hT]) (by rw [kp, kq]) (ccm15_relativeCup Y S T p q U V) := by
  subst hS hT kp kq
  rfl

private theorem hc9kc_supportMap_transport (Y : TopCat.{0}) {A B : Closeds Y} (h : A = B)
    (hsub : (A : Set Y) ⊆ B) {m : ℕ}
    (U : RelativeCohomology ℚ (TopPair.ofSubset (A : Set Y)ᶜ) m) :
    relativeCohomologyMap ℚ m (hc9kc_supportMap Y A B hsub) U = hc9kc_transport h rfl U := by
  subst h
  have h1 : hc9kc_supportMap Y A A hsub = 𝟙 _ := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext a
      rfl
    · ext x
      rfl
  rw [h1, relativeCohomologyMap_id]
  rfl

private theorem hc9kc_cast_transport {Y : TopCat.{0}} {A : Closeds Y} {m n : ℕ} (k : m = n)
    (U : RelativeCohomology ℚ (TopPair.ofSubset (A : Set Y)ᶜ) m) :
    hc9kc_cast k U = hc9kc_transport rfl k U := by
  subst k
  rfl

/-- Two maps of pairs with the same underlying map, from complements of equal supports. -/
private theorem hc9kc_transport_pullback (Y Z : TopCat.{0}) {A B : Closeds Y} (h : A = B)
    {C : Set Z} (f g : Y ⟶ Z) (hfg : f = g) (hf : ∀ a ∈ (A : Set Y)ᶜ, f a ∈ C)
    (hg : ∀ a ∈ (B : Set Y)ᶜ, g a ∈ C) {m : ℕ}
    (U : RelativeCohomology ℚ (TopPair.ofSubset C) m) :
    hc9kc_transport h rfl (relativeCohomologyMap ℚ m (TopPair.ofSubsetHom f hf) U) =
      relativeCohomologyMap ℚ m (TopPair.ofSubsetHom g hg) U := by
  subst h hfg
  rfl

private theorem hc9kc_transport_relativeCohomologyMap {P : TopPair.{0}} (Y : TopCat.{0})
    {A : Closeds Y} (φ : TopPair.ofSubset (X := Y) (A : Set Y)ᶜ ⟶ P) {m n : ℕ} (k : m = n)
    (U : RelativeCohomology ℚ P m) :
    relativeCohomologyMap ℚ n φ (k ▸ U) = hc9kc_transport rfl k (relativeCohomologyMap ℚ m φ U) := by
  subst k
  rfl

private theorem hc9kc_relativeCohomologyMap_transport (Y Z : TopCat.{0}) {A : Closeds Z}
    {B : Closeds Y} (φ : TopPair.ofSubset (X := Y) (B : Set Y)ᶜ ⟶
      TopPair.ofSubset (X := Z) (A : Set Z)ᶜ) {m n : ℕ} (k : m = n)
    (U : RelativeCohomology ℚ (TopPair.ofSubset (A : Set Z)ᶜ) m) :
    relativeCohomologyMap ℚ n φ (hc9kc_transport rfl k U) =
      hc9kc_transport rfl k (relativeCohomologyMap ℚ m φ U) := by
  subst k
  rfl

private theorem hc9kc_eqRec_transport {Y : TopCat.{0}} {A : Closeds Y} {m n : ℕ} (k k' : m = n)
    (U : RelativeCohomology ℚ (TopPair.ofSubset (A : Set Y)ᶜ) m) :
    (k ▸ U : RelativeCohomology ℚ (TopPair.ofSubset (A : Set Y)ᶜ) n) = hc9kc_transport rfl k' U := by
  subst k
  rfl

/-- Equal normal-coordinate maps have the same normal class up to the equality of supports. -/
private theorem hc9kc_normalClass_congr (Y : TopCat.{0}) (c : ℕ) {f g : C(Y, Fin c → ℂ)}
    (h : f = g) :
    ccm17_normalClass Y c g =
      hc9kc_transport (congrArg (ccm17_zeroSupport Y c) h) rfl (ccm17_normalClass Y c f) := by
  subst h
  rfl

/-- Reindexing normal coordinates along an equality of their number. -/
private def hc9kc_reindex {Y : TopCat.{0}} {m n : ℕ} (e : m = n) (g : C(Y, Fin n → ℂ)) :
    C(Y, Fin m → ℂ) :=
  ⟨fun y i => g y (Fin.cast e i), by fun_prop⟩

private theorem hc9kc_zeroSupport_reindex (Y : TopCat.{0}) {m n : ℕ} (e : m = n)
    (g : C(Y, Fin n → ℂ)) :
    ccm17_zeroSupport Y n g = ccm17_zeroSupport Y m (hc9kc_reindex e g) := by
  subst e
  rfl

private theorem hc9kc_normalClass_reindex (Y : TopCat.{0}) {m n : ℕ} (e : m = n)
    (g : C(Y, Fin n → ℂ)) :
    ccm17_normalClass Y m (hc9kc_reindex e g) =
      hc9kc_transport (hc9kc_zeroSupport_reindex Y e g) (by rw [e])
        (ccm17_normalClass Y n g) := by
  subst e
  rfl

/-- Associativity in transport form. -/
private theorem hc9kc_relativeCup_assoc' (Y : TopCat.{0}) (S T W : Closeds Y) (a b c : ℕ)
    (U : RelativeCohomology ℚ (TopPair.ofSubset (S : Set Y)ᶜ) a)
    (V : RelativeCohomology ℚ (TopPair.ofSubset (T : Set Y)ᶜ) b)
    (X : RelativeCohomology ℚ (TopPair.ofSubset (W : Set Y)ᶜ) c) :
    ccm15_relativeCup Y (S ⊓ T) W (a + b) c (ccm15_relativeCup Y S T a b U V) X =
      hc9kc_transport (inf_assoc S T W).symm (Nat.add_assoc a b c).symm
        (ccm15_relativeCup Y S (T ⊓ W) a (b + c) U (ccm15_relativeCup Y T W b c V X)) := by
  have h := hc9kc_relativeCup_assoc Y S T W a b c U V X
  rw [hc9kc_supportMap_transport Y (inf_assoc S T W), hc9kc_cast_transport,
    hc9kc_transport_eq_iff, hc9kc_transport_trans] at h
  exact h

/-- Zero support of a pullback is the preimage of the zero support. -/
private theorem hc9kc_normalClass_comp (Y Z : TopCat.{0}) (c : ℕ)
    (f : C(Y, Z)) (g : C(Z, Fin c → ℂ)) :
    ccm17_normalClass Y c (g.comp f) =
      relativeCohomologyMap ℚ (2 * c)
        (ccm17_preimagePair Y Z f (ccm17_zeroSupport Z c g))
        (ccm17_normalClass Z c g) := by
  unfold ccm17_normalClass
  change _ = ((relativeCohomologyMap ℚ (2 * c)
    (ccm17_preimagePair Y Z f (ccm17_zeroSupport Z c g))).comp
    (relativeCohomologyMap ℚ (2 * c) (ccm17_normalPair Z c g)))
      (normalizedPointCoclass c)
  rw [← relativeCohomologyMap_comp]
  rfl

/-! ## The divisor case on any space -/

/-- A first coordinate followed by the remaining normal coordinates. -/
private def hc9kc_cons {Y : TopCat.{0}} {n : ℕ} (x : C(Y, Fin 1 → ℂ)) (r : C(Y, Fin n → ℂ)) :
    C(Y, Fin (n + 1) → ℂ) :=
  ⟨fun y => Fin.cons (x y 0) (r y), by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      fun_prop
    · simp only [Fin.cons_succ]
      fun_prop⟩

private theorem hc9kc_zeroSupport_cons {Y : TopCat.{0}} {n : ℕ} (x : C(Y, Fin 1 → ℂ))
    (r : C(Y, Fin n → ℂ)) :
    ccm17_zeroSupport Y (n + 1) (hc9kc_cons x r) =
      ccm17_zeroSupport Y 1 x ⊓ ccm17_zeroSupport Y n r := by
  ext y
  change (Fin.cons (x y 0) (r y) : Fin (n + 1) → ℂ) = 0 ↔ x y = 0 ∧ r y = 0
  constructor
  · intro h
    refine ⟨funext fun i => ?_, funext fun i => ?_⟩
    · have := congrFun h 0
      rw [Fin.cons_zero] at this
      rw [Fin.fin_one_eq_zero i]
      exact this
    · have := congrFun h i.succ
      rw [Fin.cons_succ] at this
      exact this
  · rintro ⟨h1, h2⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero]
      exact congrFun h1 0
    · rw [Fin.cons_succ]
      exact congrFun h2 j

/-- The divisor coordinate product, pulled back to any space. -/
private theorem hc9kc_divisor_product (Y : TopCat.{0}) (n : ℕ) (x : C(Y, Fin 1 → ℂ))
    (r : C(Y, Fin n → ℂ)) :
    ccm15_relativeCup Y (ccm17_zeroSupport Y 1 x) (ccm17_zeroSupport Y n r) 2 (2 * n)
        (ccm17_normalClass Y 1 x) (ccm17_normalClass Y n r) =
      hc9kc_transport (hc9kc_zeroSupport_cons x r) (by ring)
        (ccm17_normalClass Y (n + 1) (hc9kc_cons x r)) := by
  let E := TopCat.of (Fin (n + 1) → ℂ)
  let F : C(Y, E) := hc9kc_cons x r
  have hpb := ccm17_relativeCup_pullback Y E F (ccm17_zeroSupport E 1 (ccm17_head n))
    (ccm17_zeroSupport E n (ccm17_tail n)) 2 (2 * n)
    (ccm17_normalClass E 1 (ccm17_head n)) (ccm17_normalClass E n (ccm17_tail n))
  rw [ccm17_coordinate_product] at hpb
  have hx : (ccm17_head n).comp F = x := by
    ext y i
    rw [Fin.fin_one_eq_zero i]
    rfl
  have hr : (ccm17_tail n).comp F = r := by
    ext y i
    rfl
  have hZx : ccm17_zeroSupport Y 1 x =
      (ccm17_zeroSupport E 1 (ccm17_head n)).preimage F.continuous :=
    congrArg (ccm17_zeroSupport Y 1) hx.symm
  have hZr : ccm17_zeroSupport Y n r =
      (ccm17_zeroSupport E n (ccm17_tail n)).preimage F.continuous :=
    congrArg (ccm17_zeroSupport Y n) hr.symm
  have h1 : relativeCohomologyMap ℚ 2
      (ccm17_preimagePair Y E F (ccm17_zeroSupport E 1 (ccm17_head n)))
      (ccm17_normalClass E 1 (ccm17_head n)) =
      hc9kc_transport (B := (ccm17_zeroSupport E 1 (ccm17_head n)).preimage F.continuous)
        hZx (rfl : 2 * 1 = 2)
        (ccm17_normalClass Y 1 x) :=
    (hc9kc_normalClass_comp Y E 1 F (ccm17_head n)).symm.trans
      (hc9kc_normalClass_congr Y 1 hx.symm)
  have h2 : relativeCohomologyMap ℚ (2 * n)
      (ccm17_preimagePair Y E F (ccm17_zeroSupport E n (ccm17_tail n)))
      (ccm17_normalClass E n (ccm17_tail n)) =
      hc9kc_transport (B := (ccm17_zeroSupport E n (ccm17_tail n)).preimage F.continuous)
        hZr rfl
        (ccm17_normalClass Y n r) :=
    (hc9kc_normalClass_comp Y E n F (ccm17_tail n)).symm.trans
      (hc9kc_normalClass_congr Y n hr.symm)
  have hpb' : ccm15_relativeCup Y ((ccm17_zeroSupport E 1 (ccm17_head n)).preimage F.continuous)
      ((ccm17_zeroSupport E n (ccm17_tail n)).preimage F.continuous) 2 (2 * n)
      (hc9kc_transport hZx (rfl : 2 * 1 = 2) (ccm17_normalClass Y 1 x))
      (hc9kc_transport hZr rfl (ccm17_normalClass Y n r)) =
      relativeCohomologyMap ℚ (2 + 2 * n) (ccm17_preimagePair Y E F
        (ccm17_zeroSupport E 1 (ccm17_head n) ⊓ ccm17_zeroSupport E n (ccm17_tail n)))
          (ccm17_intersectionClass n) := by
    rw [← h1, ← h2]
    exact hpb.symm
  have hT := hc9kc_relativeCup_transport Y hZx hZr (rfl : 2 * 1 = 2) (rfl : 2 * n = 2 * n)
    (ccm17_normalClass Y 1 x) (ccm17_normalClass Y n r)
  have hI : ccm17_intersectionClass n = hc9kc_transport rfl (by ring)
      (relativeCohomologyMap ℚ (2 * (n + 1)) (ccm17_intersectionPair n)
        (normalizedPointCoclass (n + 1))) := by
    unfold ccm17_intersectionClass hc9kc_transport
    apply eq_of_heq
    simp only [eqRec_heq_iff, heq_eqRec_iff]
    rfl
  have hZ : ccm17_zeroSupport Y (n + 1) F =
      (ccm17_zeroSupport E 1 (ccm17_head n) ⊓ ccm17_zeroSupport E n (ccm17_tail n)).preimage
        F.continuous := by
    ext y
    change F y = 0 ↔ (ccm17_head n (F y) = 0 ∧ ccm17_tail n (F y) = 0)
    constructor
    · intro h
      rw [h]
      exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact congrFun h1 0
      · exact congrFun h2 j
  have hcomp : ccm17_preimagePair Y E F
      (ccm17_zeroSupport E 1 (ccm17_head n) ⊓ ccm17_zeroSupport E n (ccm17_tail n)) ≫
        ccm17_intersectionPair n =
      TopPair.ofSubsetHom (A := (((ccm17_zeroSupport E 1 (ccm17_head n) ⊓
          ccm17_zeroSupport E n (ccm17_tail n)).preimage F.continuous : Closeds Y) : Set Y)ᶜ)
        (B := ({0}ᶜ : Set (Fin (n + 1) → ℂ))) (TopCat.ofHom F)
        (fun a ha => show F a ∈ ({0}ᶜ : Set (Fin (n + 1) → ℂ)) from fun h0 => ha (by
        change F a = 0 at h0
        change ccm17_head n (F a) = 0 ∧ ccm17_tail n (F a) = 0
        rw [h0]
        exact ⟨rfl, rfl⟩)) := rfl
  have hJ : relativeCohomologyMap ℚ (2 + 2 * n) (ccm17_preimagePair Y E F
      (ccm17_zeroSupport E 1 (ccm17_head n) ⊓ ccm17_zeroSupport E n (ccm17_tail n)))
        (ccm17_intersectionClass n) =
      hc9kc_transport hZ (by ring) (ccm17_normalClass Y (n + 1) F) := by
    rw [hI, hc9kc_relativeCohomologyMap_transport, ← LinearMap.comp_apply,
      ← relativeCohomologyMap_comp, hcomp]
    unfold ccm17_normalClass ccm17_normalPair
    rw [← hc9kc_transport_pullback Y E hZ (TopCat.ofHom F) (TopCat.ofHom F) rfl
      (fun _ h => h), hc9kc_transport_trans]
  have hZ' : ccm17_zeroSupport Y (n + 1) F =
      (ccm17_zeroSupport E 1 (ccm17_head n)).preimage F.continuous ⊓
        (ccm17_zeroSupport E n (ccm17_tail n)).preimage F.continuous := hZ
  have hJ' : relativeCohomologyMap ℚ (2 + 2 * n) (ccm17_preimagePair Y E F
      (ccm17_zeroSupport E 1 (ccm17_head n) ⊓ ccm17_zeroSupport E n (ccm17_tail n)))
        (ccm17_intersectionClass n) =
      hc9kc_transport hZ' (by ring) (ccm17_normalClass Y (n + 1) F) := hJ
  have E1 := hT.symm.trans (hpb'.trans hJ')
  rw [hc9kc_transport_eq_iff, hc9kc_transport_trans] at E1
  exact E1

/-! ## The unit -/

private theorem hc9kc_absolute_pullback {P Q : TopPair.{0}} (f : P ⟶ Q)
    (n : ℕ) (u : RelativeCochain ℚ Q n) :
    relativeCochainToAbsolute ℚ P n
      (u.comp (((relativeChainFunctor ℚ).map f).f n).hom) =
    cochainMap ℚ (TopCat.toSSet.map (TopPair.Hom.fst f)) n
      (relativeCochainToAbsolute ℚ Q n u) := by
  ext c
  exact congrArg u (ConcreteCategory.congr_hom
    (congrArg (fun g => g.f n)
      (TopPair.Homotopy.relativeChainProjection_naturality (R := ℚ) f)) c)

private theorem hc9kc_dualClass_chainClass (P : TopPair.{0}) (n : ℕ)
    (u : LinearMap.ker ((((relativeChainFunctor ℚ).obj P).sc n).linearDual.g.hom))
    (x : ((TopCat.toSSet.obj P.fst).chainComplex (ModuleCat.of ℚ ℚ)).X n)
    (hx : (((relativeChainFunctor ℚ).obj P).d n ((ComplexShape.down ℕ).next n)).hom
      (((relativeChainProjection ℚ P).f n).hom x) = 0) :
    relativeCohomologyEquivDualHomology ℚ P n (KleimanProductCoordinatePart1.hc9kc_dualClass _ n u)
        (KleimanProductCoordinatePart1.hc9kc_chainClass P n x hx) =
      relativeCochainToAbsolute ℚ P n u.1 x :=
  KleimanProductCoordinatePart1.hc9kc_dualClass_evaluation _ n u ⟨_, hx⟩

private theorem hc9kc_chainCycle_map {P Q : TopPair.{0}} (f : P ⟶ Q) (n : ℕ)
    (c : ((TopCat.toSSet.obj P.fst).chainComplex (ModuleCat.of ℚ ℚ)).X n)
    (hc : (((relativeChainFunctor ℚ).obj P).d n ((ComplexShape.down ℕ).next n)).hom
      (((relativeChainProjection ℚ P).f n).hom c) = 0) :
    (((relativeChainFunctor ℚ).obj Q).d n ((ComplexShape.down ℕ).next n)).hom
      (((relativeChainProjection ℚ Q).f n).hom
        (((SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst f))
          (ModuleCat.of ℚ ℚ)).f n).hom c)) = 0 := by
  have hp := ConcreteCategory.congr_hom
    (congrArg (fun g => g.f n)
      (TopPair.Homotopy.relativeChainProjection_naturality (R := ℚ) f)) c
  change (((relativeChainFunctor ℚ).map f).f n).hom
      (((relativeChainProjection ℚ P).f n).hom c) =
    ((relativeChainProjection ℚ Q).f n).hom
      (((SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst f))
        (ModuleCat.of ℚ ℚ)).f n).hom c) at hp
  rw [← hp]
  have hcomm := ConcreteCategory.congr_hom
    (((relativeChainFunctor ℚ).map f).comm n ((ComplexShape.down ℕ).next n))
    (((relativeChainProjection ℚ P).f n).hom c)
  change (((relativeChainFunctor ℚ).obj Q).d n _).hom
      ((((relativeChainFunctor ℚ).map f).f n).hom _) =
    (((relativeChainFunctor ℚ).map f).f _).hom
      ((((relativeChainFunctor ℚ).obj P).d n _).hom _) at hcomm
  rw [hcomm, hc, map_zero]

private theorem hc9kc_chainClass_map {P Q : TopPair.{0}} (f : P ⟶ Q) (n : ℕ)
    (c : ((TopCat.toSSet.obj P.fst).chainComplex (ModuleCat.of ℚ ℚ)).X n)
    (hc : (((relativeChainFunctor ℚ).obj P).d n ((ComplexShape.down ℕ).next n)).hom
      (((relativeChainProjection ℚ P).f n).hom c) = 0) :
    relativeHomologyMap ℚ n f (KleimanProductCoordinatePart1.hc9kc_chainClass P n c hc) =
      KleimanProductCoordinatePart1.hc9kc_chainClass Q n (((SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst f))
          (ModuleCat.of ℚ ℚ)).f n).hom c) (hc9kc_chainCycle_map f n c hc) := by
  unfold KleimanProductCoordinatePart1.hc9kc_chainClass
  refine (ShortComplex.moduleCatHomologyClass_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (.down ℕ) n).map
      ((relativeChainFunctor ℚ).map f)) _).trans ?_
  congr 1
  apply Subtype.ext
  exact ConcreteCategory.congr_hom
    (congrArg (fun g => g.f n)
      (TopPair.Homotopy.relativeChainProjection_naturality (R := ℚ) f)) c

private theorem hc9kc_standardLocalClass_eq_chainClass (d : ℕ)
    (hc : (((relativeChainFunctor ℚ).obj (puncturedPair ℝ d)).d d
      ((ComplexShape.down ℕ).next d)).hom
      (((relativeChainProjection ℚ (puncturedPair ℝ d)).f d).hom
        (chainOfSimplex ℚ (standardSingularSimplex d))) = 0) :
    standardLocalClass ℚ d =
      KleimanProductCoordinatePart1.hc9kc_chainClass (puncturedPair ℝ d) d
        (chainOfSimplex ℚ (standardSingularSimplex d)) hc := by
  rw [KleimanProductCoordinatePart1.hc9kc_chainClass_eq_homologyπ _ _ _ _ ((standardLocalCycle ℚ d).hom 1)]
  · rfl
  · change ((standardLocalCycle ℚ d ≫
      (standardLocalRelativeChainComplex ℚ d).iCycles d).hom) 1 = _
    rw [standardLocalCycle, HomologicalComplex.liftCycles_i]
    rfl

private theorem hc9kc_d_zero (K : ChainComplex (ModuleCat ℚ) ℕ) :
    K.d 0 ((ComplexShape.down ℕ).next 0) = 0 :=
  K.shape _ _ (fun h => Nat.succ_ne_zero _ h)

open scoped Simplicial in
/-- A representative of the normalized class of `(ℂ⁰, ∅)` is one on every vertex. -/
private theorem hc9kc_normalizedPointCoclass_zero_vertex
    (u : LinearMap.ker ((((relativeChainFunctor ℚ).obj (puncturedPair ℂ 0)).sc 0).linearDual.g.hom))
    (hu : KleimanProductCoordinatePart1.hc9kc_dualClass _ 0 u = normalizedPointCoclass 0)
    (τ : (TopCat.toSSet.obj (TopCat.of (Fin 0 → ℂ))) _⦋0⦌) :
    relativeCochainToAbsolute ℚ (puncturedPair ℂ 0) 0 u.1 (chainOfSimplex ℚ τ) = 1 := by
  have h1 : relativeCohomologyEquivDualHomology ℚ (puncturedPair ℂ 0) 0
      (normalizedPointCoclass 0) (standardComplexLocalClass ℚ 0) = 1 := by
    change (relativeCohomologyEquivDualHomology ℚ (puncturedPair ℂ 0) (2 * 0))
      ((relativeCohomologyEquivDualHomology ℚ (puncturedPair ℂ 0) (2 * 0)).symm
        (normalizedDual (standardComplexLocalClass ℚ 0) _)) _ = 1
    rw [LinearEquiv.apply_symm_apply]
    exact Classical.choose_spec (Module.Projective.exists_dual_eq_one ℚ
      (standardComplexLocalClass_ne_zero_for_chart 0))
  have hstd : standardComplexLocalClass ℚ 0 =
      relativeHomologyMap ℚ 0 (standardComplexRealPairIso 0).inv (standardLocalClass ℚ 0) :=
    rfl
  have hc0 : (((relativeChainFunctor ℚ).obj (puncturedPair ℝ 0)).d 0
      ((ComplexShape.down ℕ).next 0)).hom
      (((relativeChainProjection ℚ (puncturedPair ℝ 0)).f 0).hom
        (chainOfSimplex ℚ (standardSingularSimplex 0))) = 0 := by
    rw [hc9kc_d_zero, ModuleCat.hom_zero, LinearMap.zero_apply]
  rw [hstd, hc9kc_standardLocalClass_eq_chainClass 0 hc0, hc9kc_chainClass_map,
    ← hu, hc9kc_dualClass_chainClass, chainOfSimplex_map] at h1
  convert h1 using 3
  apply ((TopCat.of (Fin 0 → ℂ)).toSSetObjEquiv _).injective
  ext t i
  exact i.elim0


open scoped Simplicial in
private theorem hc9kc_cochain_ext {X : SSet.{0}} {n : ℕ} (φ ψ : Cochain ℚ X n)
    (h : ∀ σ : X _⦋n⦌, φ (chainOfSimplex ℚ σ) = ψ (chainOfSimplex ℚ σ)) : φ = ψ := by
  have hc : ModuleCat.ofHom φ = ModuleCat.ofHom ψ := by
    apply SSet.chainComplex_hom_ext
    intro σ
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    have hi : (X.ιChainComplex (R := ModuleCat.of ℚ ℚ) σ).hom a =
        a • chainOfSimplex ℚ σ := by
      rw [chainOfSimplex, ← map_smul]
      simp
    change φ ((X.ιChainComplex (R := ModuleCat.of ℚ ℚ) σ).hom a) =
      ψ ((X.ιChainComplex (R := ModuleCat.of ℚ ℚ) σ).hom a)
    rw [hi, map_smul, map_smul, h]
  exact congrArg ModuleCat.Hom.hom hc

open scoped Simplicial in
private theorem hc9kc_relativeChain_simplex_zero (Y : TopCat.{0}) (B : Set Y) (k : ℕ)
    (σ : (TopCat.toSSet.obj Y) _⦋k⦌) (hσ : ∀ t, Y.toSSetObjEquiv _ σ t ∈ B) :
    ((relativeChainProjection ℚ (TopPair.ofSubset (X := Y) B)).f k).hom
      (chainOfSimplex ℚ σ) = 0 := by
  let τ := ((TopCat.of ↥B).toSSetObjEquiv _).symm
    ⟨fun t => ⟨Y.toSSetObjEquiv _ σ t, hσ t⟩, by fun_prop⟩
  have hτ : (TopCat.toSSet.map (TopPair.ofSubset (X := Y) B).map).app _ τ = σ := by
    apply (Y.toSSetObjEquiv _).injective
    rfl
  have hz := ConcreteCategory.congr_hom (congrArg (fun f ↦ f.f k)
    (subspaceChainMap_relativeChainProjection ℚ (TopPair.ofSubset (X := Y) B)))
    (chainOfSimplex ℚ τ)
  change ((relativeChainProjection ℚ _).f k).hom
    ((((chainPairFunctor ℚ).obj (TopPair.ofSubset (X := Y) B)).hom.f k).hom
      (chainOfSimplex ℚ τ)) = 0 at hz
  rw [← hτ, ← chainOfSimplex_map]
  exact hz

/-- A chain whose boundary consists of simplices in `B` is a relative cycle modulo `B`. -/
private theorem hc9kc_relativeCycle_of_span (Y : TopCat.{0}) (B : Set Y) {ι : Type}
    (F : ι → Set Y) (hF : ∀ i, F i ⊆ B) (N : ℕ)
    (x : ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).X N)
    (hx : ∀ m, (((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).d N m).hom x ∈
      KleimanProductCoordinatePart1.hc9kc_smallSpan Y F m) :
    (((relativeChainFunctor ℚ).obj (TopPair.ofSubset (X := Y) B)).d N
        ((ComplexShape.down ℕ).next N)).hom
      (((relativeChainProjection ℚ (TopPair.ofSubset (X := Y) B)).f N).hom x) = 0 := by
  have hd := ConcreteCategory.congr_hom
    ((relativeChainProjection ℚ (TopPair.ofSubset (X := Y) B)).comm N
      ((ComplexShape.down ℕ).next N)) x
  change (((relativeChainFunctor ℚ).obj (TopPair.ofSubset (X := Y) B)).d N _).hom
      (((relativeChainProjection ℚ (TopPair.ofSubset (X := Y) B)).f N).hom x) =
    ((relativeChainProjection ℚ (TopPair.ofSubset (X := Y) B)).f _).hom
      ((((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).d N _).hom x) at hd
  rw [hd]
  refine KleimanProductCoordinatePart1.hc9kc_smallSpan_le_ker Y F _
    ((relativeChainProjection ℚ (TopPair.ofSubset (X := Y) B)).f _).hom
    (fun σ i hσ => ?_) (hx _)
  exact hc9kc_relativeChain_simplex_zero Y B _ σ (fun t => hF i (hσ t))

private theorem hc9kc_pairing_transport_chainClass (Y : TopCat.{0}) {A B : Closeds Y}
    (h : A = B) {m n : ℕ} (k : m = n)
    (U : RelativeCohomology ℚ (TopPair.ofSubset (A : Set Y)ᶜ) m)
    (x : ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).X n)
    (hx : (((relativeChainFunctor ℚ).obj (TopPair.ofSubset (X := Y) (B : Set Y)ᶜ)).d n
        ((ComplexShape.down ℕ).next n)).hom
      (((relativeChainProjection ℚ (TopPair.ofSubset (X := Y) (B : Set Y)ᶜ)).f n).hom x) = 0)
    (hx' : (((relativeChainFunctor ℚ).obj (TopPair.ofSubset (X := Y) (A : Set Y)ᶜ)).d m
        ((ComplexShape.down ℕ).next m)).hom
      (((relativeChainProjection ℚ (TopPair.ofSubset (X := Y) (A : Set Y)ᶜ)).f m).hom
        ((((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).XIsoOfEq k.symm).hom.hom x))
          = 0) :
    relativeCohomologyEquivDualHomology ℚ _ n (hc9kc_transport h k U)
        (KleimanProductCoordinatePart1.hc9kc_chainClass _ n x hx) =
      relativeCohomologyEquivDualHomology ℚ _ m U (KleimanProductCoordinatePart1.hc9kc_chainClass _ m
        ((((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).XIsoOfEq k.symm).hom.hom x)
          hx') := by
  subst h k
  congr 1

open scoped Simplicial in
/-- A relative class whose representative is one on every vertex is a left unit. -/
private theorem hc9kc_relativeCup_unit (Y : TopCat.{0}) (S T : Closeds Y)
    (hS : (T : Set Y) ⊆ S) (q : ℕ)
    (u : LinearMap.ker (ccm15_relativeDual Y S 0).g.hom)
    (hu : ∀ σ : (TopCat.toSSet.obj Y) _⦋0⦌,
      relativeCochainToAbsolute ℚ (TopPair.ofSubset (S : Set Y)ᶜ) 0 u.1
        (chainOfSimplex ℚ σ) = 1)
    (V : RelativeCohomology ℚ (TopPair.ofSubset (T : Set Y)ᶜ) q) :
    ccm15_relativeCup Y S T 0 q
      (KleimanProductCoordinatePart1.hc9kc_dualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (S : Set Y)ᶜ)) 0 u) V =
      hc9kc_transport (A := T) (B := S ⊓ T) (by
          ext y
          simp only [Closeds.coe_inf, Set.mem_inter_iff, SetLike.mem_coe]
          exact ⟨fun h => ⟨hS h, h⟩, fun h => h.2⟩)
        (Nat.zero_add q).symm V := by
  obtain ⟨v, rfl⟩ := KleimanProductCoordinatePart1.hc9kc_dualClass_surjective _ q V
  apply (relativeCohomologyEquivDualHomology ℚ _ (0 + q)).injective
  apply LinearMap.ext
  intro h
  let F : Fin 2 → Set Y := ![(S : Set Y)ᶜ, (T : Set Y)ᶜ]
  have hopen : ∀ i, IsOpen (F i) := by
    intro i
    fin_cases i
    · exact S.isClosed.isOpen_compl
    · exact T.isClosed.isOpen_compl
  have hcover : ⋃ i, F i = ((S ⊓ T : Closeds Y) : Set Y)ᶜ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_compl_iff, Closeds.coe_inf, Set.mem_inter_iff,
      not_and_or, Fin.exists_fin_succ, Fin.exists_fin_zero, F, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Matrix.cons_val_one, Fin.succ_zero_eq_one]
    tauto
  obtain ⟨x, hx, rfl, hsmall⟩ := KleimanProductCoordinatePart1.hc9kc_exists_small_representative Y _ F hopen hcover
    (0 + q) h
  have hsm := KleimanProductCoordinatePart1.hc9kc_small_all Y F _ x hsmall
  have hF : ∀ i, ∃ bb, F i ⊆ ccm13_complementFamily Y (S : Set Y) (T : Set Y) bb := by
    intro i
    fin_cases i
    · exact ⟨false, fun y hy => hy⟩
    · exact ⟨true, fun y hy => hy⟩
  have hxc := KleimanProductCoordinatePart1.hc9kc_small_cycle Y _ _ F hF _ x hsm
  have hFT : ∀ i, F i ⊆ (T : Set Y)ᶜ := by
    intro i
    fin_cases i
    · exact fun y hy hT => hy (hS hT)
    · exact fun y hy => hy
  let x' := (((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ ℚ)).XIsoOfEq
    (Nat.zero_add q)).hom.hom x
  have hx' := hc9kc_relativeCycle_of_span Y _ F hFT q x'
    (KleimanProductCoordinatePart1.hc9kc_small_cast Y F (Nat.zero_add q) x hsm)
  rw [hc9kc_pairing_transport_chainClass Y _ (Nat.zero_add q).symm _ x hx hx',
    hc9kc_dualClass_chainClass]
  refine (KleimanProductCoordinatePart1.hc9kc_relativeCup_eval Y S T 0 q u v x hxc).trans ?_
  have hunit : relativeCochainToAbsolute ℚ (TopPair.ofSubset (S : Set Y)ᶜ) 0 u.1 =
      unitCochain (R := ℚ) Y := by
    apply hc9kc_cochain_ext
    intro σ
    exact (hu σ).trans (unitCochain_apply_simplex Y σ).symm
  unfold ccm13_relativeCupLift
  rw [hunit, one_cupCochain]
  rfl

/-! ## Coordinate products in every normal dimension -/

private theorem hc9kc_relativeCup_transport_left (Y : TopCat.{0}) {S S' : Closeds Y}
    (T : Closeds Y) (hS : S = S') {p p' : ℕ} (kp : p = p') (q : ℕ)
    (U : RelativeCohomology ℚ (TopPair.ofSubset (S : Set Y)ᶜ) p)
    (V : RelativeCohomology ℚ (TopPair.ofSubset (T : Set Y)ᶜ) q) :
    ccm15_relativeCup Y S' T p' q (hc9kc_transport hS kp U) V =
      hc9kc_transport (by rw [hS]) (by rw [kp]) (ccm15_relativeCup Y S T p q U V) := by
  subst hS kp
  rfl

private theorem hc9kc_relativeCup_transport_right (Y : TopCat.{0}) (S : Closeds Y)
    {T T' : Closeds Y} (hT : T = T') (p : ℕ) {q q' : ℕ} (kq : q = q')
    (U : RelativeCohomology ℚ (TopPair.ofSubset (S : Set Y)ᶜ) p)
    (V : RelativeCohomology ℚ (TopPair.ofSubset (T : Set Y)ᶜ) q) :
    ccm15_relativeCup Y S T' p q' U (hc9kc_transport hT kq V) =
      hc9kc_transport (by rw [hT]) (by rw [kq]) (ccm15_relativeCup Y S T p q U V) := by
  subst hT kq
  rfl

/-- The zero support of two normal-coordinate maps placed side by side. -/
theorem hc9kc_zeroSupport_append {Y : TopCat.{0}} {p q : ℕ} (f : C(Y, Fin p → ℂ))
    (g : C(Y, Fin q → ℂ)) :
    ccm17_zeroSupport Y (p + q) (hc9k_appendCoordinates f g) =
      ccm17_zeroSupport Y p f ⊓ ccm17_zeroSupport Y q g := by
  ext y
  change (Fin.append (f y) (g y) : Fin (p + q) → ℂ) = 0 ↔ f y = 0 ∧ g y = 0
  constructor
  · intro h
    refine ⟨funext fun i => ?_, funext fun i => ?_⟩
    · have := congrFun h (Fin.castAdd q i)
      rwa [Fin.append_left] at this
    · have := congrFun h (Fin.natAdd p i)
      rwa [Fin.append_right] at this
  · rintro ⟨h1, h2⟩
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact congrFun h1 j
    · rw [Fin.append_right]
      exact congrFun h2 j

open scoped Simplicial in
/-- The normal class of a map to `ℂ⁰` has a representative equal to one on every vertex. -/
private theorem hc9kc_normalClass_zero_rep (Y : TopCat.{0}) (f : C(Y, Fin 0 → ℂ)) :
    ∃ u : LinearMap.ker (ccm15_relativeDual Y (ccm17_zeroSupport Y 0 f) 0).g.hom,
      KleimanProductCoordinatePart1.hc9kc_dualClass _ 0 u = ccm17_normalClass Y 0 f ∧
      ∀ σ : (TopCat.toSSet.obj Y) _⦋0⦌,
        relativeCochainToAbsolute ℚ (TopPair.ofSubset (ccm17_zeroSupport Y 0 f : Set Y)ᶜ) 0
          u.1 (chainOfSimplex ℚ σ) = 1 := by
  obtain ⟨u₀, hu₀⟩ := KleimanProductCoordinatePart1.hc9kc_dualClass_surjective
    ((relativeChainFunctor ℚ).obj (puncturedPair ℂ 0)) 0 (normalizedPointCoclass 0)
  refine ⟨ShortComplex.moduleCatCycleMap (ShortComplex.linearDualMap
    ((HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (.down ℕ) 0).map
      ((relativeChainFunctor ℚ).map (ccm17_normalPair Y 0 f)))) u₀, ?_, ?_⟩
  · rw [← KleimanProductCoordinatePart1.hc9kc_dualClass_naturality, hu₀]
    rfl
  · intro σ
    have h := hc9kc_absolute_pullback (ccm17_normalPair Y 0 f) 0 u₀.1
    change relativeCochainToAbsolute ℚ _ 0
      (u₀.1.comp (((relativeChainFunctor ℚ).map (ccm17_normalPair Y 0 f)).f 0).hom)
        (chainOfSimplex ℚ σ) = 1
    rw [h, cochainMap_apply, chainOfSimplex_map]
    exact hc9kc_normalizedPointCoclass_zero_vertex u₀ hu₀ _

/-- The coordinate product with no head coordinates. -/
private theorem hc9kc_product_zero (Y : TopCat.{0}) (q : ℕ) (f : C(Y, Fin 0 → ℂ))
    (g : C(Y, Fin q → ℂ)) :
    ccm15_relativeCup Y (ccm17_zeroSupport Y 0 f) (ccm17_zeroSupport Y q g) (2 * 0) (2 * q)
        (ccm17_normalClass Y 0 f) (ccm17_normalClass Y q g) =
      hc9kc_transport (hc9kc_zeroSupport_append f g) (by ring)
        (ccm17_normalClass Y (0 + q) (hc9k_appendCoordinates f g)) := by
  obtain ⟨u, hu, hu1⟩ := hc9kc_normalClass_zero_rep Y f
  have hS : (ccm17_zeroSupport Y q g : Set Y) ⊆ ccm17_zeroSupport Y 0 f :=
    fun y _ => (show f y = 0 from funext fun i => i.elim0)
  have hU := hc9kc_relativeCup_unit Y _ _ hS (2 * q) u hu1 (ccm17_normalClass Y q g)
  rw [hu] at hU
  have happ : hc9kc_reindex (Nat.zero_add q) g = hc9k_appendCoordinates f g := by
    ext y i
    refine Fin.addCases (fun j => j.elim0) (fun j => ?_) i
    change g y (Fin.cast (Nat.zero_add q) (Fin.natAdd 0 j)) = Fin.append (f y) (g y) (Fin.natAdd 0 j)
    rw [Fin.append_right]
    exact congrArg (g y) (Fin.ext (by simp))
  rw [hc9kc_normalClass_congr Y (0 + q) happ, hc9kc_normalClass_reindex, hc9kc_transport_trans,
    hc9kc_transport_trans]
  exact hU

/-- The coordinate product of any two normal-coordinate maps.
Source: Bott--Tu, *Differential Forms in Algebraic Topology*, §6, Thom classes of direct sums. -/
theorem hc9kc_product_general (p : ℕ) : ∀ (Y : TopCat.{0}) (q : ℕ) (f : C(Y, Fin p → ℂ))
    (g : C(Y, Fin q → ℂ)),
    ccm15_relativeCup Y (ccm17_zeroSupport Y p f) (ccm17_zeroSupport Y q g) (2 * p) (2 * q)
        (ccm17_normalClass Y p f) (ccm17_normalClass Y q g) =
      hc9kc_transport (hc9kc_zeroSupport_append f g) (by ring)
        (ccm17_normalClass Y (p + q) (hc9k_appendCoordinates f g)) := by
  induction p with
  | zero => exact hc9kc_product_zero
  | succ p ih =>
    intro Y q f g
    let x : C(Y, Fin 1 → ℂ) := (ccm17_head p).comp f
    let r : C(Y, Fin p → ℂ) := (ccm17_tail p).comp f
    have hf : hc9kc_cons x r = f := by
      ext y i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · rfl
    have hN := (hc9kc_transport_eq_iff _ _ _ _).mp (hc9kc_divisor_product Y p x r).symm
    have e : p + q + 1 = p + 1 + q := by omega
    have hcons : hc9kc_reindex e (hc9k_appendCoordinates f g) =
        hc9kc_cons x (hc9k_appendCoordinates r g) := by
      ext y i
      simp only [hc9kc_reindex, hc9kc_cons, hc9k_appendCoordinates, ContinuousMap.coe_mk]
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.cons_zero, show (Fin.cast e 0 : Fin (p + 1 + q)) = Fin.castAdd q 0 from
          Fin.ext rfl, Fin.append_left]
        rfl
      · rw [Fin.cons_succ]
        refine Fin.addCases (fun k => ?_) (fun k => ?_) j
        · rw [show (Fin.cast e (Fin.castAdd q k).succ : Fin (p + 1 + q)) =
            Fin.castAdd q k.succ from Fin.ext rfl, Fin.append_left, Fin.append_left]
          rfl
        · rw [show (Fin.cast e (Fin.natAdd p k).succ : Fin (p + 1 + q)) =
            Fin.natAdd (p + 1) k from Fin.ext (by simp; omega), Fin.append_right,
            Fin.append_right]
    rw [hc9kc_normalClass_congr Y (p + 1) hf, hN, hc9kc_transport_trans,
      hc9kc_relativeCup_transport_left, hc9kc_relativeCup_assoc', hc9kc_transport_trans,
      ih Y q r g, hc9kc_relativeCup_transport_right, hc9kc_transport_trans,
      hc9kc_divisor_product Y (p + q) x (hc9k_appendCoordinates r g), hc9kc_transport_trans,
      hc9kc_normalClass_congr Y (p + q + 1) hcons, hc9kc_transport_trans,
      hc9kc_normalClass_reindex, hc9kc_transport_trans]

/-- The coordinate product in every normal dimension.
Source: Bott--Tu, *Differential Forms in Algebraic Topology*, §6, Thom classes of direct sums. -/
theorem hc9kc_coordinate_product (p q : ℕ) :
    ccm15_relativeCup (TopCat.of (Fin (p + q) → ℂ))
      (ccm17_zeroSupport (TopCat.of (Fin (p + q) → ℂ)) p (hc9k_coordinateHead p q))
      (ccm17_zeroSupport (TopCat.of (Fin (p + q) → ℂ)) q (hc9k_coordinateTail p q))
      (2 * p) (2 * q)
      (ccm17_normalClass (TopCat.of (Fin (p + q) → ℂ)) p (hc9k_coordinateHead p q))
      (ccm17_normalClass (TopCat.of (Fin (p + q) → ℂ)) q (hc9k_coordinateTail p q)) =
    hc9k_coordinateIntersectionClass p q := by
  have hid : (ContinuousMap.id (Fin (p + q) → ℂ) : C(TopCat.of (Fin (p + q) → ℂ), Fin (p + q) → ℂ)) =
      hc9k_appendCoordinates (hc9k_coordinateHead p q) (hc9k_coordinateTail p q) := by
    ext z i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact (Fin.append_left (fun k => z (Fin.castAdd q k)) (fun k => z (Fin.natAdd p k)) j).symm
    · exact (Fin.append_right (fun k => z (Fin.castAdd q k)) (fun k => z (Fin.natAdd p k)) j).symm
  have h1 := hc9kc_product_general p (TopCat.of (Fin (p + q) → ℂ)) q
    (hc9k_coordinateHead p q) (hc9k_coordinateTail p q)
  rw [h1, hc9kc_normalClass_congr _ (p + q) hid, hc9kc_transport_trans]
  have h2 : hc9k_coordinateIntersectionClass p q = hc9kc_transport rfl (by ring)
      (relativeCohomologyMap ℚ (2 * (p + q)) (hc9k_coordinateIntersectionPair p q)
        (normalizedPointCoclass (p + q))) :=
    hc9kc_eqRec_transport _ _ _
  rw [h2, ← hc9kc_transport_trans ((congrArg (ccm17_zeroSupport _ (p + q)) hid).trans
    (hc9kc_zeroSupport_append _ _)) rfl rfl (by ring)]
  congr 1
  exact hc9kc_transport_pullback (TopCat.of (Fin (p + q) → ℂ))
    (TopCat.of (Fin (p + q) → ℂ)) _ _ _ rfl _ _ _

/-- info: 'HodgeLean.Adapters.hc9kc_coordinate_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hc9kc_coordinate_product

/-- The normal class in dimension zero is a left unit for every relative support class.
Source: the relative Alexander--Whitney unit law, via the vertex normalization. -/
theorem a3cc2_relativeCup_normal_zero (Y : TopCat.{0}) (T : Closeds Y) (q : ℕ)
    (f : C(Y, Fin 0 → ℂ))
    (hT : T = ccm17_zeroSupport Y 0 f ⊓ T)
    (V : RelativeCohomology ℚ (TopPair.ofSubset (T : Set Y)ᶜ) q) :
    ccm15_relativeCup Y (ccm17_zeroSupport Y 0 f) T 0 q
      (ccm17_normalClass Y 0 f) V =
      hc9kc_transport hT (Nat.zero_add q).symm V := by
  obtain ⟨u, hu, hu1⟩ := hc9kc_normalClass_zero_rep Y f
  have hS : (T : Set Y) ⊆ ccm17_zeroSupport Y 0 f :=
    fun y _ => (show f y = 0 from Subsingleton.elim _ _)
  rw [← hu]
  exact hc9kc_relativeCup_unit Y _ T hS q u hu1 V

#print axioms a3cc2_relativeCup_normal_zero

open scoped Simplicial in
/-- Pulling back the zero-dimensional normal class gives a unit on a contained support.
Source: the relative Alexander--Whitney unit law and normalization on vertices. -/
theorem a3cc2_relativeCup_normalPair_zero (Y : TopCat.{0}) (S T : Closeds Y)
    (hS : (T : Set Y) ⊆ S) (hT : T = S ⊓ T) (q : ℕ)
    (f : TopPair.ofSubset (S : Set Y)ᶜ ⟶ puncturedPair ℂ 0)
    (V : RelativeCohomology ℚ (TopPair.ofSubset (T : Set Y)ᶜ) q) :
    ccm15_relativeCup Y S T 0 q
      (relativeCohomologyMap ℚ 0 f (normalizedPointCoclass 0)) V =
      hc9kc_transport hT (Nat.zero_add q).symm V := by
  obtain ⟨u₀, hu₀⟩ := KleimanProductCoordinatePart1.hc9kc_dualClass_surjective
    ((relativeChainFunctor ℚ).obj (puncturedPair ℂ 0)) 0 (normalizedPointCoclass 0)
  let u := ShortComplex.moduleCatCycleMap (ShortComplex.linearDualMap
    ((HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (.down ℕ) 0).map
      ((relativeChainFunctor ℚ).map f))) u₀
  have hu : KleimanProductCoordinatePart1.hc9kc_dualClass _ 0 u =
      relativeCohomologyMap ℚ 0 f (normalizedPointCoclass 0) := by
    rw [← KleimanProductCoordinatePart1.hc9kc_dualClass_naturality, hu₀]
    rfl
  have hu1 : ∀ σ : (TopCat.toSSet.obj Y) _⦋0⦌,
      relativeCochainToAbsolute ℚ (TopPair.ofSubset (S : Set Y)ᶜ) 0 u.1
        (chainOfSimplex ℚ σ) = 1 := by
    intro σ
    have hpull := hc9kc_absolute_pullback f 0 u₀.1
    change relativeCochainToAbsolute ℚ _ 0
      (u₀.1.comp (((relativeChainFunctor ℚ).map f).f 0).hom) (chainOfSimplex ℚ σ) = 1
    rw [hpull, cochainMap_apply, chainOfSimplex_map]
    exact hc9kc_normalizedPointCoclass_zero_vertex u₀ hu₀ _
  rw [← hu]
  exact hc9kc_relativeCup_unit Y S T hS q u hu1 V

#print axioms a3cc2_relativeCup_normalPair_zero

open scoped Simplicial in
private theorem a3cc2_relativeCup_unit_right (Y : TopCat.{0}) (S T : Closeds Y)
    (hT : (S : Set Y) ⊆ T) (p : ℕ)
    (v : LinearMap.ker (ccm15_relativeDual Y T 0).g.hom)
    (hv : ∀ σ : (TopCat.toSSet.obj Y) _⦋0⦌,
      relativeCochainToAbsolute ℚ (TopPair.ofSubset (T : Set Y)ᶜ) 0 v.1
        (chainOfSimplex ℚ σ) = 1)
    (U : RelativeCohomology ℚ (TopPair.ofSubset (S : Set Y)ᶜ) p) :
    ccm15_relativeCup Y S T p 0 U
      (KleimanProductCoordinatePart1.hc9kc_dualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (T : Set Y)ᶜ)) 0 v) =
      hc9kc_transport (A := S) (B := S ⊓ T) (by
          ext y
          simp only [Closeds.coe_inf, Set.mem_inter_iff, SetLike.mem_coe]
          exact ⟨fun h => ⟨h, hT h⟩, fun h => h.1⟩) rfl U := by
  obtain ⟨u, rfl⟩ := KleimanProductCoordinatePart1.hc9kc_dualClass_surjective _ p U
  apply (relativeCohomologyEquivDualHomology ℚ _ (p + 0)).injective
  apply LinearMap.ext
  intro h
  let F : Fin 2 → Set Y := ![(S : Set Y)ᶜ, (T : Set Y)ᶜ]
  have hopen : ∀ i, IsOpen (F i) := by
    intro i
    fin_cases i
    · exact S.isClosed.isOpen_compl
    · exact T.isClosed.isOpen_compl
  have hcover : ⋃ i, F i = ((S ⊓ T : Closeds Y) : Set Y)ᶜ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_compl_iff, Closeds.coe_inf, Set.mem_inter_iff,
      not_and_or, Fin.exists_fin_succ, Fin.exists_fin_zero, F, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    tauto
  obtain ⟨x, hx, rfl, hsmall⟩ := KleimanProductCoordinatePart1.hc9kc_exists_small_representative Y _ F hopen hcover p h
  have hsm := KleimanProductCoordinatePart1.hc9kc_small_all Y F _ x hsmall
  have hF : ∀ i, ∃ bb, F i ⊆ ccm13_complementFamily Y (S : Set Y) (T : Set Y) bb := by
    intro i
    fin_cases i
    · exact ⟨false, fun y hy => hy⟩
    · exact ⟨true, fun y hy => hy⟩
  have hxc := KleimanProductCoordinatePart1.hc9kc_small_cycle Y _ _ F hF _ x hsm
  have hFS : ∀ i, F i ⊆ (S : Set Y)ᶜ := by
    intro i
    fin_cases i
    · exact fun y hy => hy
    · exact fun y hy hS => hy (hT hS)
  have hx' := hc9kc_relativeCycle_of_span Y _ F hFS p x hsm
  refine (KleimanProductCoordinatePart1.hc9kc_relativeCup_eval Y S T p 0 u v x hxc).trans ?_
  refine Eq.trans ?_ ((hc9kc_dualClass_chainClass _ p u x hx').symm.trans
    (hc9kc_pairing_transport_chainClass Y _ rfl _ x hx hx').symm)
  have hunit : relativeCochainToAbsolute ℚ (TopPair.ofSubset (T : Set Y)ᶜ) 0 v.1 =
      unitCochain (R := ℚ) Y := by
    apply hc9kc_cochain_ext
    intro σ
    exact (hv σ).trans (unitCochain_apply_simplex Y σ).symm
  unfold ccm13_relativeCupLift
  rw [hunit, cupCochain_one]
  rfl

open scoped Simplicial in
/-- The zero-dimensional normal class acts as a right unit on a contained support.
Source: the relative Alexander--Whitney unit law and normalization on vertices. -/
theorem a3cc2_relativeCup_normalPair_zero_right (Y : TopCat.{0}) (S T : Closeds Y)
    (hT : (S : Set Y) ⊆ T) (hS : S = S ⊓ T) (p : ℕ)
    (f : TopPair.ofSubset (T : Set Y)ᶜ ⟶ puncturedPair ℂ 0)
    (U : RelativeCohomology ℚ (TopPair.ofSubset (S : Set Y)ᶜ) p) :
    ccm15_relativeCup Y S T p 0 U
      (relativeCohomologyMap ℚ 0 f (normalizedPointCoclass 0)) =
      hc9kc_transport hS rfl U := by
  obtain ⟨v₀, hv₀⟩ := KleimanProductCoordinatePart1.hc9kc_dualClass_surjective
    ((relativeChainFunctor ℚ).obj (puncturedPair ℂ 0)) 0 (normalizedPointCoclass 0)
  let v := ShortComplex.moduleCatCycleMap (ShortComplex.linearDualMap
    ((HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (.down ℕ) 0).map
      ((relativeChainFunctor ℚ).map f))) v₀
  have hv : KleimanProductCoordinatePart1.hc9kc_dualClass _ 0 v =
      relativeCohomologyMap ℚ 0 f (normalizedPointCoclass 0) := by
    rw [← KleimanProductCoordinatePart1.hc9kc_dualClass_naturality, hv₀]
    rfl
  have hv1 : ∀ σ : (TopCat.toSSet.obj Y) _⦋0⦌,
      relativeCochainToAbsolute ℚ (TopPair.ofSubset (T : Set Y)ᶜ) 0 v.1
        (chainOfSimplex ℚ σ) = 1 := by
    intro σ
    have hpull := hc9kc_absolute_pullback f 0 v₀.1
    change relativeCochainToAbsolute ℚ _ 0
      (v₀.1.comp (((relativeChainFunctor ℚ).map f).f 0).hom) (chainOfSimplex ℚ σ) = 1
    rw [hpull, cochainMap_apply, chainOfSimplex_map]
    exact hc9kc_normalizedPointCoclass_zero_vertex v₀ hv₀ _
  rw [← hv]
  exact a3cc2_relativeCup_unit_right Y S T hT p v hv1 U

#print axioms a3cc2_relativeCup_normalPair_zero_right

end HodgeLean.Adapters
