module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicLevelDefs
public import HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLevel
import all HodgeLean.Ported.FLT.P2M.Sol.S_GoodReductionJacobian_RelativeGroupLaw_setOf_finComb_injective_and_forall_torsion_exists_baseChange_eq_preimage

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObj (IsLevelBasis)

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

local notation "spec(" α ")" => Spec.map (CommRingCat.ofHom α)
local notation "test(" q ")" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom q))

open P2MW.S_GoodReductionJacobian_RelativeGroupLaw_setOf_finComb_injective_and_forall_torsion_exists_baseChange_eq_preimage

namespace G34RetainedCubicOrderedLevelProofs

private def pointAlongIso {X X' T : Scheme} {f : X ⟶ Spec ↧ℂ} {f' : X' ⟶ Spec ↧ℂ}
    (e : X ≅ X') (he : e.hom ≫ f' = f) {u : T ⟶ Spec ↧ℂ}
    (x : SchemeHomOver u f) : SchemeHomOver u f' :=
  ⟨x.1 ≫ e.hom, by rw [Category.assoc, he, x.2]⟩

open scoped CategoryTheory.MonObj in
set_option maxHeartbeats 400000 in
private theorem pointAlongIso_mul {X X' T : Scheme} {f : X ⟶ Spec ↧ℂ} {f' : X' ⟶ Spec ↧ℂ}
    (M : RelativeGroupLaw ℂ f) (e : X ≅ X') (he : e.hom ≫ f' = f)
    {u : T ⟶ Spec ↧ℂ} (x y : SchemeHomOver u f) :
    pointAlongIso e he (M.mul u x y) =
      (transportFibreLaw M e he).mul u (pointAlongIso e he x) (pointAlongIso e he y) := by
  let _ := M.grpObjOverMk
  let E : Over.mk f ≅ Over.mk f' := Over.isoMk (f := Over.mk f) (g := Over.mk f') e he
  let _ : GrpObj (Over.mk f') := GrpObj.ofIso E
  have : IsMonHom E.hom := isMonHom_ofIso E
  let a := schemeHomOverToOverHom x
  let b := schemeHomOverToOverHom y
  apply Subtype.ext
  have hm := congrArg (fun m : Over.mk u ⟶ Over.mk f' => m.left) (MonObj.mul_comp a b E.hom)
  change (M.mul u x y).1 ≫ e.hom = ((a ≫ E.hom) * (b ≫ E.hom)).left
  exact (congrArg (fun z : SchemeHomOver u f => z.1 ≫ e.hom)
    (M.overHomToSchemeHomOver_mul u a b)).symm.trans hm

private def comparedPoint {S : Type} [CommRing S] {X Y T : Scheme}
    {f : Y ⟶ Spec ↧S} {g : X ⟶ Spec ↧ℂ}
    {v : Spec ↧ℂ ⟶ Spec ↧S} (e : X ≅ pullback f v)
    (he : e.hom ≫ pullback.snd f v = g)
    {u : T ⟶ Spec ↧ℂ} {t : T ⟶ Spec ↧S} (ht : u ≫ v = t)
    (x : SchemeHomOver u g) : SchemeHomOver t f :=
  let q := RelativeGroupLaw.baseChangePointToBase v (pointAlongIso e he x)
  ⟨q.1, q.2.trans ht⟩

set_option maxHeartbeats 400000 in
private theorem comparedPoint_bijective {S : Type} [CommRing S] {X Y T : Scheme}
    {f : Y ⟶ Spec ↧S} {g : X ⟶ Spec ↧ℂ}
    {v : Spec ↧ℂ ⟶ Spec ↧S} (e : X ≅ pullback f v)
    (he : e.hom ≫ pullback.snd f v = g)
    {u : T ⟶ Spec ↧ℂ} {t : T ⟶ Spec ↧S} (ht : u ≫ v = t) :
    Function.Bijective (comparedPoint e he ht) := by
  have hj : (e.hom ≫ pullback.fst f v) ≫ f = g ≫ v := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, he]
  have sq : IsPullback (e.hom ≫ pullback.fst f v) g f v :=
    IsPullback.of_iso_pullback ⟨hj⟩ e rfl he
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply sq.hom_ext
    · have h := congrArg Subtype.val hxy
      simpa only [comparedPoint, RelativeGroupLaw.baseChangePointToBase_coe, pointAlongIso,
        Category.assoc] using h
    · exact x.2.trans y.2.symm
  · intro x
    have hx : x.1 ≫ f = u ≫ v := x.2.trans ht.symm
    refine ⟨⟨sq.lift x.1 u hx, sq.lift_snd _ _ _⟩, Subtype.ext ?_⟩
    change (sq.lift x.1 u hx ≫ e.hom) ≫ pullback.fst f v = x.1
    rw [Category.assoc, sq.lift_fst]

set_option maxHeartbeats 400000 in
private theorem comparedPoint_mul {S : Type} [CommRing S] {X Y T : Scheme}
    {f : Y ⟶ Spec ↧S} {g : X ⟶ Spec ↧ℂ}
    {v : Spec ↧ℂ ⟶ Spec ↧S} (L : RelativeGroupLaw S f) (M : RelativeGroupLaw ℂ g)
    (e : X ≅ pullback f v) (he : e.hom ≫ pullback.snd f v = g)
    (hL : L.baseChange v = transportFibreLaw M e he)
    {u : T ⟶ Spec ↧ℂ} {t : T ⟶ Spec ↧S} (ht : u ≫ v = t)
    (x y : SchemeHomOver u g) :
    comparedPoint e he ht (M.mul u x y) =
      L.mul t (comparedPoint e he ht x) (comparedPoint e he ht y) := by
  subst t
  change RelativeGroupLaw.baseChangePointToBase v (pointAlongIso e he (M.mul u x y)) =
    L.mul (u ≫ v) (RelativeGroupLaw.baseChangePointToBase v (pointAlongIso e he x))
      (RelativeGroupLaw.baseChangePointToBase v (pointAlongIso e he y))
  rw [pointAlongIso_mul M, ← hL, RelativeGroupLaw.baseChangePointToBase_mul]

set_option maxHeartbeats 400000 in
private theorem comparedBasisAt {S k : Type} [CommRing S] [Field k] [IsAlgClosed k]
    {Y : Scheme} {f : Y ⟶ Spec ↧S} {d n : ℕ}
    (L : RelativeGroupLaw S f) (X : PolarisedAbelianScheme 8 d n ℂ)
    {v : Spec ↧ℂ ⟶ Spec ↧S} (e : X.A ≅ pullback f v)
    (he : e.hom ≫ pullback.snd f v = X.f) (hL : L.baseChange v = transportFibreLaw X.L e he)
    (α : ℂ →+* k) {t : Spec ↧k ⟶ Spec ↧S} (ht : spec(α) ≫ v = t) :
    let P := fun l => comparedPoint e he ht (schemeHomOverComp (spec(α)) (Category.comp_id _) (X.P l))
    (∀ c c' : Fin 16 → Fin n,
      L.finComb t P (fun l => (c l : ℕ)) = L.finComb t P (fun l => (c' l : ℕ)) → c = c') ∧
    (∀ Q : SchemeHomOver t f, L.nsmul t n Q = L.one t →
      ∃ c : Fin 16 → Fin n, L.finComb t P (fun l => (c l : ℕ)) = Q) := by
  let P' := fun l : Fin 16 => schemeHomOverComp (spec(α)) (Category.comp_id _) (X.P l)
  let Φ := comparedPoint e he ht
  have hm := comparedPoint_mul L X.L e he hL ht
  have hb := comparedPoint_bijective e he ht
  have hcomb (c : Fin 16 → Fin n) := LvKit.map_finComb L X.L Φ hm P' (fun l => (c l : ℕ))
  refine ⟨?_, ?_⟩
  · intro c c' hcc'
    exact X.P_indep k α c c' (hb.1 ((hcomb c).trans (hcc'.trans (hcomb c').symm)))
  · intro Q hQ
    obtain ⟨x, rfl⟩ := hb.2 Q
    have h1 : Φ (X.L.one (spec(α))) = L.one t := by
      simpa only [RelativeGroupLaw.nsmul_zero] using LvKit.map_nsmul L X.L Φ hm 0 (X.L.one (spec(α)))
    have htorsion := hb.1 ((LvKit.map_nsmul L X.L Φ hm n x).trans (hQ.trans h1.symm))
    obtain ⟨c, hcx⟩ := X.P_span k α x htorsion
    exact ⟨c, (hcomb c).symm.trans (congrArg Φ hcx)⟩

set_option maxHeartbeats 400000 in
theorem retainedCubic_orderedLevel_aux
    {S W : Type} [CommRing S] [Algebra ℂ S]
    {Y A : Scheme} (f : Y ⟶ Spec ↧S) (L : RelativeGroupLaw S f)
    (hc : L.IsCommutative) (hf : AbelianSchemePropertyBundle S f)
    (ι : Y ⟶ A) [IsClosedImmersion ι] (p : A ⟶ Spec ↧S) [IsSeparated p]
    (hι : ι ≫ p = f) (q : W → S →ₐ[ℂ] ℂ)
    (hdetect : ∀ r : S, (∀ w, q w r = 0) → r = 0)
    {d n : ℕ} (hn : 3 ≤ n) (F : W → PolarisedAbelianScheme 8 d n ℂ)
    (e : ∀ w, (F w).A ≅ pullback f (test(q w)))
    (e_over : ∀ w, (e w).hom ≫ pullback.snd f (test(q w)) = (F w).f)
    (hL : ∀ w, L.baseChange (test(q w)) = transportFibreLaw (F w).L (e w) (e_over w))
    (η : Fin 17 → SchemeHomOver (𝟙 (Spec ↧S)) p)
    (hη : ∀ w (l : Fin 16),
      ((F w).P l).1 ≫ (e w).hom ≫ pullback.fst f (test(q w)) ≫ ι = test(q w) ≫ (η l.succ).1) :
    IsFinite (L.schemeKerStr n) ∧ Etale (L.schemeKerStr n) ∧
      ∃ (Pker : Fin 16 → SchemeHomOver (𝟙 (Spec ↧S)) (L.schemeKerStr n))
        (P : Fin 16 → SchemeHomOver (𝟙 (Spec ↧S)) f),
        IsLevelBasis L 8 n P ∧
          ∀ l, (Pker l).1 ≫ pullback.fst (L.schemeNsmul n) (L.one (𝟙 _)).1 = (P l).1 ∧
            (P l).1 ≫ ι = (η l.succ).1 ∧
            ∀ w, ((F w).P l).1 ≫ (e w).hom ≫ pullback.fst f (test(q w)) =
              test(q w) ≫ (P l).1 := by
  let levelAt (w : W) (l : Fin 16) : SchemeHomOver (test(q w)) f :=
    comparedPoint (e w) (e_over w) (Category.id_comp _) ((F w).P l)
  have hlevelAt (w : W) (l : Fin 16) :
      (levelAt w l).1 = ((F w).P l).1 ≫ (e w).hom ≫ pullback.fst f (test(q w)) :=
    Category.assoc _ _ _
  have htAt (w : W) (l : Fin 16) :
      L.nsmul (test(q w)) n (levelAt w l) = L.one (test(q w)) := by
    let Φ := comparedPoint (e w) (e_over w) (Category.id_comp (test(q w)))
    have hΦ := comparedPoint_mul L (F w).L (e w) (e_over w) (hL w) (Category.id_comp _)
    have h1 : Φ ((F w).L.one (𝟙 _)) = L.one (test(q w)) := by
      simpa only [RelativeGroupLaw.nsmul_zero] using
        LvKit.map_nsmul L (F w).L Φ hΦ 0 ((F w).L.one (𝟙 _))
    calc
      L.nsmul (test(q w)) n (levelAt w l) =
          Φ ((F w).L.nsmul (𝟙 _) n ((F w).P l)) :=
        (LvKit.map_nsmul L (F w).L Φ hΦ n ((F w).P l)).symm
      _ = Φ ((F w).L.one (𝟙 _)) := congrArg Φ ((F w).P_torsion l)
      _ = L.one (test(q w)) := h1
  have hnℂ : IsUnit (n : ℂ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hnS : IsUnit (n : S) := by
    simpa only [map_natCast] using hnℂ.map (algebraMap ℂ S)
  obtain ⟨hfin, het, Pker, P, hb, hP⟩ :=
    HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus.exists_orderedLevelSections_of_closedIncidence
      L hc hf ι p hι q hdetect 8 n hnS (fun l => η l.succ) levelAt htAt
      (fun w l => by simpa only [hlevelAt, Category.assoc] using hη w l) (by
        intro w k _ _ sk u hu
        obtain ⟨α, rfl⟩ := Spec.map_surjective u
        let sections := fun l : Fin 16 =>
          comparedPoint (e w) (e_over w) hu (schemeHomOverComp (Spec.map α) (Category.comp_id _) ((F w).P l))
        have hsections : sections = (fun l => schemeHomOverComp (Spec.map α) hu (levelAt w l)) := by
          funext l
          apply Subtype.ext
          simp only [sections, comparedPoint, RelativeGroupLaw.baseChangePointToBase_coe, pointAlongIso,
            levelAt, GoodReductionJacobian.schemeHomOverComp_coe, Category.assoc]
        have h := comparedBasisAt L (F w) (e w) (e_over w) (hL w) α.hom hu
        change (∀ c c' : Fin 16 → Fin n, L.finComb (spec(sk)) sections (fun l => (c l : ℕ)) =
            L.finComb (spec(sk)) sections (fun l => (c' l : ℕ)) → c = c') ∧
          (∀ Q : SchemeHomOver (spec(sk)) f, L.nsmul (spec(sk)) n Q = L.one (spec(sk)) →
            ∃ c : Fin 16 → Fin n, L.finComb (spec(sk)) sections (fun l => (c l : ℕ)) = Q) at h
        rw [hsections] at h
        exact h)
  refine ⟨hfin, het, Pker, P, hb, fun l => ⟨(hP l).1, ?_, fun w => (hlevelAt w l).symm.trans ((hP l).2 w)⟩⟩
  have hp : ((P l).1 ≫ ι) ≫ p = 𝟙 _ := by rw [Category.assoc, hι, (P l).2]
  have : IsClosedImmersion (((P l).1 ≫ ι) ≫ p) := by rw [hp]; infer_instance
  have : IsClosedImmersion ((P l).1 ≫ ι) := IsClosedImmersion.of_comp _ p
  have : IsClosedImmersion ((η l.succ).1 ≫ p) := by rw [(η l.succ).2]; infer_instance
  have : IsClosedImmersion (η l.succ).1 := IsClosedImmersion.of_comp _ p
  obtain ⟨s, hs, _⟩ :=
    HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus.existsUnique_embeddedSection_of_detectingEvaluations
      ((P l).1 ≫ ι) p (η l.succ).1 (η l.succ).2 q hdetect (fun w => test(q w)) (fun w => by
        rw [← Category.assoc, ← (hP l).2 w, hlevelAt]
        exact hη w l)
  have hs_id : s = 𝟙 _ := by simpa only [hp, Category.comp_id] using hs.1
  simpa only [hs_id, Category.id_comp] using hs.2.1

#print axioms retainedCubic_orderedLevel_aux

end G34RetainedCubicOrderedLevelProofs

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
