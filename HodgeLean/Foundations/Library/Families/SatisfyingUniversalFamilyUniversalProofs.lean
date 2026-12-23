module

public import HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamilyClassifying

@[expose] public section

/-! # Proof of the two universal-property steps of H-mod unit A2u-2P (round 2)

`isPullback_of_forall_openImmersion_aux` (step U-loc): a commutative square over `Spec S` is a
pullback square once its restrictions over the members of an affine open cover of `Spec S` are.
`exists_classifyingHom_aux` (step U-glue): the local classifying morphisms of an object `X` into
the glued scheme (base changes of the pieces, unique by rigidity) glue to one morphism
`X.A ⟶ glued` over the classifying point of `X`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily

/-- Proof of `isPullback_of_forall_openImmersion`. Source: Hartshorne, *Algebraic Geometry* (1977),
Thm. II.3.3, Steps 3 and 7 (fibre products are local on the base and glued from affine pieces;
citation not checked against the text); Mathlib `AlgebraicGeometry.IsZariskiLocalAtTarget`
(isomorphisms are local at the target; citation not checked against the text). -/
theorem isPullback_of_forall_openImmersion_aux {S : Type} [CommRing S] {A G M : Scheme.{0}}
    {f : A ⟶ Spec (CommRingCat.of S)} {c : A ⟶ G} {q : G ⟶ M} {p : Spec (CommRingCat.of S) ⟶ M}
    (w : c ≫ q = f ≫ p)
    (H : ∀ x : Spec (CommRingCat.of S), ∃ (R : Type) (_ : CommRing R) (φ : S →+* R),
      IsOpenImmersion (Spec.map (CommRingCat.ofHom φ)) ∧
      x ∈ Set.range (Spec.map (CommRingCat.ofHom φ)) ∧
      ∃ (A' : Scheme.{0}) (f' : A' ⟶ Spec (CommRingCat.of R)) (c' : A' ⟶ A),
        IsPullback c' f' f (Spec.map (CommRingCat.ofHom φ)) ∧
        IsPullback (c' ≫ c) f' q (Spec.map (CommRingCat.ofHom φ) ≫ p)) :
    IsPullback c f q p := by
  choose R hR φ hφ hx A' f' c' h1 h2 using H
  have hcov : ∀ z : ↑(pullback q p), ∃ (x : Spec (CommRingCat.of S))
      (y : ↑(pullback (pullback.snd q p) (Spec.map (CommRingCat.ofHom (φ x))))),
      pullback.fst (pullback.snd q p) (Spec.map (CommRingCat.ofHom (φ x))) y = z := by
    intro z
    obtain ⟨v, hv⟩ := hx (pullback.snd q p z)
    obtain ⟨y, hy, -⟩ := Scheme.Pullback.exists_preimage_pullback z v hv.symm
    exact ⟨_, y, hy⟩
  have hopen : ∀ x : Spec (CommRingCat.of S),
      IsOpenImmersion (pullback.fst (pullback.snd q p) (Spec.map (CommRingCat.ofHom (φ x)))) :=
    fun x ↦ by
      have := hφ x
      infer_instance
  have hiso : ∀ x : Spec (CommRingCat.of S), IsIso (pullback.snd (pullback.lift c f w)
      (pullback.fst (pullback.snd q p) (Spec.map (CommRingCat.ofHom (φ x))))) := by
    intro x
    have t := IsPullback.of_hasPullback (pullback.snd q p) (Spec.map (CommRingCat.ofHom (φ x)))
    have hpaste := t.paste_horiz (IsPullback.of_hasPullback q p)
    have he1 := IsPullback.isoIsPullback_hom_fst _ _ (h2 x) hpaste
    have he2 := IsPullback.isoIsPullback_hom_snd _ _ (h2 x) hpaste
    generalize IsPullback.isoIsPullback _ _ (h2 x) hpaste = e at he1 he2
    have hsq : c' x ≫ pullback.lift c f w =
        e.hom ≫ pullback.fst (pullback.snd q p) (Spec.map (CommRingCat.ofHom (φ x))) := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, he1]
      · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.condition,
          ← Category.assoc, he2]
        exact (h1 x).w
    have s : IsPullback (c' x)
        (e.hom ≫ pullback.snd (pullback.snd q p) (Spec.map (CommRingCat.ofHom (φ x))))
        (pullback.lift c f w ≫ pullback.snd q p) (Spec.map (CommRingCat.ofHom (φ x))) := by
      rw [he2, pullback.lift_snd]
      exact h1 x
    have hleft := IsPullback.of_bot s hsq t
    rw [← hleft.isoPullback_inv_snd]
    infer_instance
  let 𝒱 : (pullback q p).OpenCover := Scheme.Cover.mkOfCovers (Spec (CommRingCat.of S))
    (fun x ↦ pullback (pullback.snd q p) (Spec.map (CommRingCat.ofHom (φ x))))
    (fun x ↦ pullback.fst (pullback.snd q p) (Spec.map (CommRingCat.ofHom (φ x)))) hcov hopen
  have : IsIso (pullback.lift c f w) :=
    (MorphismProperty.isomorphisms.iff _).mp
      (IsZariskiLocalAtTarget.of_openCover 𝒱 (fun x ↦ hiso x))
  exact IsPullback.of_iso_pullback ⟨w⟩ (asIso (pullback.lift c f w))
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

/-- Proof of `exists_classifyingHom`. Source: Mathlib `AlgebraicGeometry.Scheme.Cover.glueMorphisms`
(checked against Mathlib source); FLT port of anthropics/fermats-last-theorem at 6e837e75,
`PolarisedAbelianScheme.eq_of_isPullback_of_isPullback_of_three_le_of_locally` (rigidity, checked
against source); Mumford, *Geometric Invariant Theory*, 3rd ed. (1994), §5.1, Def. 5.6 (citation not
checked against the text). -/
theorem exists_classifyingHom_aux {g d n : ℕ} (hn : 3 ≤ n)
    {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
    (hQ : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    {𝒪 : Type} [CommRing 𝒪] (hn' : IsUnit ((n : ℕ) : 𝒪)) {M : Scheme.{0}}
    {πM : M ⟶ Spec (CommRingCat.of 𝒪)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt)
    (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
    (X : PolarisedAbelianScheme.Satisfying g d n Q S) :
    ∃ c : X.val.A ⟶ (gluingData hn hQ hn' hM).glued,
      c ≫ (gluingData hn hQ hn' hM).toBase = X.val.f ≫ (pt S s X).1 ∧
      ∀ (R : Type) [CommRing R] (φ : S →+* R) (U : M.affineOpens) (ψ : Γ(M, U.1) →+* R),
        Spec.map (CommRingCat.ofHom φ) ≫ (pt S s X).1 =
          Spec.map (CommRingCat.ofHom ψ) ≫ U.2.fromSpec →
        ∀ (X' : PolarisedAbelianScheme g d n R) (c' : X'.A ⟶ X.val.A)
          (e : X'.A ⟶ (piece hM U).val.A),
          IsLocalPullbackHom (Spec.map (CommRingCat.ofHom φ)) X.val X' c' →
          IsLocalPullbackHom (Spec.map (CommRingCat.ofHom ψ)) (piece hM U).val X' e →
          c' ≫ c = e ≫ colimit.ι (gluingData hn hQ hn' hM).functor U := by
  have key : ∀ x : Spec (CommRingCat.of S), ∃ (R : Type) (_ : CommRing R) (φ : S →+* R)
      (U : M.affineOpens) (ψ : Γ(M, U.1) →+* R) (u : PolarisedAbelianScheme g d n R)
      (c : u.A ⟶ X.val.A) (e : u.A ⟶ (piece hM U).val.A),
      IsOpenImmersion (Spec.map (CommRingCat.ofHom φ)) ∧
      x ∈ Set.range (Spec.map (CommRingCat.ofHom φ)) ∧
      Spec.map (CommRingCat.ofHom φ) ≫ (pt S s X).1 =
        Spec.map (CommRingCat.ofHom ψ) ≫ U.2.fromSpec ∧
      IsLocalPullbackHom (Spec.map (CommRingCat.ofHom φ)) X.val u c ∧
      IsLocalPullbackHom (Spec.map (CommRingCat.ofHom ψ)) (piece hM U).val u e := by
    intro x
    obtain ⟨R, _, φ, U, hφ, hx, hU⟩ := exists_openImmersion_specMap (pt S s X).1 x
    obtain ⟨ψ, hψ⟩ := exists_ringHom_comp_fromSpec _ U hU
    obtain ⟨u', hu'⟩ := PolarisedAbelianScheme.exists_isPullback_univ φ X.val
    obtain ⟨c', hc'⟩ := isLocalPullbackHom_of_isPullback hu'
    let X' : PolarisedAbelianScheme.Satisfying g d n Q R := ⟨u', hQ S R φ X.val u' hu' X.prop⟩
    have hpt : (pt R (Spec.map (CommRingCat.ofHom φ) ≫ s) X').1 =
        Spec.map (CommRingCat.ofHom ψ) ≫ U.2.fromSpec :=
      (hM.pt_pullback S R φ s _ rfl X X' hu').trans hψ
    obtain ⟨e, he⟩ := exists_localPullbackHom_piece hQ hM U ψ X' hpt
    exact ⟨R, inferInstance, φ, U, ψ, u', c', e, hφ, hx, hψ, hc', he⟩
  choose Rx hRx φx Ux ψx ux cx ex hφx hxx hpx hcx hex using key
  have hcov : ∀ a : ↑X.val.A, ∃ (x : Spec (CommRingCat.of S)) (b : ↑(ux x).A), cx x b = a := by
    intro a
    obtain ⟨v, hv⟩ := hxx (X.val.f a)
    obtain ⟨b, hb, -⟩ := exists_preimage_of_isPullback (hcx (X.val.f a)).fst a v hv.symm
    exact ⟨_, b, hb⟩
  have hopen : ∀ x, IsOpenImmersion (cx x) :=
    fun x ↦ isOpenImmersion_of_isLocalPullbackHom (hcx x) (hφx x)
  let 𝒲 : X.val.A.OpenCover :=
    Scheme.Cover.mkOfCovers (Spec (CommRingCat.of S)) (fun x ↦ (ux x).A) cx hcov hopen
  have hover : ∀ x y, pullback.fst (cx x) (cx y) ≫ ex x ≫
      colimit.ι (gluingData hn hQ hn' hM).functor (Ux x) =
      pullback.snd (cx x) (cx y) ≫ ex y ≫ colimit.ι (gluingData hn hQ hn' hM).functor (Ux y) := by
    intro x y
    apply hom_ext_of_forall_openImmersion
    intro z
    have h₁ : X.val.f ((pullback.fst (cx x) (cx y) ≫ cx x) z) =
        Spec.map (CommRingCat.ofHom (φx x)) ((ux x).f (pullback.fst (cx x) (cx y) z)) := by
      simp only [← Scheme.Hom.comp_apply, Category.assoc, (hcx x).fst.w]
    have h₂ : X.val.f ((pullback.fst (cx x) (cx y) ≫ cx x) z) =
        Spec.map (CommRingCat.ofHom (φx y)) ((ux y).f (pullback.snd (cx x) (cx y) z)) := by
      simp only [← Scheme.Hom.comp_apply, Category.assoc, pullback.condition_assoc, (hcx y).fst.w]
    obtain ⟨R₄, _, φ₄, hφ₄, hx₄, hr₄⟩ := exists_openImmersion_specMap_of_mem
      ((Spec.map (CommRingCat.ofHom (φx x))).opensRange ⊓
        (Spec.map (CommRingCat.ofHom (φx y))).opensRange)
      (X.val.f ((pullback.fst (cx x) (cx y) ≫ cx x) z)) ⟨⟨_, h₁.symm⟩, ⟨_, h₂.symm⟩⟩
    have := hφx x
    have := hφx y
    obtain ⟨lx, hlx⟩ : ∃ l, l ≫ Spec.map (CommRingCat.ofHom (φx x)) =
        Spec.map (CommRingCat.ofHom φ₄) :=
      ⟨_, IsOpenImmersion.lift_fac _ _ (fun t ht ↦ (hr₄ ht).1)⟩
    obtain ⟨ly, hly⟩ : ∃ l, l ≫ Spec.map (CommRingCat.ofHom (φx y)) =
        Spec.map (CommRingCat.ofHom φ₄) :=
      ⟨_, IsOpenImmersion.lift_fac _ _ (fun t ht ↦ (hr₄ ht).2)⟩
    obtain ⟨u₄, hu₄⟩ := PolarisedAbelianScheme.exists_isPullback_univ φ₄ X.val
    obtain ⟨c₄, hc₄⟩ := isLocalPullbackHom_of_isPullback hu₄
    obtain ⟨kx, hkx, hkx'⟩ := (hcx x).exists_lift lx (hc₄.congr_base hlx.symm)
    obtain ⟨ky, hky, hky'⟩ := (hcx y).exists_lift ly (hc₄.congr_base hly.symm)
    have := isOpenImmersion_of_isLocalPullbackHom hc₄ hφ₄
    obtain ⟨v₄, hv₄⟩ := hx₄
    obtain ⟨b₄, hb₄, -⟩ := exists_preimage_of_isPullback hc₄.fst _ v₄ hv₄.symm
    obtain ⟨w₄, hw₄, -⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := pullback.fst (cx x) (cx y) ≫ cx x) (g := c₄) z b₄ hb₄.symm
    refine ⟨_, pullback.fst (pullback.fst (cx x) (cx y) ≫ cx x) c₄, inferInstance, ⟨w₄, hw₄⟩, ?_⟩
    have hA : pullback.fst (pullback.fst (cx x) (cx y) ≫ cx x) c₄ ≫ pullback.fst (cx x) (cx y) =
        pullback.snd (pullback.fst (cx x) (cx y) ≫ cx x) c₄ ≫ kx := by
      rw [← cancel_mono (cx x), Category.assoc, Category.assoc, hkx]
      exact pullback.condition
    have hB : pullback.fst (pullback.fst (cx x) (cx y) ≫ cx x) c₄ ≫ pullback.snd (cx x) (cx y) =
        pullback.snd (pullback.fst (cx x) (cx y) ≫ cx x) c₄ ≫ ky := by
      rw [← cancel_mono (cx y), Category.assoc, Category.assoc, hky,
        ← pullback.condition (f := cx x) (g := cx y)]
      exact pullback.condition
    have hσ : (lx ≫ Spec.map (CommRingCat.ofHom (ψx x))) ≫ (Ux x).2.fromSpec =
        (ly ≫ Spec.map (CommRingCat.ofHom (ψx y))) ≫ (Ux y).2.fromSpec := by
      rw [Category.assoc, Category.assoc, ← hpx x, ← hpx y, ← Category.assoc, hlx,
        ← Category.assoc, hly]
    have hAG := comp_colimitι_eq hn hQ hn' hM u₄ hσ ((hex x).comp hkx') ((hex y).comp hky')
    have hAG' : kx ≫ ex x ≫ colimit.ι (gluingData hn hQ hn' hM).functor (Ux x) =
        ky ≫ ex y ≫ colimit.ι (gluingData hn hQ hn' hM).functor (Ux y) :=
      (Category.assoc _ _ _).symm.trans (hAG.trans (Category.assoc _ _ _))
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (ex x ≫ colimit.ι (gluingData hn hQ hn' hM).functor (Ux x))) hA).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (pullback.snd (pullback.fst (cx x) (cx y) ≫ cx x) c₄ ≫ ·) hAG').trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ (ex y ≫ colimit.ι (gluingData hn hQ hn' hM).functor (Ux y)))
                hB.symm).trans (Category.assoc _ _ _))))))
  let c := 𝒲.glueMorphisms
    (fun x ↦ ex x ≫ colimit.ι (gluingData hn hQ hn' hM).functor (Ux x)) (fun x y ↦ hover x y)
  have hglue : ∀ x, cx x ≫ c = ex x ≫ colimit.ι (gluingData hn hQ hn' hM).functor (Ux x) :=
    fun x ↦ Scheme.Cover.ι_glueMorphisms 𝒲 _ _ x
  refine ⟨c, ?_, ?_⟩
  · refine Scheme.Cover.hom_ext 𝒲 _ _ (fun (x : Spec (CommRingCat.of S)) ↦ ?_)
    change cx x ≫ c ≫ (gluingData hn hQ hn' hM).toBase = cx x ≫ X.val.f ≫ (pt S s X).1
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (gluingData hn hQ hn' hM).toBase) (hglue x)).trans
      ((Category.assoc _ _ _).trans
      ((congrArg (ex x ≫ ·) (isPullback_piece_ι hn hQ hn' hM (Ux x)).w).trans
      ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (Ux x).2.fromSpec) (hex x).fst.w).trans
      ((Category.assoc _ _ _).trans
      ((congrArg ((ux x).f ≫ ·) (hpx x).symm).trans
      ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (pt S s X).1) (hcx x).fst.w.symm).trans
      (Category.assoc _ _ _))))))))))
  · intro R' _ φ' U' ψ' hpt' X' c' e' hc' he'
    apply hom_ext_of_forall_openImmersion
    intro z
    let x₀ := X.val.f (c' z)
    have hz : Spec.map (CommRingCat.ofHom φ') (X'.f z) ∈
        (Spec.map (CommRingCat.ofHom (φx x₀))).opensRange := by
      rw [← Scheme.Hom.comp_apply, ← hc'.fst.w, Scheme.Hom.comp_apply]
      exact hxx x₀
    obtain ⟨R₅, _, φ₅, hφ₅, hx₅, hr₅⟩ := exists_openImmersion_specMap_subset
      (Spec.map (CommRingCat.ofHom φ')) _ (X'.f z) hz
    have := hφx x₀
    obtain ⟨l, hl⟩ : ∃ l, l ≫ Spec.map (CommRingCat.ofHom (φx x₀)) =
        Spec.map (CommRingCat.ofHom φ₅) ≫ Spec.map (CommRingCat.ofHom φ') :=
      ⟨_, IsOpenImmersion.lift_fac _ _ hr₅⟩
    obtain ⟨X₅, hX₅⟩ := PolarisedAbelianScheme.exists_isPullback_univ φ₅ X'
    obtain ⟨c₅, hc₅⟩ := isLocalPullbackHom_of_isPullback hX₅
    obtain ⟨k, hk, hk'⟩ := (hcx x₀).exists_lift l ((hc'.comp hc₅).congr_base hl.symm)
    obtain ⟨v₅, hv₅⟩ := hx₅
    obtain ⟨z₅, hz₅, -⟩ := exists_preimage_of_isPullback hc₅.fst z v₅ hv₅.symm
    refine ⟨X₅.A, c₅, isOpenImmersion_of_isLocalPullbackHom hc₅ hφ₅, ⟨z₅, hz₅⟩, ?_⟩
    have hσ : (l ≫ Spec.map (CommRingCat.ofHom (ψx x₀))) ≫ (Ux x₀).2.fromSpec =
        (Spec.map (CommRingCat.ofHom φ₅) ≫ Spec.map (CommRingCat.ofHom ψ')) ≫ U'.2.fromSpec := by
      rw [Category.assoc, ← hpx x₀, ← Category.assoc, hl, Category.assoc, hpt', Category.assoc]
    have hAG := comp_colimitι_eq hn hQ hn' hM X₅ hσ ((hex x₀).comp hk') (he'.comp hc₅)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ c) hk.symm).trans
      ((Category.assoc _ _ _).trans
      ((congrArg (k ≫ ·) (hglue x₀)).trans
      ((Category.assoc _ _ _).symm.trans
      (hAG.trans (Category.assoc _ _ _))))))

end HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily

end
