module

public import HodgeLean.Foundations.Algebraic.GrassmannianSheafUniv

@[expose] public section

/-! # Sheaves on the Grassmannian: the universal property of the universal quotient

Let `q : 𝒪ⁿ ⟶ F` be an epimorphism onto a sheaf locally free of rank `k` on a scheme `T`. Near
every point, `F` is free of rank `k` and `q` is the morphism of a matrix with an invertible
maximal minor, so `q` is isomorphic to the quotient of a normalized matrix with chart coordinates
`y`. The morphisms `Spec Γ ⟶ Gr` of these coordinates agree on overlaps and glue to `g : T ⟶ Gr`,
along which the universal quotient pulls back to `q`. Two morphisms along which the universal
quotient pulls back to isomorphic quotients agree near every point, hence are equal.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial

namespace HodgeLean.Foundations.Algebraic

set_option backward.isDefEq.respectTransparency false

variable {k n : ℕ}

theorem f5sheaf_rs_nest {T : Scheme.{0}} {U W : T.Opens} (h : W ≤ U) {I : Type} {F : T.Modules}
    (ψ : f5sheaf_free T I ⟶ F) :
    f5sheaf_QuotIso (f5sheaf_rs W.ι ψ) (f5sheaf_rs (T.homOfLE h) (f5sheaf_rs U.ι ψ)) := by
  refine ⟨(f5sheaf_restrictNest h).app F, ?_⟩
  have hf := f5sheaf_restrictNest_free h I
  have hf' : (f5sheaf_restrictFreeIso W.ι I).hom ≫ (f5sheaf_restrictNest h).hom.app
      (f5sheaf_free T I) = (f5sheaf_restrictFreeIso (T.homOfLE h) I).hom ≫
        (Scheme.Modules.restrictFunctor (T.homOfLE h)).map (f5sheaf_restrictFreeIso U.ι I).hom := by
    rw [← hf, Category.assoc, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  rw [Iso.app_hom, f5sheaf_rs, f5sheaf_rs, f5sheaf_rs, Category.assoc,
    (f5sheaf_restrictNest h).hom.naturality, ← Category.assoc, hf', Category.assoc,
    Functor.comp_map, ← Functor.map_comp]

theorem f5sheaf_eq_normMat {A : Type} [CommRing A] (I : f5_PluckerIndex k n)
    (N : Matrix (Fin k) (Fin n) A) (h : f5rep_cols N I = 1) :
    N = f5rep_normMat I (fun v => N v.1 v.2.1) := by
  ext a j
  by_cases hj : j ∈ I.1
  · set b := (I.1.orderIsoOfFin I.2).symm ⟨j, hj⟩
    have hjb : I.1.orderEmbOfFin I.2 b = j := by
      rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    rw [← hjb, f5rep_normMat_orderEmb]
    have := congrFun (congrFun h a) b
    simp only [f5rep_cols, Matrix.of_apply] at this
    rw [this, Matrix.one_apply]
    simp only [eq_comm]
  · rw [f5rep_normMat_of_not_mem I _ a j hj]

theorem f5sheaf_matPullback_normMat {X X' : Scheme.{0}} (f : X' ⟶ X) (I : f5_PluckerIndex k n)
    (y : f5rep_ChartVar k n I → Γ(X, ⊤)) :
    f5sheaf_matPullback f (f5rep_normMat I y) = f5rep_normMat I (f.appTop.hom ∘ y) := by
  rw [f5sheaf_matPullback, f5rep_normMat_map]


/-- Near every point, an epimorphism from the free sheaf of rank `n` onto a sheaf locally free of
rank `k` is isomorphic to the quotient of a normalized matrix. -/
theorem f5sheaf_exists_local_normMat {T : Scheme.{0}} {F : T.Modules}
    (q : f5sheaf_free T (Fin n) ⟶ F) [Epi q] (hF : f5_IsLocallyFreeOfRank k F) (x : T) :
    ∃ (V : T.Opens) (I : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → Γ(V, ⊤)),
      x ∈ V ∧ f5sheaf_QuotIso (f5sheaf_rs V.ι q) (f5sheaf_matHom (f5rep_normMat I y)) := by
  obtain ⟨U, hxU, ⟨e⟩⟩ := hF x
  obtain ⟨Y, hY⟩ := f5sheaf_matHom_surjective (f5sheaf_rs U.ι q ≫ e.hom)
  have : Epi (f5sheaf_rs U.ι q) := by unfold f5sheaf_rs; infer_instance
  have : Epi (f5sheaf_matHom Y) := by rw [hY]; infer_instance
  obtain ⟨I, hI⟩ := f5sheaf_exists_minor_mem Y ⟨x, hxU⟩
  set d := (f5rep_cols Y I).det
  set V : T.Opens := U.ι ''ᵁ (U.toScheme.basicOpen d)
  have hVU : V ≤ U := U.ι_image_le _
  have hxV : x ∈ V := ⟨⟨x, hxU⟩, hI, rfl⟩
  set a := T.homOfLE hVU
  set Z := f5sheaf_matPullback a Y
  have hq : f5sheaf_QuotIso (f5sheaf_rs V.ι q) (f5sheaf_matHom Z) :=
    (f5sheaf_rs_nest hVU q).trans ((f5sheaf_QuotIso.rs a ⟨e, hY.symm⟩).trans
      (f5sheaf_rs_matHom a Y))
  have hunit : IsUnit (f5rep_cols Z I).det := by
    have hc : f5rep_cols Z I = (f5rep_cols Y I).map a.appTop.hom := rfl
    have hm := RingHom.map_det a.appTop.hom (f5rep_cols Y I)
    rw [show a.appTop.hom.mapMatrix (f5rep_cols Y I) = (f5rep_cols Y I).map a.appTop.hom
      from rfl] at hm
    rw [hc, ← hm]
    refine f5sheaf_isUnit_of_forall_mem _ fun z => ?_
    rw [← Scheme.preimage_basicOpen_top]
    obtain ⟨w, hw, hwz⟩ := z.2
    have : a z = w := by
      apply U.ι.isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
      exact hwz.symm
    change a z ∈ U.toScheme.basicOpen d
    rw [this]; exact hw
  set N := (f5rep_cols Z I)⁻¹ * Z
  have hN : f5rep_cols N I = 1 := by
    rw [f5rep_cols_mul, Matrix.nonsing_inv_mul _ hunit]
  have hinv : IsUnit (f5rep_cols Z I)⁻¹.det := by
    rw [Matrix.det_nonsing_inv]; exact hunit.ringInverse
  refine ⟨V, I, fun v => N v.1 v.2.1, hxV, hq.trans ⟨f5sheaf_matIso _ hinv, ?_⟩⟩
  change f5sheaf_matHom Z ≫ f5sheaf_matHom _ = _
  rw [f5sheaf_matHom_comp, ← f5sheaf_eq_normMat I N hN]


/-- Two morphisms into the Grassmannian along which the universal quotient pulls back to
isomorphic quotients are equal. -/
theorem f5sheaf_hom_eq_of_quotIso {T : Scheme.{0}} (g₁ g₂ : T ⟶ (f5_grassmannian k n).left)
    (h : f5sheaf_QuotIso (f5sheaf_pb g₁ (f5sheaf_univπ k n)) (f5sheaf_pb g₂ (f5sheaf_univπ k n))) :
    g₁ = g₂ := by
  choose I hI using fun x => f5sheaf_chart_cover (k := k) (n := n) (g₁ x)
  choose J hJ using fun x => f5sheaf_chart_cover (k := k) (n := n) (g₂ x)
  set V : T → T.Opens := fun x => g₁ ⁻¹ᵁ f5_chart k n (I x) ⊓ g₂ ⁻¹ᵁ f5_chart k n (J x)
  refine f5sheaf_hom_ext_of_cover V (fun x => ⟨x, hI x, hJ x⟩) fun x => ?_
  obtain ⟨y₁, hy₁⟩ := f5sheaf_exists_coord (V x) (I x) ((V x).ι ≫ g₁) (by
    rintro _ ⟨z, rfl⟩; exact z.2.1)
  obtain ⟨y₂, hy₂⟩ := f5sheaf_exists_coord (V x) (J x) ((V x).ι ≫ g₂) (by
    rintro _ ⟨z, rfl⟩; exact z.2.2)
  have q₁ := f5sheaf_rs_pb_univπ g₁ (V x) (I x) y₁ hy₁
  have q₂ := f5sheaf_rs_pb_univπ g₂ (V x) (J x) y₂ hy₂
  have hq := (q₁.symm.trans (h.rs (V x).ι)).trans q₂
  rw [hy₁, hy₂, f5sheaf_chartMor_eq_of_quotIso hq]

/-- Every epimorphism from the free sheaf of rank `n` onto a sheaf locally free of rank `k` is,
up to isomorphism, the pullback of the universal quotient along some morphism. -/
theorem f5sheaf_exists_hom_quotIso {T : Scheme.{0}} {F : T.Modules}
    (q : f5sheaf_free T (Fin n) ⟶ F) [Epi q] (hF : f5_IsLocallyFreeOfRank k F) :
    ∃ g : T ⟶ (f5_grassmannian k n).left,
      f5sheaf_QuotIso (f5sheaf_pb g (f5sheaf_univπ k n)) q := by
  choose V I y hxV hV using f5sheaf_exists_local_normMat q hF
  set g' : ∀ x, (V x).toScheme ⟶ (f5_grassmannian k n).left :=
    fun x => Scheme.toSpecΓ (V x).toScheme ≫ f5rep_chartMor (I x) (y x)
  have hloc : ∀ x {W : T.Opens} (hW : W ≤ V x), f5sheaf_QuotIso (f5sheaf_rs W.ι q)
      (f5sheaf_matHom (f5rep_normMat (I x) ((T.homOfLE hW).appTop.hom ∘ y x))) := by
    intro x W hW
    refine (f5sheaf_rs_nest hW q).trans (((hV x).rs (T.homOfLE hW)).trans ?_)
    have := f5sheaf_rs_matHom (T.homOfLE hW) (f5rep_normMat (I x) (y x))
    rwa [f5sheaf_matPullback_normMat] at this
  have compat : ∀ x x', T.homOfLE (inf_le_left : V x ⊓ V x' ≤ V x) ≫ g' x =
      T.homOfLE (inf_le_right : V x ⊓ V x' ≤ V x') ≫ g' x' := by
    intro x x'
    simp only [g']
    rw [f5sheaf_comp_toSpecΓ_chartMor, f5sheaf_comp_toSpecΓ_chartMor]
    congr 1
    exact f5sheaf_chartMor_eq_of_quotIso ((hloc x inf_le_left).symm.trans (hloc x' inf_le_right))
  obtain ⟨g, hg⟩ := f5sheaf_exists_glue_hom V (fun x => ⟨x, hxV x⟩) g' compat
  refine ⟨g, ?_⟩
  have : Epi (f5sheaf_pb g (f5sheaf_univπ k n)) := by unfold f5sheaf_pb; infer_instance
  refine f5sheaf_QuotIso.of_restrict _ _ V (fun x => ⟨x, hxV x⟩) fun x => ?_
  refine f5sheaf_QuotIso.cancel_left (f5sheaf_restrictFreeIso (V x).ι (Fin n)).hom ?_
  exact (f5sheaf_rs_pb_univπ g (V x) (I x) (y x) (hg x)).trans (hV x).symm


variable (k n) in
/-- The universal quotient of the free sheaf of rank `n` on the Grassmannian is locally free of
rank `k` and represents such quotients on every scheme over `Spec ℤ`.
Source: EGA I, §9.7.4 and §9.8; Stacks Project, Tag 089R. -/
theorem f5sheaf_universalQuotient :
    ∃ (Q : (f5_grassmannian k n).left.Modules) (π : SheafOfModules.free (Fin n) ⟶ Q),
      f5_IsUniversalQuotient k n Q π := by
  refine ⟨f5sheaf_univQ k n, f5sheaf_univπ k n, ?_, f5sheaf_univQ_locallyFree, ?_⟩
  · exact (inferInstance : Epi (f5sheaf_univπ k n))
  · intro T F q hq hF
    have : Epi (q : f5sheaf_free T.left (Fin n) ⟶ F) := hq
    obtain ⟨g, e, he⟩ := f5sheaf_exists_hom_quotIso (k := k) q hF
    refine ⟨Over.homMk g (specZIsTerminal.hom_ext _ _), ⟨e, ?_⟩, ?_⟩
    · rw [← he, f5sheaf_pb, Category.assoc]
      rfl
    · rintro g' ⟨e', he'⟩
      apply Over.OverMorphism.ext
      apply f5sheaf_hom_eq_of_quotIso
      refine ⟨e' ≪≫ e.symm, ?_⟩
      have h1 : f5sheaf_pb g'.left (f5sheaf_univπ k n) ≫ e'.hom = q := by
        rw [f5sheaf_pb, Category.assoc]; exact he'
      rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, h1, ← he, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
      rfl

end HodgeLean.Foundations.Algebraic
