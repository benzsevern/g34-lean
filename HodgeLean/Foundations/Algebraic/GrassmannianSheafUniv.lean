module

public import HodgeLean.Foundations.Algebraic.GrassmannianSheafMinor
public import HodgeLean.Foundations.Algebraic.GrassmannianRepCharts

@[expose] public section

/-! # Sheaves on the Grassmannian: the universal quotient

On the chart of index `I`, the free sheaf of rank `n` has the quotient given by the universal
normalized matrix. On the overlap of two charts, which is affine, the two normalized matrices
differ by an invertible matrix, so these local quotients glue (`GrassmannianSheafGlue`) to a
quotient `π : 𝒪ⁿ ⟶ Q` of the free sheaf on the Grassmannian, locally free of rank `k`. Along any
morphism of chart coordinates `y` from a scheme `V`, `π` pulls back to the quotient of the
normalized matrix of `y`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial

namespace HodgeLean.Foundations.Algebraic

set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k n : ℕ}

/-! ### Schemes: units, morphisms through `Spec Γ`, gluing -/

theorem f5sheaf_isUnit_of_forall_mem {S : Scheme.{0}} (s : Γ(S, ⊤))
    (h : ∀ z : S, z ∈ S.basicOpen s) : IsUnit s :=
  RingedSpace.isUnit_of_isUnit_germ S.toRingedSpace ⊤ s fun z hz =>
    (S.mem_basicOpen s z hz).mp (h z)

theorem f5sheaf_comp_toSpecΓ_chartMor {W V : Scheme.{0}} (f : W ⟶ V) (I : f5_PluckerIndex k n)
    (y : f5rep_ChartVar k n I → Γ(V, ⊤)) :
    f ≫ V.toSpecΓ ≫ f5rep_chartMor I y = W.toSpecΓ ≫ f5rep_chartMor I (f.appTop ∘ y) := by
  rw [← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc]
  congr 1
  exact f5rep_SpecMap_chartMor f.appTop.hom I y

theorem f5sheaf_isOpenCover {T : Scheme.{0}} {ι : Type*} (V : ι → T.Opens)
    (hV : ∀ x, ∃ i, x ∈ V i) : TopologicalSpace.IsOpenCover V := by
  rw [TopologicalSpace.IsOpenCover, eq_top_iff]
  intro x _
  obtain ⟨i, hi⟩ := hV x
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩

/-- Morphisms on the members of an open cover that agree on overlaps glue. -/
theorem f5sheaf_exists_glue_hom {T Y : Scheme.{0}} {ι : Type} (V : ι → T.Opens)
    (hV : ∀ x, ∃ i, x ∈ V i) (g : ∀ i, (V i).toScheme ⟶ Y)
    (hg : ∀ i j, T.homOfLE (inf_le_left : V i ⊓ V j ≤ V i) ≫ g i =
      T.homOfLE (inf_le_right : V i ⊓ V j ≤ V j) ≫ g j) :
    ∃ f : T ⟶ Y, ∀ i, (V i).ι ≫ f = g i := by
  let 𝒰 := T.openCoverOfIsOpenCover V (f5sheaf_isOpenCover V hV)
  refine ⟨𝒰.glueMorphisms g fun i j => ?_, fun i => 𝒰.ι_glueMorphisms g _ i⟩
  have hp := isPullback_opens_inf (V i) (V j)
  rw [← cancel_epi hp.isoPullback.hom, ← Category.assoc, ← Category.assoc]
  change (hp.isoPullback.hom ≫ pullback.fst (V i).ι (V j).ι) ≫ g i =
    (hp.isoPullback.hom ≫ pullback.snd (V i).ι (V j).ι) ≫ g j
  rw [IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_snd]
  exact hg i j

theorem f5sheaf_hom_ext_of_cover {T Y : Scheme.{0}} {ι : Type*} (V : ι → T.Opens)
    (hV : ∀ x, ∃ i, x ∈ V i) {f g : T ⟶ Y} (h : ∀ i, (V i).ι ≫ f = (V i).ι ≫ g) : f = g := by
  have hc : TopologicalSpace.IsOpenCover V := by
    rw [TopologicalSpace.IsOpenCover, eq_top_iff]
    intro x _
    obtain ⟨i, hi⟩ := hV x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
  exact (T.openCoverOfIsOpenCover V hc).hom_ext f g h


/-! ### The local quotients on the charts -/

theorem f5sheaf_chart_cover (x : (f5_grassmannian k n).left) : ∃ I, x ∈ f5_chart k n I := by
  have hx : x ∈ (⨆ I, f5_chart k n I) := by rw [f5rep_charts_cover]; trivial
  exact TopologicalSpace.Opens.mem_iSup.mp hx

/-- The local quotient of the free sheaf of rank `n` on the chart of index `I`: the morphism of
the universal normalized matrix.
Source: EGA I, §9.7.4 and §9.8; Stacks Project, Tag 089T. -/
def f5sheaf_chartQ (I : f5_PluckerIndex k n) :
    (Scheme.Modules.restrictFunctor (f5_chart k n I).ι).obj
        (f5sheaf_free (f5_grassmannian k n).left (Fin n)) ⟶
      f5sheaf_free (f5_chart k n I).toScheme (Fin k) :=
  (f5sheaf_restrictFreeIso (f5_chart k n I).ι (Fin n)).inv ≫ f5sheaf_matHom (f5sheaf_chartMat I)

theorem f5sheaf_chartMat_eq (I : f5_PluckerIndex k n) :
    f5sheaf_chartMat I = f5rep_normMat I
      ((f5sheaf_ringOf (f5sheaf_chartIso I).hom).hom ∘ f5sheaf_univ I) := by
  rw [f5sheaf_chartMat, f5rep_normMat_map]

instance f5sheaf_epi_chartQ (I : f5_PluckerIndex k n) : Epi (f5sheaf_chartQ I) := by
  unfold f5sheaf_chartQ
  rw [f5sheaf_chartMat_eq]
  infer_instance

theorem f5sheaf_homOfLE_eq_coordMor (W : (f5_grassmannian k n).left.Opens)
    (I : f5_PluckerIndex k n) (h : W ≤ f5_chart k n I) :
    ∃ y, (f5_grassmannian k n).left.homOfLE h = f5sheaf_coordMor W I y ∧
      W.ι = Scheme.toSpecΓ W.toScheme ≫ f5rep_chartMor I y := by
  obtain ⟨y, hy⟩ := f5sheaf_exists_coord W I W.ι (by rw [Scheme.Opens.range_ι]; exact h)
  refine ⟨y, ?_, hy⟩
  rw [← cancel_mono (f5_chart k n I).ι, Scheme.homOfLE_ι, f5sheaf_coordMor_ι, hy]

theorem f5sheaf_isAffineOpen_chart_inf (I J : f5_PluckerIndex k n) :
    IsAffineOpen (f5_chart k n I ⊓ f5_chart k n J) := by
  rw [f5_chart, f5_chart, ← Proj.basicOpen_mul]
  exact Proj.isAffineOpen_basicOpen _ _
    (SetLike.mul_mem_graded (f5rep_pluckerCoord_mem' I) (f5rep_pluckerCoord_mem' J))
    (by norm_num)

theorem f5sheaf_restrictQ_chartQ (I : f5_PluckerIndex k n)
    {W : (f5_grassmannian k n).left.Opens} (h : W ≤ f5_chart k n I)
    (y : f5rep_ChartVar k n I → Γ(W, ⊤))
    (hy : (f5_grassmannian k n).left.homOfLE h = f5sheaf_coordMor W I y) :
    f5sheaf_QuotIso ((f5sheaf_restrictFreeIso W.ι (Fin n)).hom ≫
      f5sheaf_restrictQ (f5_chart k n) f5sheaf_chartQ I h)
      (f5sheaf_matHom (f5rep_normMat I y)) := by
  refine ⟨(f5sheaf_restrictFreeIso ((f5_grassmannian k n).left.homOfLE h) (Fin k)).symm, ?_⟩
  have := f5sheaf_restrictNest_matHom h (f5sheaf_chartMat I)
  rw [f5sheaf_restrictQ, f5sheaf_chartQ, Category.assoc, ← Category.assoc _ _ (Iso.hom _), this,
    Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id, hy,
    f5sheaf_matPullback_chartMat]

private theorem chartQ_compat_on_open
    {W : (f5_grassmannian k n).left.Opens} {I J : f5_PluckerIndex k n}
    (hI : W ≤ f5_chart k n I) (hJ : W ≤ f5_chart k n J)
    (y : f5rep_ChartVar k n I → Γ(W, ⊤))
    (y' : f5rep_ChartVar k n J → Γ(W, ⊤))
    (hy : (f5_grassmannian k n).left.homOfLE hI = f5sheaf_coordMor W I y)
    (hy' : (f5_grassmannian k n).left.homOfLE hJ = f5sheaf_coordMor W J y')
    (hmor : f5rep_chartMor I y = f5rep_chartMor J y') :
    f5sheaf_QuotIso (f5sheaf_restrictQ (f5_chart k n) f5sheaf_chartQ I hI)
      (f5sheaf_restrictQ (f5_chart k n) f5sheaf_chartQ J hJ) := by
  have hleft := f5sheaf_restrictQ_chartQ I hI y hy
  have hright := f5sheaf_restrictQ_chartQ J hJ y' hy'
  have hmiddle := f5sheaf_quotIso_of_chartMor_eq hmor
  exact f5sheaf_QuotIso.cancel_left (f5sheaf_restrictFreeIso W.ι (Fin n)).hom
    ((hleft.trans hmiddle).trans hright.symm)

theorem f5sheaf_chartQ_compat (I J : f5_PluckerIndex k n) :
    f5sheaf_QuotIso (f5sheaf_restrictQ (f5_chart k n) f5sheaf_chartQ I
        (inf_le_left : f5_chart k n I ⊓ f5_chart k n J ≤ f5_chart k n I))
      (f5sheaf_restrictQ (f5_chart k n) f5sheaf_chartQ J
        (inf_le_right : f5_chart k n I ⊓ f5_chart k n J ≤ f5_chart k n J)) := by
  set W := f5_chart k n I ⊓ f5_chart k n J
  obtain ⟨y, hy1, hy2⟩ := f5sheaf_homOfLE_eq_coordMor W I inf_le_left
  obtain ⟨y', hy1', hy2'⟩ := f5sheaf_homOfLE_eq_coordMor W J inf_le_right
  have : IsAffine W := f5sheaf_isAffineOpen_chart_inf I J
  have hmor : f5rep_chartMor I y = f5rep_chartMor J y' := by
    rw [← cancel_epi (Scheme.toSpecΓ W.toScheme), ← hy2, ← hy2']
  exact chartQ_compat_on_open inf_le_left inf_le_right y y' hy1 hy1' hmor


/-! ### The universal quotient -/

variable (k n) in
/-- The universal quotient sheaf on the Grassmannian, glued from the chart quotients.
Source: EGA I, §9.7.4 and §9.8; Stacks Project, Tag 089R. -/
def f5sheaf_univQ : (f5_grassmannian k n).left.Modules :=
  f5sheaf_glueQuot (f5_chart k n) f5sheaf_chartQ

variable (k n) in
/-- The universal quotient morphism from the free sheaf of rank `n`.
Source: EGA I, §9.7.4 and §9.8; Stacks Project, Tag 089R. -/
def f5sheaf_univπ : f5sheaf_free (f5_grassmannian k n).left (Fin n) ⟶ f5sheaf_univQ k n :=
  f5sheaf_glueπ (f5_chart k n) f5sheaf_chartQ

instance : Epi (f5sheaf_univπ k n) := by
  unfold f5sheaf_univπ; infer_instance

theorem f5sheaf_univπ_restrict (I : f5_PluckerIndex k n) :
    f5sheaf_QuotIso ((Scheme.Modules.restrictFunctor (f5_chart k n I).ι).map (f5sheaf_univπ k n))
      (f5sheaf_chartQ I) :=
  f5sheaf_glue_quotIso _ _ (f5sheaf_killsCompat_of_quotIso _ _ f5sheaf_chartQ_compat) I

theorem f5sheaf_rs_univπ (I : f5_PluckerIndex k n) :
    f5sheaf_QuotIso (f5sheaf_rs (f5_chart k n I).ι (f5sheaf_univπ k n))
      (f5sheaf_matHom (f5sheaf_chartMat I)) := by
  have h := (f5sheaf_univπ_restrict I).comp_left (f5sheaf_restrictFreeIso (f5_chart k n I).ι (Fin n)).hom
  rwa [f5sheaf_chartQ, Iso.hom_inv_id_assoc] at h

/-- Along the morphism of chart coordinates `y`, the universal quotient pulls back to the
quotient of the normalized matrix of `y`. -/
theorem f5sheaf_pb_univπ (V : Scheme.{0}) (I : f5_PluckerIndex k n)
    (y : f5rep_ChartVar k n I → Γ(V, ⊤)) :
    f5sheaf_QuotIso (f5sheaf_pb (V.toSpecΓ ≫ f5rep_chartMor I y) (f5sheaf_univπ k n))
      (f5sheaf_matHom (f5rep_normMat I y)) := by
  rw [← f5sheaf_coordMor_ι]
  refine (f5sheaf_pb_comp _ _ _).trans ?_
  have h1 := ((f5sheaf_rs_pb (f5_chart k n I).ι (f5sheaf_univπ k n)).symm.trans
    (f5sheaf_rs_univπ I)).pb (f5sheaf_coordMor V I y)
  refine h1.trans ?_
  have h2 := f5sheaf_pb_matHom (f5sheaf_coordMor V I y) (f5sheaf_chartMat I)
  rwa [f5sheaf_matPullback_chartMat] at h2

theorem f5sheaf_rs_pb_univπ {T : Scheme.{0}} (g : T ⟶ (f5_grassmannian k n).left)
    (V : T.Opens) (I : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → Γ(V, ⊤))
    (hg : V.ι ≫ g = Scheme.toSpecΓ V.toScheme ≫ f5rep_chartMor I y) :
    f5sheaf_QuotIso (f5sheaf_rs V.ι (f5sheaf_pb g (f5sheaf_univπ k n)))
      (f5sheaf_matHom (f5rep_normMat I y)) := by
  refine (f5sheaf_rs_pb V.ι _).trans ((f5sheaf_pb_comp V.ι g _).symm.trans ?_)
  rw [hg]
  exact f5sheaf_pb_univπ V.toScheme I y

theorem f5sheaf_univQ_locallyFree : f5_IsLocallyFreeOfRank k (f5sheaf_univQ k n) := by
  intro x
  obtain ⟨I, hI⟩ := f5sheaf_chart_cover x
  obtain ⟨e, -⟩ := f5sheaf_univπ_restrict (k := k) (n := n) I
  exact ⟨f5_chart k n I, hI, ⟨e⟩⟩

end HodgeLean.Foundations.Algebraic
