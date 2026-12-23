module

public import HodgeLean.Foundations.Library.Families.SmoothPullbackChartsDefs
public import HodgeLean.Foundations.Library.Families.SmoothPullbackEtaleCharts
public import HodgeLean.Foundations.Library.Families.SmoothPullbackFibre
public import HodgeLean.Foundations.Library.Families.SmoothPullbackBinary

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Manifold Set TopologicalSpace Topology
open CategoryTheory.CartesianMonoidalCategory
open HodgeLean.Foundations.Analytic
open scoped ContDiff MonoidalCategory Topology

namespace HodgeLean.Foundations.Library.Families.SmoothPullbackCharts

open SmoothPullbackAtlas

private theorem restrictAtlas
    {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace B] [ChartedSpace E B] [T2Space B] [SecondCountableTopology B]
    [IsManifold 𝓘(ℂ, E) ω B]
    {M T : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType T.hom] [QuasiCompact T.hom] [IsSeparated T.hom]
    {p : T ⟶ M} {q : B → ComplexPoint M} {r : ℕ} {U V : Opens B} (hUV : U ≤ V)
    (D : ChartInput E p (fun b : V ↦ q b) r)
    [Nonempty (AnalyticPullback p (fun b : U ↦ q b))] :
    let includePoint (x : AnalyticPullback p (fun b : U ↦ q b)) :
        AnalyticPullback p (fun b : V ↦ q b) :=
      ⟨(Opens.inclusion hUV x.val.1, x.val.2), x.property⟩
    ∃ C : ChartInput E p (fun b : U ↦ q b) r,
      ∀ i x, includePoint x ∈ (D.sheet (includePoint i)).source → x ∈ (C.sheet i).source := by
  classical
  intro jp
  let L := Fin r → ℂ
  let P := AnalyticPullback p (fun b : V ↦ q b)
  let Q := AnalyticPullback p (fun b : U ↦ q b)
  obtain ⟨x₀⟩ := ‹Nonempty Q›
  letI : Nonempty (U × L) := ⟨(x₀.val.1, 0)⟩
  let j : U → V := Opens.inclusion hUV
  have hj : IsOpenEmbedding j := Opens.isOpenEmbedding_of_le hUV
  let jv : U × L → V × L := Prod.map j id
  have hjv : IsOpenEmbedding jv := hj.prodMap IsOpenEmbedding.id
  have hjp : IsOpenEmbedding jp :=
    Set.restrictPreimage_isOpenEmbedding
      {x : V × ComplexPoint T | Point.map p x.2 = q x.1.val}
      (hj.prodMap (IsOpenEmbedding.id (X := ComplexPoint T)))
  let a := hjp.toOpenPartialHomeomorph jp
  let b := hjv.toOpenPartialHomeomorph jv
  let e (i : Q) := D.sheet (jp i)
  let d (i : Q) := a.trans ((e i).trans b.symm)
  have hsource {i x : Q} (hx : jp x ∈ (e i).source) : x ∈ (d i).source := by
    refine ⟨mem_univ _, hx, ?_⟩
    change e i (jp x) ∈ b.target
    rw [show b.target = range jv from hjv.toOpenPartialHomeomorph_target jv]
    exact ⟨(x.val.1, (e i (jp x)).2), Prod.ext (D.over_base _ _ hx).symm rfl⟩
  have hread {i x : Q} (hx : x ∈ (d i).source) : jv (d i x) = e i (jp x) := by
    have hz : e i (jp x) ∈ b.target := hx.2.2
    rw [show b.target = range jv from hjv.toOpenPartialHomeomorph_target jv] at hz
    exact hjv.toOpenPartialHomeomorph_right_inv jv hz
  have hinv {i : Q} (z : (d i).target) :
      jp ((d i).symm z) = (e i).symm (jv z.val) := by
    have hz : (e i).symm (jv z.val) ∈ a.target := z.property.2
    rw [show a.target = range jp from hjp.toOpenPartialHomeomorph_target jp] at hz
    exact hjp.toOpenPartialHomeomorph_right_inv jp hz
  let C : ChartInput E p (fun b : U ↦ q b) r :=
    { sheet := d
      mem_source := fun i ↦ hsource (D.mem_source (jp i))
      over_base := fun i x hx ↦ hj.injective
        ((congrArg Prod.fst (hread hx)).trans (D.over_base (jp i) _ hx.2.1))
      coordinateOpen := fun i ↦ D.coordinateOpen (jp i)
      coordinate := fun i ↦ D.coordinate (jp i)
      mem_coordinateOpen := fun i x hx ↦ D.mem_coordinateOpen (jp i) (jp x) hx.2.1
      coordinate_eq := fun i x hx k ↦
        (congrArg (fun v : V × L ↦ v.2 k) (hread hx)).trans
          (D.coordinate_eq (jp i) (jp x) hx.2.1 k)
      inverse_holomorphic := by
        intro i
        letI : ChartedSpace (E × L) (U × L) := prodChartedSpace E U L L
        letI : ChartedSpace (E × L) (V × L) := prodChartedSpace E V L L
        letI : IsManifold 𝓘(ℂ, E × L) ω (U × L) := by
          rw [modelWithCornersSelf_prod]
          exact IsManifold.prod U L
        letI : IsManifold 𝓘(ℂ, E × L) ω (V × L) := by
          rw [modelWithCornersSelf_prod]
          exact IsManifold.prod V L
        have hh : an_IsHom (manifoldProduct E L U L) (manifoldProduct E L V L) jv := by
          apply (an_manifold_isHom_iff jv).2
          rw [modelWithCornersSelf_prod]
          exact ((contMDiff_inclusion hUV).comp contMDiff_fst).prodMk contMDiff_snd
        have hr := anrem_isHom_openSpace (manifoldProduct E L U L) (manifoldProduct E L V L)
          hh (d i).open_target (e i).open_target
          (show MapsTo jv (d i).target (e i).target from fun _ hz ↦ hz.1.2)
        have ha := anrem_isHom_comp _ _ _ hr (D.inverse_holomorphic (jp i))
        have heq : (fun z : (d i).target ↦ ((d i).symm z).val.2) =
            fun z : (d i).target ↦ ((e i).symm (jv z.val)).val.2 :=
          funext fun z ↦ congrArg (fun w : P ↦ w.val.2) (hinv z)
        rw [heq]
        exact ha }
  exact ⟨C, fun _ _ ↦ hsource⟩

private theorem sectionLeft_of_eq {M : Over (Spec ↧ℂ)} {X : Over M.left}
    {p q : ComplexPoint M} (h : p = q) (x : Over.mk p.left ⟶ X) :
    (show Over.mk q.left ⟶ X from h ▸ x).left = x.left := by
  cases h
  rfl

theorem smoothPullback_sectionCharts_aux
    {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace B] [ChartedSpace E B] [T2Space B] [SecondCountableTopology B]
    [IsManifold 𝓘(ℂ, E) ω B]
    (M : Over (Spec ↧ℂ)) [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [IsSeparated M.hom]
    (X : Over M.left) [Smooth X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (s : (𝟙_ (Over M.left)) ⟶ X) (q : B → ComplexPoint M)
    (hq : an_IsHom (an_manifoldSpace E B) (f4_analytification M) q)
    (b₀ : B) (W : M.left.Opens) (r : ℕ)
    (hb₀ : q b₀ ∈ Point.overOpen W)
    (hr : SmoothOfRelativeDimension r (pullback.snd X.hom W.ι)) :
    ∃ (U : Opens B) (_ : b₀ ∈ U),
      Nonempty (SectionCharts E X (fun b : U ↦ q b) s r) := by
  classical
  let T : Over (Spec ↧ℂ) := Over.mk (X.hom ≫ M.hom)
  let p : T ⟶ M := projection M X
  letI : LocallyOfFiniteType T.hom := inferInstanceAs (LocallyOfFiniteType (X.hom ≫ M.hom))
  letI : QuasiCompact T.hom := inferInstanceAs (QuasiCompact (X.hom ≫ M.hom))
  letI : IsSeparated T.hom := inferInstanceAs (IsSeparated (X.hom ≫ M.hom))
  have hs : s.left ≫ X.hom = 𝟙 M.left := Over.w s
  let a : M ⟶ T := Over.homMk s.left
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ M.hom) hs).trans (Category.id_comp _)))
  have ha : a ≫ p = 𝟙 M := Over.OverMorphism.ext hs
  obtain ⟨V, hV, _, D, _⟩ := smoothPullback_etaleCharts (E := E) p q b₀ W r hq hb₀ hr
  let qV : V → ComplexPoint M := fun b ↦ q b.val
  have hqV : an_IsHom (an_manifoldSpace E V) (f4_analytification M) qV :=
    anrem_isHom_comp _ _ _ ((an_manifold_isHom_iff (Subtype.val : V → B)).2
      contMDiff_subtype_val) hq
  let gV : V → AnalyticPullback p qV := ChartInput.pullbackSection a ha
  let iV := gV ⟨b₀, hV⟩
  let S := gV ⁻¹' (D.sheet iV).source
  have hS : IsOpen S := by
    letI := D.chartedSpace
    exact (D.sheet iV).open_source.preimage (D.section_contMDiff a ha hqV).continuous
  let U : Opens B := ⟨Subtype.val '' S, V.isOpenEmbedding'.isOpenMap S hS⟩
  have hUV : U ≤ V := fun _ ⟨b, _, hb⟩ ↦ hb ▸ b.property
  have hU : b₀ ∈ U := ⟨⟨b₀, hV⟩, D.mem_source iV, rfl⟩
  let qU : U → ComplexPoint M := fun b ↦ q b.val
  let P := Pullback M X qU
  let g : U → P := ChartInput.pullbackSection a ha
  let i := g ⟨b₀, hU⟩
  letI : Nonempty P := ⟨i⟩
  obtain ⟨C, hC⟩ := restrictAtlas hUV D
  have hg (b : U) : g b ∈ (C.sheet i).source := by
    apply hC
    change gV (Opens.inclusion hUV b) ∈ (D.sheet iV).source
    obtain ⟨z, hz, hzb⟩ := b.property
    have h : Opens.inclusion hUV b = z := Subtype.ext hzb.symm
    exact h.symm ▸ hz
  have hgq (b : U) : g b = ofSection qU b (toUnit (Over.mk (qU b).left) ≫ s) := by
    apply Subtype.ext
    exact Prod.ext rfl (Over.OverMorphism.ext rfl)
  have hqU : an_IsHom (an_manifoldSpace E U) (f4_analytification M) qU :=
    anrem_isHom_comp _ _ _ ((an_manifold_isHom_iff (Subtype.val : U → B)).2
      contMDiff_subtype_val) hq
  letI := C.chartedSpace
  letI := C.isManifold
  let L := Fin r → ℂ
  let e := C.sheet i
  let t : U → L := fun b ↦ (e (g b)).2
  have ht : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, L) ω t :=
    contMDiff_snd.comp (contMDiffOn_univ.mp ((C.sheet_contMDiffOn i).comp
      (C.section_contMDiff a ha hqU).contMDiffOn (fun b _ ↦ hg b)))
  let τ : U × L ≃ₜ U × L :=
    { toFun := fun z ↦ (z.1, z.2 - t z.1)
      invFun := fun z ↦ (z.1, z.2 + t z.1)
      left_inv := fun z ↦ Prod.ext rfl (sub_add_cancel _ _)
      right_inv := fun z ↦ Prod.ext rfl (add_sub_cancel_right _ _)
      continuous_toFun := continuous_fst.prodMk (continuous_snd.sub (ht.continuous.comp continuous_fst))
      continuous_invFun := continuous_fst.prodMk (continuous_snd.add (ht.continuous.comp continuous_fst)) }
  let c := τ.symm.toOpenPartialHomeomorph.trans e.symm
  have hτ : ContMDiff (𝓘(ℂ, E).prod 𝓘(ℂ, L)) (𝓘(ℂ, E).prod 𝓘(ℂ, L)) ω τ :=
    contMDiff_fst.prodMk (contMDiff_snd.sub (ht.comp contMDiff_fst))
  have hτ' : ContMDiff (𝓘(ℂ, E).prod 𝓘(ℂ, L)) (𝓘(ℂ, E).prod 𝓘(ℂ, L)) ω τ.symm :=
    contMDiff_fst.prodMk (contMDiff_snd.add (ht.comp contMDiff_fst))
  have hc := (C.sheet_symm_contMDiffOn i).comp hτ'.contMDiffOn
    (show MapsTo τ.symm c.source e.target from fun _ hz ↦ hz.2)
  have hcs := hτ.comp_contMDiffOn (C.sheet_contMDiffOn i)
  have hcs' : ContMDiffOn 𝓘(ℂ, E × L) (𝓘(ℂ, E).prod 𝓘(ℂ, L)) ω c.symm c.target :=
    hcs.mono fun _ hz ↦ hz.1
  have hbase (z) (hz : z ∈ c.source) : (c z).val.1 = z.1 := by
    have htgt : τ.symm z ∈ e.target := hz.2
    change (e.symm (τ.symm z)).val.1 = z.1
    calc
      _ = (e (e.symm (τ.symm z))).1 := (C.over_base i _ (e.map_target htgt)).symm
      _ = (τ.symm z).1 := congrArg Prod.fst (e.right_inv htgt)
      _ = z.1 := rfl
  have hzero (b : U) : (b, 0) ∈ c.source ∧ c (b, 0) = g b := by
    have he : τ.symm (b, 0) = e (g b) := Prod.ext (C.over_base i _ (hg b)).symm (zero_add _)
    have htgt : τ.symm (b, 0) ∈ e.target := he.symm ▸ e.map_source (hg b)
    exact ⟨⟨mem_univ _, htgt⟩,
      (congrArg e.symm he).trans (e.left_inv (hg b))⟩
  let R := RelativeSquare p
  letI : LocallyOfFiniteType R.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst X.hom X.hom ≫ (X.hom ≫ M.hom)))
  letI : QuasiCompact R.hom :=
    inferInstanceAs (QuasiCompact (pullback.fst X.hom X.hom ≫ (X.hom ≫ M.hom)))
  letI : IsSeparated R.hom :=
    inferInstanceAs (IsSeparated (pullback.fst X.hom X.hom ≫ (X.hom ≫ M.hom)))
  have hf (f : X ⊗ X ⟶ X) : f.left ≫ X.hom = pullback.fst X.hom X.hom ≫ X.hom :=
    Over.w f
  let μ (f : X ⊗ X ⟶ X) : R ⟶ T := Over.homMk f.left (by
    change f.left ≫ X.hom ≫ M.hom = pullback.fst X.hom X.hom ≫ X.hom ≫ M.hom
    rw [← Category.assoc, hf f, Category.assoc])
  have hμ (f : X ⊗ X ⟶ X) : μ f ≫ p = ChartInput.relativeSquareBase p :=
    Over.OverMorphism.ext (hf f)
  have hfix (f : X ⊗ X ⟶ X) (hfS : lift s s ≫ f = s) (b : U) :
      ChartInput.mapRelativeBinary (μ f) (hμ f) (c (b, 0)) (c (b, 0)) rfl = c (b, 0) := by
    have hdiag : a ≫ ChartInput.relativeDiagonal p ≫ μ f = a := by
      apply Over.OverMorphism.ext
      have hpair : s.left ≫ (ChartInput.relativeDiagonal p).left = (lift s s).left := by
        apply pullback.hom_ext
        · let π := pullback.fst X.hom X.hom
          have hfst : (ChartInput.relativeDiagonal p).left ≫ pullback.fst X.hom X.hom =
              𝟙 X.left := pullback.lift_fst _ _ _
          calc
            (s.left ≫ (ChartInput.relativeDiagonal p).left) ≫ π =
                s.left ≫ (ChartInput.relativeDiagonal p).left ≫ π := Category.assoc _ _ _
            _ = s.left ≫ 𝟙 X.left := congrArg (s.left ≫ ·) hfst
            _ = s.left := Category.comp_id _
            _ = (lift s s).left ≫ π :=
              (pullback.lift_fst s.left s.left ((Over.w s).trans (Over.w s).symm)).symm
        · let π := pullback.snd X.hom X.hom
          have hsnd : (ChartInput.relativeDiagonal p).left ≫ pullback.snd X.hom X.hom =
              𝟙 X.left := pullback.lift_snd _ _ _
          calc
            (s.left ≫ (ChartInput.relativeDiagonal p).left) ≫ π =
                s.left ≫ (ChartInput.relativeDiagonal p).left ≫ π := Category.assoc _ _ _
            _ = s.left ≫ 𝟙 X.left := congrArg (s.left ≫ ·) hsnd
            _ = s.left := Category.comp_id _
            _ = (lift s s).left ≫ π :=
              (pullback.lift_snd s.left s.left ((Over.w s).trans (Over.w s).symm)).symm
      calc
        s.left ≫ (ChartInput.relativeDiagonal p).left ≫ f.left =
            (s.left ≫ (ChartInput.relativeDiagonal p).left) ≫ f.left :=
          (Category.assoc _ _ _).symm
        _ = (lift s s).left ≫ f.left := congrArg (· ≫ f.left) hpair
        _ = s.left := congrArg (fun k : (𝟙_ (Over M.left)) ⟶ X ↦ k.left) hfS
    rw [(hzero b).2]
    exact ChartInput.mapRelativeBinary_section (q := qU) (μ f) (hμ f) a ha hdiag b
  let op (f : X ⊗ X ⟶ X) (z : U × (L × L)) : L :=
    if hl : (z.1, z.2.1) ∈ c.source then
      if hr : (z.1, z.2.2) ∈ c.source then
        (c.symm (ChartInput.mapRelativeBinary (μ f) (hμ f) (c (z.1, z.2.1))
          (c (z.1, z.2.2)) ((hbase _ hl).trans (hbase _ hr).symm))).2
      else 0
    else 0
  have hgerm (f : X ⊗ X ⟶ X) (hfS : lift s s ≫ f = s) (b : U) :=
    C.exists_binaryGerm (μ f) (hμ f) b c (hzero b).1 hbase (hfix f hfS b) hc hcs'
  have hop (f : X ⊗ X ⟶ X) (k : U × (L × L) → L) (z : U × (L × L))
      (hl : (z.1, z.2.1) ∈ c.source) (hr : (z.1, z.2.2) ∈ c.source)
      (hk : (z.1, k z) ∈ c.source)
      (heq : c (z.1, k z) = ChartInput.mapRelativeBinary (μ f) (hμ f)
        (c (z.1, z.2.1)) (c (z.1, z.2.2)) ((hbase _ hl).trans (hbase _ hr).symm)) :
      op f z = k z := by
    dsimp only [op]
    rw [dif_pos hl, dif_pos hr, ← heq]
    exact congrArg Prod.snd (c.left_inv hk)
  refine ⟨U, hU, ⟨{
    charts := C.chartedSpace, manifold := C.isManifold, chart := c
    zero_mem := fun b ↦ (hzero b).1
    chart_zero := fun b ↦ (hzero b).2.trans (hgq b)
    chart_over := hbase, chart_analytic := hc, chart_symm_analytic := hcs'
    fibre_chart := ?_, endomorphism_analytic := ?_
    binary := op, binary_analytic := ?_, binary_eq := ?_ }⟩⟩
  · intro b d hd
    let F := Fibre X (qU b)
    letI : SmoothOfRelativeDimension d (SchemeFibre p (qU b)).hom :=
      show SmoothOfRelativeDimension d F.hom from hd
    letI : QuasiCompact (SchemeFibre p (qU b)).hom :=
      inferInstanceAs (QuasiCompact (pullback.snd X.hom (qU b).left))
    letI : IsSeparated (SchemeFibre p (qU b)).hom :=
      inferInstanceAs (IsSeparated (pullback.snd X.hom (qU b).left))
    let sb := toUnit (Over.mk (qU b).left) ≫ s
    let z₀ : ComplexPoint F := Over.homMk
      (pullback.lift sb.left (𝟙 _) ((Over.w sb).trans (Category.id_comp _).symm))
      (pullback.lift_snd _ _ _)
    have hz₀ : fibreSection X (qU b) z₀ = sb := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
    have hpoint (z : ComplexPoint F) :
        fibrePointInPullback (p := p) (q := qU) b z = ofSection qU b (fibreSection X (qU b) z) :=
      Subtype.ext (Prod.ext rfl (Over.OverMorphism.ext rfl))
    have hzc : fibrePointInPullback (p := p) (q := qU) b z₀ ∈ e.source := by
      rw [hpoint, hz₀, ← hgq]
      exact hg b
    obtain ⟨k, hk, _, _, hkforward, _, hkhol, hkhol'⟩ := C.fibreChart i b d z₀ hzc
    let shift : L ≃ₜ L :=
      { toFun := fun v ↦ v - t b
        invFun := fun v ↦ v + t b
        left_inv := fun _ ↦ sub_add_cancel _ _
        right_inv := fun _ ↦ add_sub_cancel_right _ _
        continuous_toFun := continuous_id.sub continuous_const
        continuous_invFun := continuous_id.add continuous_const }
    let k' := k.trans shift.toOpenPartialHomeomorph
    have hk' : k'.source = k.source := inter_univ _
    have hshift : ContMDiff 𝓘(ℂ, L) 𝓘(ℂ, L) ω shift := contMDiff_id.sub contMDiff_const
    have hshift' : ContMDiff 𝓘(ℂ, L) 𝓘(ℂ, L) ω shift.symm := contMDiff_id.add contMDiff_const
    refine ⟨k', ?_, ?_, ?_, ?_⟩
    · intro z hz
      rw [hk', hk]
      change fibrePointInPullback (p := p) (q := qU) b z ∈ e.source
      rw [hpoint, hz, ← hgq]
      exact hg b
    · intro z hz
      have hz' : z ∈ k.source := hk' ▸ hz
      have hez : fibrePointInPullback (p := p) (q := qU) b z ∈ e.source := by
        change z ∈ fibrePointInPullback b ⁻¹' (C.sheet i).source
        rw [← hk]
        exact hz'
      have htranslate : τ.symm (b, k' z) = (b, k z) := by
        change (b, k z - t b + t b) = (b, k z)
        exact Prod.ext rfl (sub_add_cancel _ _)
      have heq : τ.symm (b, k' z) = e (fibrePointInPullback (p := p) (q := qU) b z) :=
        htranslate.trans (hkforward z hz').symm
      have htgt : τ.symm (b, k' z) ∈ e.target := heq.symm ▸ e.map_source hez
      refine ⟨⟨mem_univ _, htgt⟩, ?_⟩
      exact (congrArg e.symm heq).trans ((e.left_inv hez).trans (hpoint z))
    · exact hshift.comp_contMDiffOn (hkhol.mono fun _ hz ↦ hk' ▸ hz)
    · exact hkhol'.comp hshift'.contMDiffOn (fun _ hz ↦ hz.2)
  · intro _ f
    have hf' : f.left ≫ X.hom = X.hom := Over.w f
    let m : T ⟶ T := Over.homMk f.left (by
      change f.left ≫ X.hom ≫ M.hom = X.hom ≫ M.hom
      rw [← Category.assoc, hf'])
    have hm : m ≫ p = p := Over.OverMorphism.ext hf'
    have heq : ChartInput.mapEndomorphism (q := qU) m hm =
        fun x : P ↦ ofSection qU x.val.1 (toSection x ≫ f) :=
      funext fun x ↦ Subtype.ext (Prod.ext rfl (Over.OverMorphism.ext rfl))
    rw [← heq]
    exact C.endomorphism_contMDiff m hm
  · intro f hfS b
    obtain ⟨k, hka, hke⟩ := hgerm f hfS b
    have heq : k =ᶠ[𝓝 (b, ((0 : L), (0 : L)))] op f := by
      filter_upwards [hke] with z hz
      obtain ⟨hl, hr, hk, he⟩ := hz
      exact (hop f k z hl hr hk he).symm
    rw [← modelWithCornersSelf_prod (E := L) (F := L), chartedSpaceSelf_prod]
    exact hka.congr_of_eventuallyEq heq.symm
  · intro f hfS b
    obtain ⟨k, _, hke⟩ := hgerm f hfS b
    filter_upwards [hke] with z hz
    obtain ⟨hl, hr, hk, he⟩ := hz
    have hl' : (c (z.1, z.2.1)).val.1 = z.1 := hbase _ hl
    have hr' : (c (z.1, z.2.2)).val.1 = z.1 := hbase _ hr
    let x := toSection (M := M) (X := X) (q := qU) (c (z.1, z.2.1))
    let y := toSection (M := M) (X := X) (q := qU) (c (z.1, z.2.2))
    let xb : Over.mk (qU z.1).left ⟶ X := congrArg qU hl' ▸ x
    let yb : Over.mk (qU z.1).left ⟶ X := congrArg qU hr' ▸ y
    have hxl : xb.left = x.left := sectionLeft_of_eq (congrArg qU hl') x
    have hyl : yb.left = y.left := sectionLeft_of_eq (congrArg qU hr') y
    rw [hop f k z hl hr hk he]
    refine ⟨hl, hr, hk, xb, yb, ?_, ?_, he.trans ?_⟩
    · apply Subtype.ext
      exact Prod.ext hl' (Over.OverMorphism.ext hxl.symm)
    · apply Subtype.ext
      exact Prod.ext hr' (Over.OverMorphism.ext hyl.symm)
    · apply Subtype.ext
      refine Prod.ext hl' (Over.OverMorphism.ext ?_)
      let u := (c (z.1, z.2.1)).val.2
      let v := (c (z.1, z.2.2)).val.2
      have huv : Point.map p u = Point.map p v :=
        ChartInput.basePoint_eq (hl'.trans hr'.symm)
      let pair := relativePair p u v huv
      have huv' : u.left ≫ X.hom = v.left ≫ X.hom :=
        congrArg (fun w : ComplexPoint M ↦ w.left) huv
      have hxy : xb.left ≫ X.hom = yb.left ≫ X.hom := (Over.w xb).trans (Over.w yb).symm
      have hpair : pair.left = (lift xb yb).left := by
        apply pullback.hom_ext
        · exact (pullback.lift_fst u.left v.left huv').trans
            (hxl.symm.trans (pullback.lift_fst xb.left yb.left hxy).symm)
        · exact (pullback.lift_snd u.left v.left huv').trans
            (hyl.symm.trans (pullback.lift_snd xb.left yb.left hxy).symm)
      exact congrArg (· ≫ f.left) hpair

#print axioms smoothPullback_sectionCharts_aux

end HodgeLean.Foundations.Library.Families.SmoothPullbackCharts
