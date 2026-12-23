module

public import HodgeLean.Adapters.NormalConeB3Embed
public import HodgeLean.Adapters.NormalConeB3Diagonal
public import HodgeLean.Adapters.NormalConeB3Tangent

@[expose] public section

/-! # Diagonal cone coefficient: the tangent bundle is the normal bundle of the diagonal

For an affine open `U` of a separated scheme over a field, `W = pr₁⁻¹ U ∩ pr₂⁻¹ U` is affine with
ring `Γ(U) ⊗ₖ Γ(U)`, and the diagonal ideal over `W` is the kernel of the multiplication. So the
conormal algebras over `U` and `W` are isomorphic, compatibly with restriction to basic opens;
these isomorphisms glue to an isomorphism of the tangent bundle with the normal bundle.
-/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry TensorProduct

universe u

variable {k : Type u} [Field k] {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k))

/-- The affine open `pr₁⁻¹ U ∩ pr₂⁻¹ U` of `Y ×ₖ Y`.
Source: theorem `a3b3_tangentToProduct_bijective`. -/
def a3b3_prodOpen (U : Y.affineOpens) : (pullback p p : Scheme.{u}).affineOpens :=
  ⟨pullback.fst p p ⁻¹ᵁ U.1 ⊓ pullback.snd p p ⁻¹ᵁ U.1,
    (a3b3_tangentToProduct_bijective p U.1 U.2 _ rfl).1⟩

/-- The comparison map over the product open. -/
abbrev a3b3_prodMap (U : Y.affineOpens) :
    letI := (a3b2_fieldMap k Y p U.1).toAlgebra
    Γ(Y, U.1) ⊗[k] Γ(Y, U.1) →+* Γ((pullback p p : Scheme.{u}), (a3b3_prodOpen p U).1) :=
  a3b3_tangentToProduct p U.1 (a3b3_prodOpen p U).1 rfl

theorem a3b3_prodOpen_le_fst (U : Y.affineOpens) :
    (a3b3_prodOpen p U).1 ≤ pullback.fst p p ⁻¹ᵁ U.1 := inf_le_left

theorem a3b3_prodOpen_le_snd (U : Y.affineOpens) :
    (a3b3_prodOpen p U).1 ≤ pullback.snd p p ⁻¹ᵁ U.1 := inf_le_right

theorem a3b3_prodMap_tmul (U : Y.affineOpens) (a b : Γ(Y, U.1)) :
    letI := (a3b2_fieldMap k Y p U.1).toAlgebra
    a3b3_prodMap p U (a ⊗ₜ[k] b) =
      (pullback.fst p p).appLE U.1 (a3b3_prodOpen p U).1
          (a3b3_prodOpen_le_fst p U) a *
        (pullback.snd p p).appLE U.1 (a3b3_prodOpen p U).1
          (a3b3_prodOpen_le_snd p U) b :=
  rfl

theorem a3b3_prodMap_bijective (U : Y.affineOpens) : Function.Bijective (a3b3_prodMap p U) :=
  (a3b3_tangentToProduct_bijective p U.1 U.2 _ rfl).2

/-- The diagonal pulls the product open back to the open.
Source: Mathlib, `pullback.diagonal_fst` and `pullback.diagonal_snd`. -/
theorem a3b3_prodOpen_preimage (U : Y.affineOpens) :
    pullback.diagonal p ⁻¹ᵁ (a3b3_prodOpen p U).1 = U.1 := by
  ext z
  change (pullback.fst p p) (pullback.diagonal p z) ∈ U.1 ∧
    (pullback.snd p p) (pullback.diagonal p z) ∈ U.1 ↔ z ∈ U.1
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.diagonal_fst,
    pullback.diagonal_snd]
  simp

section sep
variable [IsSeparated p]

/-- Over the product open the diagonal ideal is the image of the kernel of the multiplication.
Source: Hartshorne, *Algebraic Geometry*, II, §8 (`Ω` as `I/I²` for the diagonal); Mathlib,
`Scheme.Hom.ker_apply` and `Ideal.map_comap_of_surjective`. -/
theorem a3b3_diagonalIdeal_prodOpen (U : Y.affineOpens) :
    letI := (a3b2_fieldMap k Y p U.1).toAlgebra
    (a3b3_diagonalIdeal p).ideal (a3b3_prodOpen p U) =
      (KaehlerDifferential.ideal k Γ(Y, U.1)).map (a3b3_prodMap p U) := by
  let := (a3b2_fieldMap k Y p U.1).toAlgebra
  have hle : U.1 ≤ pullback.diagonal p ⁻¹ᵁ (a3b3_prodOpen p U).1 :=
    (a3b3_prodOpen_preimage p U).ge
  set ψ := ((pullback.diagonal p).appLE (a3b3_prodOpen p U).1 U.1 hle).hom
  have hcomp : ψ.comp (a3b3_prodMap p U) =
      (Algebra.TensorProduct.lmul' k : Γ(Y, U.1) ⊗[k] Γ(Y, U.1) →ₐ[k] Γ(Y, U.1)).toRingHom :=
    a3b3_diagonal_appLE_tangentToProduct p U.1 _ rfl hle
  have hideal : (a3b3_diagonalIdeal p).ideal (a3b3_prodOpen p U) = RingHom.ker ψ := by
    rw [a3b3_diagonalIdeal, Scheme.Hom.ker_apply]
    ext x
    simp only [RingHom.mem_ker]
    constructor
    · intro hx
      change ((pullback.diagonal p).app _ ≫ Y.presheaf.map (homOfLE hle).op) x = 0
      rw [CommRingCat.comp_apply, hx, map_zero]
    · intro hx
      rw [Scheme.Hom.app_eq_appLE, ← Scheme.Hom.appLE_map (pullback.diagonal p) hle
        (homOfLE (a3b3_prodOpen_preimage p U).le).op, CommRingCat.comp_apply]
      change Y.presheaf.map _ (ψ x) = 0
      rw [hx, map_zero]
  rw [hideal, ← Ideal.map_comap_of_surjective _ (a3b3_prodMap_bijective p U).2 (RingHom.ker ψ),
    RingHom.comap_ker, hcomp]
  rfl

/-- The comparison map carries the kernel of the multiplication into the diagonal ideal. -/
theorem a3b3_prodMap_le (U : Y.affineOpens) :
    letI := (a3b2_fieldMap k Y p U.1).toAlgebra
    (KaehlerDifferential.ideal k Γ(Y, U.1)).map (a3b3_prodMap p U) ≤
      (a3b3_diagonalIdeal p).ideal (a3b3_prodOpen p U) :=
  (a3b3_diagonalIdeal_prodOpen p U).ge

/-- The inverse comparison map carries the diagonal ideal into the kernel of the multiplication. -/
theorem a3b3_prodMap_symm_le (U : Y.affineOpens) :
    letI := (a3b2_fieldMap k Y p U.1).toAlgebra
    ((a3b3_diagonalIdeal p).ideal (a3b3_prodOpen p U)).map
        (RingEquiv.ofBijective _ (a3b3_prodMap_bijective p U)).symm.toRingHom ≤
      KaehlerDifferential.ideal k Γ(Y, U.1) := by
  let := (a3b2_fieldMap k Y p U.1).toAlgebra
  rw [a3b3_diagonalIdeal_prodOpen, Ideal.map_map]
  have : (RingEquiv.ofBijective _ (a3b3_prodMap_bijective p U)).symm.toRingHom.comp
      (a3b3_prodMap p U) = RingHom.id _ :=
    RingHom.ext fun x => (RingEquiv.ofBijective _ (a3b3_prodMap_bijective p U)).symm_apply_apply x
  rw [this, Ideal.map_id]

/-- The conormal algebras over `U` (Kähler) and over the product open (diagonal) are isomorphic.
Source: Hartshorne, *Algebraic Geometry*, II, §8; theorem `a3b3_diagonalIdeal_prodOpen`. -/
def a3b3_prodConormalEquiv (U : Y.affineOpens) :
    letI := (a3b2_fieldMap k Y p U.1).toAlgebra
    a3b3_conormalAlg (KaehlerDifferential.ideal k Γ(Y, U.1)) ≃+*
      a3b3_conormalAlg ((a3b3_diagonalIdeal p).ideal (a3b3_prodOpen p U)) :=
  letI := (a3b2_fieldMap k Y p U.1).toAlgebra
  RingEquiv.ofRingHom
    (a3b3_conormalMap (a3b3_prodMap p U) _ _ (a3b3_prodMap_le p U))
    (a3b3_conormalMap (RingEquiv.ofBijective _ (a3b3_prodMap_bijective p U)).symm.toRingHom _ _
      (a3b3_prodMap_symm_le p U))
    (by
      rw [a3b3_conormalMap_comp _ _ _ _ _ _ _ (by
        rw [← Ideal.map_map]
        exact (Ideal.map_mono (a3b3_prodMap_symm_le p U)).trans (a3b3_prodMap_le p U))]
      exact a3b3_conormalMap_id _ (RingHom.ext fun x =>
        (RingEquiv.ofBijective _ (a3b3_prodMap_bijective p U)).apply_symm_apply x) _ _)
    (by
      rw [a3b3_conormalMap_comp _ _ _ _ _ _ _ (by
        rw [← Ideal.map_map]
        exact (Ideal.map_mono (a3b3_prodMap_le p U)).trans (a3b3_prodMap_symm_le p U))]
      exact a3b3_conormalMap_id _ (RingHom.ext fun x =>
        (RingEquiv.ofBijective _ (a3b3_prodMap_bijective p U)).symm_apply_apply x) _ _)


end sep

/-! ## Gluing along basic opens -/

section glue
variable {X : Scheme.{u}} {F : X.AffineZariskiSiteᵒᵖ ⥤ CommRingCat.{u}}
  {α : (Scheme.AffineZariskiSite.toOpensFunctor X).op ⋙ X.presheaf ⟶ F} (H : α.Coequifibered)

/-- A chart of a relative gluing has image the preimage of its affine open.
Source: Mathlib, `Scheme.Cover.RelativeGluingData.preimage_toBase_eq_range_ι`. -/
theorem a3b3_glueChart_range (U : X.AffineZariskiSite) :
    Set.range ((Scheme.AffineZariskiSite.relativeGluingData H).cover.f U) =
      Set.range ((Scheme.AffineZariskiSite.relativeGluingData H).toBase ⁻¹ᵁ U.1).ι := by
  rw [Scheme.Opens.range_ι]
  have := (Scheme.AffineZariskiSite.relativeGluingData H).preimage_toBase_eq_range_ι U
  change _ = (Scheme.AffineZariskiSite.relativeGluingData H).toBase ⁻¹' (U.1 : Set X)
  rw [← Scheme.Opens.range_ι U.1]
  exact this.symm

end glue

/-- The normal bundle lies over the support of the ideal: on the chart over an affine open `W`,
the conormal algebra is an algebra over `Γ(W)/I(W)`.
Source: Mathlib, `Scheme.IdealSheafData.mem_support_iff_of_mem` and
`IsAffineOpen.fromSpec_preimage_basicOpen`. -/
theorem a3b3_normalBundleProj_mem_support (X : Scheme.{u}) (I : X.IdealSheafData)
    (H : (a3b3_normalDiagramMap X I).Coequifibered) (x : a3b3_normalBundle X I H) :
    a3b3_normalBundleProj X I H x ∈ I.support := by
  obtain ⟨q, hq⟩ := (Scheme.AffineZariskiSite.relativeGluingData H).cover.covers x
  rw [← hq]
  suffices key : ∀ (W : X.AffineZariskiSite) (q : Spec (CommRingCat.of
      (a3b3_conormalAlg (I.ideal ⟨W.1, W.2⟩)))),
      ((Scheme.AffineZariskiSite.relativeGluingData H).cover.f W ≫
        (Scheme.AffineZariskiSite.relativeGluingData H).toBase) q ∈ I.support from key _ q
  intro W q
  rw [a3b3_glueChart_toBase H W]
  change W.2.fromSpec (Spec.map ((a3b3_normalDiagramMap X I).app (Opposite.op W)) q) ∈ I.support
  set P := Spec.map ((a3b3_normalDiagramMap X I).app (Opposite.op W)) q
  have hmem : W.2.fromSpec P ∈ W.1 := by
    have h := W.2.range_fromSpec
    exact h.subset (Set.mem_range_self P)
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨W.1, W.2⟩) hmem,
    Scheme.mem_zeroLocus_iff]
  intro f hf hbo
  have h1 : P ∈ W.2.fromSpec ⁻¹ᵁ X.basicOpen f := hbo
  rw [IsAffineOpen.fromSpec_preimage_basicOpen] at h1
  apply h1
  change algebraMap Γ(X, W.1) (a3b3_conormalAlg (I.ideal ⟨W.1, W.2⟩)) f ∈ q.asIdeal
  rw [a3b3_conormalAlg_algebraMap_eq_zero _ f hf]
  exact zero_mem _

/-- Maps out of the preimages of the affine opens that are compatible with restriction to basic
opens agree on overlaps.
Source: Mathlib, `exists_basicOpen_le_affine_inter` and `Scheme.Cover.hom_ext`. -/
theorem a3b3_glue_of_restrict {T S N : Scheme.{u}} (g : T ⟶ S)
    (P : ∀ U : S.affineOpens, (g ⁻¹ᵁ U.1).toScheme ⟶ N)
    (hP : ∀ (W U : S.affineOpens) (_ : a3b2_site W ⟶ a3b2_site U) (h : W.1 ≤ U.1),
      T.homOfLE (g.preimage_mono h) ≫ P U = P W)
    (U V : S.affineOpens) :
    pullback.fst (g ⁻¹ᵁ U.1).ι (g ⁻¹ᵁ V.1).ι ≫ P U =
      pullback.snd (g ⁻¹ᵁ U.1).ι (g ⁻¹ᵁ V.1).ι ≫ P V := by
  set Q := pullback (g ⁻¹ᵁ U.1).ι (g ⁻¹ᵁ V.1).ι
  set ρ : Q ⟶ S := pullback.fst _ _ ≫ (g ⁻¹ᵁ U.1).ι ≫ g
  let Sx := {W : S.affineOpens // a3b2_site W ≤ a3b2_site U ∧ a3b2_site W ≤ a3b2_site V}
  have hcov : TopologicalSpace.IsOpenCover fun W : Sx => ρ ⁻¹ᵁ W.1.1 := by
    refine TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun x => ?_)
    have hU : ρ x ∈ U.1 := (pullback.fst (g ⁻¹ᵁ U.1).ι (g ⁻¹ᵁ V.1).ι x).2
    have hV : ρ x ∈ V.1 := by
      have e : ρ = pullback.snd _ _ ≫ (g ⁻¹ᵁ V.1).ι ≫ g := by
        simp only [ρ, pullback.condition_assoc]
      rw [e]
      exact (pullback.snd (g ⁻¹ᵁ U.1).ι (g ⁻¹ᵁ V.1).ι x).2
    obtain ⟨f, f', e, hx⟩ := exists_basicOpen_le_affine_inter U.2 V.2 (ρ x) ⟨hU, hV⟩
    let W : S.affineOpens := ⟨S.basicOpen f, U.2.basicOpen f⟩
    have hW : W ∈ {W : S.affineOpens | a3b2_site W ≤ a3b2_site U ∧ a3b2_site W ≤ a3b2_site V} :=
      ⟨⟨f, rfl⟩, ⟨f', e.symm⟩⟩
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨W, hW⟩, hx⟩
  refine Scheme.Cover.hom_ext (Q.openCoverOfIsOpenCover _ hcov) _ _ fun (W : Sx) => ?_
  change (ρ ⁻¹ᵁ W.1.1).ι ≫ _ = (ρ ⁻¹ᵁ W.1.1).ι ≫ _
  have fU : a3b2_site W.1 ⟶ a3b2_site U := homOfLE W.2.1
  have fV : a3b2_site W.1 ⟶ a3b2_site V := homOfLE W.2.2
  have hWU : W.1.1 ≤ U.1 := Scheme.AffineZariskiSite.toOpens_mono fU.le
  have hWV : W.1.1 ≤ V.1 := Scheme.AffineZariskiSite.toOpens_mono fV.le
  set m := (ρ ⁻¹ᵁ W.1.1).ι ≫ pullback.fst _ _ ≫ (g ⁻¹ᵁ U.1).ι
  have hm : Set.range m ⊆ Set.range (g ⁻¹ᵁ W.1.1).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    exact y.2
  let ℓ := IsOpenImmersion.lift (g ⁻¹ᵁ W.1.1).ι m hm
  have hℓ : ℓ ≫ (g ⁻¹ᵁ W.1.1).ι = m := IsOpenImmersion.lift_fac _ _ _
  have h1 : (ρ ⁻¹ᵁ W.1.1).ι ≫ pullback.fst _ _ = ℓ ≫ T.homOfLE (g.preimage_mono hWU) := by
    rw [← cancel_mono (g ⁻¹ᵁ U.1).ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι, hℓ]
  have h2 : (ρ ⁻¹ᵁ W.1.1).ι ≫ pullback.snd _ _ = ℓ ≫ T.homOfLE (g.preimage_mono hWV) := by
    rw [← cancel_mono (g ⁻¹ᵁ V.1).ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι, hℓ,
      ← pullback.condition]
  rw [← Category.assoc, h1, Category.assoc, hP W.1 U fU hWU, ← Category.assoc, h2,
    Category.assoc, hP W.1 V fV hWV]


/-! ## Restriction of the comparison isomorphisms -/

section restrict
variable {p}

/-- Restriction between opens as a map of `k`-algebras for the scalars of `a3b2_fieldMap`. -/
def a3b3_resAlg {V U : Y.Opens} (h : V ≤ U) :
    letI := (a3b2_fieldMap k Y p U).toAlgebra
    letI := (a3b2_fieldMap k Y p V).toAlgebra
    Γ(Y, U) →ₐ[k] Γ(Y, V) :=
  letI := (a3b2_fieldMap k Y p U).toAlgebra
  letI := (a3b2_fieldMap k Y p V).toAlgebra
  { (Y.presheaf.map (homOfLE h).op).hom with
    commutes' := RingHom.congr_fun (a3b2_fieldMap_res k Y p h) }

theorem a3b3_tangentDiagram_map {U V : Y.AffineZariskiSite} (f : U ⟶ V) :
    (a3b3_tangentDiagram p).map f.op = (letI := (a3b2_fieldMap k Y p V.1).toAlgebra
      letI := (a3b2_fieldMap k Y p U.1).toAlgebra
      CommRingCat.ofHom (a3b3_kaehlerConormalMap
        (a3b3_resAlg (p := p) (Scheme.AffineZariskiSite.toOpens_mono f.le)))) := rfl

variable (p)

theorem a3b3_prodOpen_mono {W U : Y.affineOpens} (h : W.1 ≤ U.1) :
    (a3b3_prodOpen p W).1 ≤ (a3b3_prodOpen p U).1 :=
  inf_le_inf ((pullback.fst p p).preimage_mono h) ((pullback.snd p p).preimage_mono h)

/-- The comparison maps commute with restriction.
Source: Mathlib, `Scheme.Hom.map_appLE` and `Scheme.Hom.appLE_map`. -/
theorem a3b3_prodMap_restrict {W U : Y.affineOpens} (h : W.1 ≤ U.1) :
    letI := (a3b2_fieldMap k Y p U.1).toAlgebra
    letI := (a3b2_fieldMap k Y p W.1).toAlgebra
    (a3b3_prodMap p W).comp (Algebra.TensorProduct.map (a3b3_resAlg (p := p) h)
        (a3b3_resAlg (p := p) h)).toRingHom =
      ((pullback p p : Scheme.{u}).presheaf.map
        (homOfLE (a3b3_prodOpen_mono p h)).op).hom.comp (a3b3_prodMap p U) := by
  let := (a3b2_fieldMap k Y p U.1).toAlgebra
  let := (a3b2_fieldMap k Y p W.1).toAlgebra
  refine a3b3_tensor_ringHom_ext (fun a b => ?_)
  rw [RingHom.comp_apply, RingHom.comp_apply]
  have e : (Algebra.TensorProduct.map (a3b3_resAlg (p := p) h) (a3b3_resAlg (p := p) h)).toRingHom
      (a ⊗ₜ[k] b) = a3b3_resAlg (p := p) h a ⊗ₜ[k] a3b3_resAlg (p := p) h b :=
    Algebra.TensorProduct.map_tmul _ _ _ _
  rw [e, a3b3_prodMap_tmul, a3b3_prodMap_tmul, map_mul]
  congr 1
  · change ((Y.presheaf.map (homOfLE h).op) ≫ (pullback.fst p p).appLE _ _ _) a =
      ((pullback.fst p p).appLE _ _ _ ≫ (pullback p p : Scheme.{u}).presheaf.map _) a
    rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  · change ((Y.presheaf.map (homOfLE h).op) ≫ (pullback.snd p p).appLE _ _ _) b =
      ((pullback.snd p p).appLE _ _ _ ≫ (pullback p p : Scheme.{u}).presheaf.map _) b
    rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

/-- The product open of a basic open is a basic open of the product open.
Source: Mathlib, `Scheme.basicOpen_mul` and `Scheme.basicOpen_appLE`. -/
theorem a3b3_prodOpen_basicOpen {U : Y.affineOpens} (g : Γ(Y, U.1)) {W : Y.affineOpens}
    (hg : Y.basicOpen g = W.1) :
    letI := (a3b2_fieldMap k Y p U.1).toAlgebra
    (pullback p p : Scheme.{u}).basicOpen (a3b3_prodMap p U (g ⊗ₜ[k] g)) =
      (a3b3_prodOpen p W).1 := by
  let := (a3b2_fieldMap k Y p U.1).toAlgebra
  rw [a3b3_prodMap_tmul, Scheme.basicOpen_mul, Scheme.basicOpen_appLE,
    Scheme.basicOpen_appLE, hg]
  change _ = pullback.fst p p ⁻¹ᵁ W.1 ⊓ pullback.snd p p ⁻¹ᵁ W.1
  have h : W.1 ≤ U.1 := hg ▸ Y.basicOpen_le g
  have h1 := (pullback.fst p p).preimage_mono h
  have h2 := (pullback.snd p p).preimage_mono h
  change (pullback.fst p p ⁻¹ᵁ U.1 ⊓ pullback.snd p p ⁻¹ᵁ U.1 ⊓ pullback.fst p p ⁻¹ᵁ W.1) ⊓
    (pullback.fst p p ⁻¹ᵁ U.1 ⊓ pullback.snd p p ⁻¹ᵁ U.1 ⊓ pullback.snd p p ⁻¹ᵁ W.1) = _
  apply le_antisymm
  · exact le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
  · exact le_inf (le_inf (le_inf (inf_le_left.trans h1) (inf_le_right.trans h2)) inf_le_left)
      (le_inf (le_inf (inf_le_left.trans h1) (inf_le_right.trans h2)) inf_le_right)


variable [IsSeparated p]

/-- The conormal isomorphisms commute with restriction.
Source: theorems `a3b3_prodMap_restrict` and `a3b3_conormalMap_comp`. -/
theorem a3b3_prodConormalEquiv_restrict {W U : Y.affineOpens} (h : W.1 ≤ U.1) :
    letI := (a3b2_fieldMap k Y p U.1).toAlgebra
    letI := (a3b2_fieldMap k Y p W.1).toAlgebra
    (a3b3_prodConormalEquiv p W).toRingHom.comp
        (a3b3_kaehlerConormalMap (a3b3_resAlg (p := p) h)) =
      (a3b3_conormalMap ((pullback p p : Scheme.{u}).presheaf.map
        (homOfLE (a3b3_prodOpen_mono p h)).op).hom _ _
        (a3b3_res_ideal_le _ (show a3b3_prodOpen p W ≤ a3b3_prodOpen p U from
          a3b3_prodOpen_mono p h))).comp (a3b3_prodConormalEquiv p U).toRingHom := by
  let := (a3b2_fieldMap k Y p U.1).toAlgebra
  let := (a3b2_fieldMap k Y p W.1).toAlgebra
  change (a3b3_conormalMap (a3b3_prodMap p W) _ _ (a3b3_prodMap_le p W)).comp
      (a3b3_conormalMap _ _ _ (a3b3_kaehlerIdeal_map_le _)) =
    (a3b3_conormalMap _ _ _ _).comp (a3b3_conormalMap (a3b3_prodMap p U) _ _ (a3b3_prodMap_le p U))
  rw [a3b3_conormalMap_comp _ _ _ _ _ _ _ (by
      rw [← Ideal.map_map]
      exact (Ideal.map_mono (a3b3_kaehlerIdeal_map_le _)).trans (a3b3_prodMap_le p W)),
    a3b3_conormalMap_comp _ _ _ _ _ _ _ (by
      rw [← Ideal.map_map]
      exact (Ideal.map_mono (a3b3_prodMap_le p U)).trans (a3b3_res_ideal_le _
        (show a3b3_prodOpen p W ≤ a3b3_prodOpen p U from a3b3_prodOpen_mono p h)))]
  exact a3b3_conormalMap_congr (a3b3_prodMap_restrict p h) _ _ _ _

/-- The inverse conormal isomorphisms commute with restriction. -/
theorem a3b3_prodConormalEquiv_symm_restrict {W U : Y.affineOpens} (h : W.1 ≤ U.1) :
    letI := (a3b2_fieldMap k Y p U.1).toAlgebra
    letI := (a3b2_fieldMap k Y p W.1).toAlgebra
    (a3b3_kaehlerConormalMap (a3b3_resAlg (p := p) h)).comp
        (a3b3_prodConormalEquiv p U).symm.toRingHom =
      (a3b3_prodConormalEquiv p W).symm.toRingHom.comp
        (a3b3_conormalMap ((pullback p p : Scheme.{u}).presheaf.map
        (homOfLE (a3b3_prodOpen_mono p h)).op).hom _ _
        (a3b3_res_ideal_le _ (show a3b3_prodOpen p W ≤ a3b3_prodOpen p U from
          a3b3_prodOpen_mono p h))) := by
  let := (a3b2_fieldMap k Y p U.1).toAlgebra
  let := (a3b2_fieldMap k Y p W.1).toAlgebra
  have H := a3b3_prodConormalEquiv_restrict p h
  refine RingHom.ext fun x => (a3b3_prodConormalEquiv p W).injective ?_
  have := RingHom.congr_fun H ((a3b3_prodConormalEquiv p U).symm x)
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply] at this ⊢
  exact this

end restrict


/-! ## The pieces of the isomorphism -/

section pieces
variable (HT : (a3b3_tangentDiagramMap p).Coequifibered)
  (HN : (a3b3_normalDiagramMap (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)).Coequifibered)

/-- The part of the tangent bundle over an affine open. -/
abbrev a3b3_tanOpen (U : Y.affineOpens) : (a3b3_tangentBundle p HT).Opens :=
  a3b3_tangentBundleProj p HT ⁻¹ᵁ U.1

instance a3b3_tangentChart_isOpenImmersion (U : Y.affineOpens) :
    IsOpenImmersion (a3b3_tangentChart p HT U) :=
  (Scheme.AffineZariskiSite.relativeGluingData HT).cover.map_prop _

/-- The part of the tangent bundle over an affine open is the chart. -/
def a3b3_tanChartIso (U : Y.affineOpens) :
    (a3b3_tanOpen p HT U).toScheme ≅ (letI := (a3b2_fieldMap k Y p U.1).toAlgebra
      Spec (CommRingCat.of (a3b3_conormalAlg (KaehlerDifferential.ideal k Γ(Y, U.1))))) :=
  IsOpenImmersion.isoOfRangeEq (a3b3_tanOpen p HT U).ι (a3b3_tangentChart p HT U)
    (a3b3_glueChart_range HT (a3b2_site U)).symm

@[reassoc]
theorem a3b3_tanChartIso_fac (U : Y.affineOpens) :
    (a3b3_tanChartIso p HT U).hom ≫ a3b3_tangentChart p HT U = (a3b3_tanOpen p HT U).ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

variable [IsSeparated p]

/-- The isomorphism over an affine open: the chart of the tangent bundle, the inverse conormal
isomorphism and the chart of the normal bundle over the product open. -/
def a3b3_tanPiece (U : Y.affineOpens) :
    (a3b3_tanOpen p HT U).toScheme ⟶
      a3b3_normalBundle (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p) HN :=
  letI := (a3b2_fieldMap k Y p U.1).toAlgebra
  (a3b3_tanChartIso p HT U).hom ≫
    Spec.map (CommRingCat.ofHom (a3b3_prodConormalEquiv p U).symm.toRingHom) ≫
      a3b3_normalChart _ _ HN (a3b3_prodOpen p U)

/-- The pieces are compatible with restriction to basic opens.
Source: theorems `a3b3_glueChart_restrict` and `a3b3_prodConormalEquiv_symm_restrict`. -/
theorem a3b3_tanPiece_restrict (W U : Y.affineOpens) (f : a3b2_site W ⟶ a3b2_site U)
    (h : W.1 ≤ U.1) :
    (a3b3_tangentBundle p HT).homOfLE ((a3b3_tangentBundleProj p HT).preimage_mono h) ≫
      a3b3_tanPiece p HT HN U = a3b3_tanPiece p HT HN W := by
  let := (a3b2_fieldMap k Y p U.1).toAlgebra
  let := (a3b2_fieldMap k Y p W.1).toAlgebra
  obtain ⟨g, hg⟩ := f.le
  let fN : a3b2_site (a3b3_prodOpen p W) ⟶ a3b2_site (a3b3_prodOpen p U) :=
    homOfLE ⟨a3b3_prodMap p U (g ⊗ₜ[k] g), a3b3_prodOpen_basicOpen p g hg⟩
  have hT : a3b3_tangentChart p HT W = Spec.map (CommRingCat.ofHom
      (a3b3_kaehlerConormalMap (a3b3_resAlg (p := p) h))) ≫ a3b3_tangentChart p HT U :=
    a3b3_glueChart_restrict HT f
  have hN : a3b3_normalChart _ _ HN (a3b3_prodOpen p W) = Spec.map (CommRingCat.ofHom
      (a3b3_conormalMap ((pullback p p : Scheme.{u}).presheaf.map
        (homOfLE (a3b3_prodOpen_mono p h)).op).hom _ _
        (a3b3_res_ideal_le _ (show a3b3_prodOpen p W ≤ a3b3_prodOpen p U from
          a3b3_prodOpen_mono p h)))) ≫ a3b3_normalChart _ _ HN (a3b3_prodOpen p U) :=
    a3b3_glueChart_restrict HN fN
  have h1 : (a3b3_tangentBundle p HT).homOfLE ((a3b3_tangentBundleProj p HT).preimage_mono h) ≫
      (a3b3_tanChartIso p HT U).hom = (a3b3_tanChartIso p HT W).hom ≫ Spec.map (CommRingCat.ofHom
        (a3b3_kaehlerConormalMap (a3b3_resAlg (p := p) h))) := by
    rw [← cancel_mono (a3b3_tangentChart p HT U), Category.assoc, Category.assoc,
      a3b3_tanChartIso_fac, Scheme.homOfLE_ι, ← hT, a3b3_tanChartIso_fac]
  have hring := a3b3_prodConormalEquiv_symm_restrict p h
  have e : Spec.map (CommRingCat.ofHom (a3b3_kaehlerConormalMap (a3b3_resAlg (p := p) h))) ≫
      Spec.map (CommRingCat.ofHom (a3b3_prodConormalEquiv p U).symm.toRingHom) =
      Spec.map (CommRingCat.ofHom (a3b3_prodConormalEquiv p W).symm.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (a3b3_conormalMap ((pullback p p : Scheme.{u}).presheaf.map
          (homOfLE (a3b3_prodOpen_mono p h)).op).hom _ _
          (a3b3_res_ideal_le _ (show a3b3_prodOpen p W ≤ a3b3_prodOpen p U from
            a3b3_prodOpen_mono p h)))) := by
    have := congrArg (fun φ => Spec.map (CommRingCat.ofHom φ)) hring
    simp only [CommRingCat.ofHom_comp, Spec.map_comp] at this
    exact this
  have e1 := congrArg (fun m => m ≫ Spec.map (CommRingCat.ofHom
    (a3b3_prodConormalEquiv p U).symm.toRingHom) ≫ a3b3_normalChart _ _ HN (a3b3_prodOpen p U)) h1
  have e2 := congrArg (fun m => (a3b3_tanChartIso p HT W).hom ≫ m ≫
    a3b3_normalChart _ _ HN (a3b3_prodOpen p U)) e
  simp only [Category.assoc] at e1 e2
  refine e1.trans (e2.trans ?_)
  exact congrArg (fun m => (a3b3_tanChartIso p HT W).hom ≫ Spec.map (CommRingCat.ofHom
    (a3b3_prodConormalEquiv p W).symm.toRingHom) ≫ m) hN.symm


/-- The scalars of the tangent chart over an affine open, through the left factor. -/
def a3b3_tanScalar (U : Y.affineOpens) :
    letI := (a3b2_fieldMap k Y p U.1).toAlgebra
    Γ(Y, U.1) ⟶ CommRingCat.of (a3b3_conormalAlg (KaehlerDifferential.ideal k Γ(Y, U.1))) :=
  letI := (a3b2_fieldMap k Y p U.1).toAlgebra
  CommRingCat.ofHom ((algebraMap (Γ(Y, U.1) ⊗[k] Γ(Y, U.1)) _).comp
    (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := Γ(Y, U.1)) (B := Γ(Y, U.1))))

omit [IsSeparated p] in
theorem a3b3_tangentChart_proj (U : Y.affineOpens) :
    a3b3_tangentChart p HT U ≫ a3b3_tangentBundleProj p HT =
      Spec.map (a3b3_tanScalar p U) ≫ U.2.fromSpec :=
  a3b3_glueChart_toBase HT (a3b2_site U)

/-- The comparison on scalars through the first projection. -/
theorem a3b3_prodConormal_fst (U : Y.affineOpens) :
    letI := (a3b2_fieldMap k Y p U.1).toAlgebra
    (pullback.fst p p).appLE U.1 (a3b3_prodOpen p U).1
        (a3b3_prodOpen_le_fst p U) ≫
      CommRingCat.ofHom (algebraMap _ (a3b3_conormalAlg
        ((a3b3_diagonalIdeal p).ideal (a3b3_prodOpen p U)))) ≫
      CommRingCat.ofHom (a3b3_prodConormalEquiv p U).symm.toRingHom =
      a3b3_tanScalar p U := by
  let := (a3b2_fieldMap k Y p U.1).toAlgebra
  ext a
  have e : (pullback.fst p p).appLE U.1 (a3b3_prodOpen p U).1
      (a3b3_prodOpen_le_fst p U) a =
      a3b3_prodMap p U (a ⊗ₜ[k] 1) := by
    rw [a3b3_prodMap_tmul, map_one, mul_one]
  change a3b3_conormalMap (RingEquiv.ofBijective _ (a3b3_prodMap_bijective p U)).symm.toRingHom
    _ _ (a3b3_prodMap_symm_le p U) (algebraMap _ _ ((pullback.fst p p).appLE U.1
      (a3b3_prodOpen p U).1 _ a)) = algebraMap _ _ (a ⊗ₜ[k] (1 : Γ(Y, U.1)))
  have hs : (RingEquiv.ofBijective _ (a3b3_prodMap_bijective p U)).symm.toRingHom
      (a3b3_prodMap p U (a ⊗ₜ[k] 1)) = a ⊗ₜ[k] 1 :=
    (RingEquiv.ofBijective _ (a3b3_prodMap_bijective p U)).symm_apply_apply (a ⊗ₜ[k] 1)
  rw [e, a3b3_conormalMap_algebraMap, hs]

/-- The comparison on scalars through the second projection: modulo the kernel of the
multiplication, `1 ⊗ a = a ⊗ 1`. -/
theorem a3b3_prodConormal_snd (U : Y.affineOpens) :
    letI := (a3b2_fieldMap k Y p U.1).toAlgebra
    (pullback.snd p p).appLE U.1 (a3b3_prodOpen p U).1
        (a3b3_prodOpen_le_snd p U) ≫
      CommRingCat.ofHom (algebraMap _ (a3b3_conormalAlg
        ((a3b3_diagonalIdeal p).ideal (a3b3_prodOpen p U)))) ≫
      CommRingCat.ofHom (a3b3_prodConormalEquiv p U).symm.toRingHom =
      a3b3_tanScalar p U := by
  let := (a3b2_fieldMap k Y p U.1).toAlgebra
  ext a
  have e : (pullback.snd p p).appLE U.1 (a3b3_prodOpen p U).1
      (a3b3_prodOpen_le_snd p U) a =
      a3b3_prodMap p U (1 ⊗ₜ[k] a) := by
    rw [a3b3_prodMap_tmul, map_one, one_mul]
  change a3b3_conormalMap (RingEquiv.ofBijective _ (a3b3_prodMap_bijective p U)).symm.toRingHom
    _ _ (a3b3_prodMap_symm_le p U) (algebraMap _ _ ((pullback.snd p p).appLE U.1
      (a3b3_prodOpen p U).1 _ a)) = algebraMap _ _ (a ⊗ₜ[k] (1 : Γ(Y, U.1)))
  have hs : (RingEquiv.ofBijective _ (a3b3_prodMap_bijective p U)).symm.toRingHom
      (a3b3_prodMap p U (1 ⊗ₜ[k] a)) = 1 ⊗ₜ[k] a :=
    (RingEquiv.ofBijective _ (a3b3_prodMap_bijective p U)).symm_apply_apply (1 ⊗ₜ[k] a)
  rw [e, a3b3_conormalMap_algebraMap, hs, ← sub_eq_zero, ← map_sub]
  exact a3b3_conormalAlg_algebraMap_eq_zero _ _
    (KaehlerDifferential.one_smul_sub_smul_one_mem_ideal k a)

/-- The pieces lie over the diagonal.
Source: theorems `a3b3_prodConormal_fst`, `a3b3_prodConormal_snd` and
`IsAffineOpen.SpecMap_appLE_fromSpec`. -/
theorem a3b3_tanPiece_proj (U : Y.affineOpens) :
    a3b3_tanPiece p HT HN U ≫ a3b3_normalBundleProj _ _ HN =
      (a3b3_tanOpen p HT U).ι ≫ a3b3_tangentBundleProj p HT ≫ pullback.diagonal p := by
  let := (a3b2_fieldMap k Y p U.1).toAlgebra
  have hT := a3b3_tangentChart_proj p HT U
  have hQ : Spec.map (CommRingCat.ofHom (a3b3_prodConormalEquiv p U).symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap _ (a3b3_conormalAlg
        ((a3b3_diagonalIdeal p).ideal (a3b3_prodOpen p U))))) ≫ (a3b3_prodOpen p U).2.fromSpec =
      Spec.map (a3b3_tanScalar p U) ≫ U.2.fromSpec ≫ pullback.diagonal p := by
    apply pullback.hom_ext
    · have h1 := IsAffineOpen.SpecMap_appLE_fromSpec (pullback.fst p p) U.2 (a3b3_prodOpen p U).2
        (a3b3_prodOpen_le_fst p U)
      have h2 := congrArg Spec.map (a3b3_prodConormal_fst p U)
      simp only [Spec.map_comp, Category.assoc] at h1 h2 ⊢
      rw [← h1, reassoc_of% h2]
      simp only [pullback.diagonal_fst, Category.comp_id]
    · have h1 := IsAffineOpen.SpecMap_appLE_fromSpec (pullback.snd p p) U.2 (a3b3_prodOpen p U).2
        (a3b3_prodOpen_le_snd p U)
      have h2 := congrArg Spec.map (a3b3_prodConormal_snd p U)
      simp only [Spec.map_comp, Category.assoc] at h1 h2 ⊢
      rw [← h1, reassoc_of% h2]
      simp only [pullback.diagonal_snd, Category.comp_id]
  have e1 := congrArg (fun m => (a3b3_tanChartIso p HT U).hom ≫ m) hQ
  have e2 := congrArg (fun m => (a3b3_tanChartIso p HT U).hom ≫ m ≫ pullback.diagonal p) hT
  simp only [Category.assoc, a3b3_tanChartIso_fac_assoc] at e1 e2
  unfold a3b3_tanPiece
  simp only [Category.assoc, a3b3_normalChart_proj]
  exact e1.trans e2.symm


omit [IsSeparated p] in
/-- The parts of the tangent bundle over the affine opens cover it. -/
theorem a3b3_tanOpen_cover : TopologicalSpace.IsOpenCover fun U : Y.affineOpens =>
    a3b3_tanOpen p HT U := by
  change ⨆ U : Y.affineOpens, a3b3_tangentBundleProj p HT ⁻¹ᵁ U.1 = ⊤
  rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top]
  rfl

/-- The open cover of the tangent bundle by its parts over the affine opens. -/
abbrev a3b3_tanCover : (a3b3_tangentBundle p HT).OpenCover :=
  (a3b3_tangentBundle p HT).openCoverOfIsOpenCover _ (a3b3_tanOpen_cover p HT)

theorem a3b3_tanPiece_glue (U V : Y.affineOpens) :
    pullback.fst ((a3b3_tanCover p HT).f U) ((a3b3_tanCover p HT).f V) ≫
        a3b3_tanPiece p HT HN U =
      pullback.snd ((a3b3_tanCover p HT).f U) ((a3b3_tanCover p HT).f V) ≫
        a3b3_tanPiece p HT HN V :=
  a3b3_glue_of_restrict (a3b3_tangentBundleProj p HT) (a3b3_tanPiece p HT HN)
    (fun W U f h => a3b3_tanPiece_restrict p HT HN W U f h) U V

/-- The map from the tangent bundle to the normal bundle of the diagonal, glued from the pieces.
Source: Hartshorne, *Algebraic Geometry*, II, §8; theorem `a3b3_glue_of_restrict`. -/
def a3b3_tanToNormal : a3b3_tangentBundle p HT ⟶
    a3b3_normalBundle (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p) HN :=
  (a3b3_tanCover p HT).glueMorphisms (a3b3_tanPiece p HT HN) (a3b3_tanPiece_glue p HT HN)

theorem a3b3_ι_tanToNormal (U : Y.affineOpens) :
    (a3b3_tanOpen p HT U).ι ≫ a3b3_tanToNormal p HT HN = a3b3_tanPiece p HT HN U :=
  Scheme.Cover.ι_glueMorphisms (a3b3_tanCover p HT) (a3b3_tanPiece p HT HN)
    (a3b3_tanPiece_glue p HT HN) U

theorem a3b3_tanToNormal_proj :
    a3b3_tanToNormal p HT HN ≫ a3b3_normalBundleProj _ _ HN =
      a3b3_tangentBundleProj p HT ≫ pullback.diagonal p := by
  refine Scheme.Cover.hom_ext (a3b3_tanCover p HT) _ _ fun (U : Y.affineOpens) => ?_
  change (a3b3_tanOpen p HT U).ι ≫ _ = (a3b3_tanOpen p HT U).ι ≫ _
  rw [← Category.assoc, a3b3_ι_tanToNormal, a3b3_tanPiece_proj]

/-- The preimages of the product opens cover the normal bundle of the diagonal: it lies over the
diagonal.
Source: theorem `a3b3_normalBundleProj_mem_support`; Mathlib, `Scheme.Hom.support_ker`. -/
theorem a3b3_normalBundle_prodOpen_cover :
    ⨆ U : Y.affineOpens, a3b3_normalBundleProj _ _ HN ⁻¹ᵁ (a3b3_prodOpen p U).1 = ⊤ := by
  refine TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun x => ?_)
  have hs := a3b3_normalBundleProj_mem_support _ _ HN x
  have hsupp : ((a3b3_diagonalIdeal p).support : Set (pullback p p : Scheme.{u})) =
      Set.range (pullback.diagonal p) := by
    rw [a3b3_diagonalIdeal, Scheme.Hom.support_ker]
    exact ((pullback.diagonal p).isClosedEmbedding.isClosed_range).closure_eq
  have hs' : a3b3_normalBundleProj _ _ HN x ∈ Set.range (pullback.diagonal p) := by
    rw [← hsupp]
    exact hs
  obtain ⟨y, hy⟩ := hs'
  obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_affineOpens_eq_top Y).ge (Set.mem_univ y))
  refine TopologicalSpace.Opens.mem_iSup.2 ⟨U, ?_⟩
  change a3b3_normalBundleProj _ _ HN x ∈ (a3b3_prodOpen p U).1
  rw [← hy]
  change y ∈ pullback.diagonal p ⁻¹ᵁ (a3b3_prodOpen p U).1
  rw [a3b3_prodOpen_preimage]
  exact hU

/-- The glued map is an isomorphism: over the product open of each affine open it is the spectrum
of a conormal isomorphism.
Source: Hartshorne, *Algebraic Geometry*, II, §8; Mathlib,
`AlgebraicGeometry.IsZariskiLocalAtTarget.of_iSup_eq_top`. -/
theorem a3b3_tanToNormal_isIso : IsIso (a3b3_tanToNormal p HT HN) := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
    _ (a3b3_normalBundle_prodOpen_cover p HN) fun U => ?_
  change IsIso _
  let := (a3b2_fieldMap k Y p U.1).toAlgebra
  have e : a3b3_tanToNormal p HT HN ⁻¹ᵁ (a3b3_normalBundleProj _ _ HN ⁻¹ᵁ (a3b3_prodOpen p U).1) =
      a3b3_tanOpen p HT U := by
    rw [← Scheme.Hom.comp_preimage, a3b3_tanToNormal_proj, Scheme.Hom.comp_preimage,
      a3b3_prodOpen_preimage]
  have h : a3b3_tanToNormal p HT HN ∣_ (a3b3_normalBundleProj _ _ HN ⁻¹ᵁ (a3b3_prodOpen p U).1) =
      ((a3b3_tangentBundle p HT).isoOfEq e).hom ≫ (a3b3_tanChartIso p HT U).hom ≫
        Spec.map (CommRingCat.ofHom (a3b3_prodConormalEquiv p U).symm.toRingHom) ≫
          (IsOpenImmersion.isoOfRangeEq (a3b3_normalChart _ _ HN (a3b3_prodOpen p U)) _
            (a3b3_normalChart_range HN (a3b3_prodOpen p U))).hom := by
    rw [← cancel_mono (a3b3_normalBundleProj _ _ HN ⁻¹ᵁ (a3b3_prodOpen p U).1).ι,
      morphismRestrict_ι]
    simp only [Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac]
    change _ = _ ≫ a3b3_tanPiece p HT HN U
    rw [← a3b3_ι_tanToNormal, Scheme.isoOfEq_hom_ι_assoc]
  rw [h]
  have : IsIso (CommRingCat.ofHom (a3b3_prodConormalEquiv p U).symm.toRingHom) :=
    (a3b3_prodConormalEquiv p U).symm.toCommRingCatIso.isIso_hom
  infer_instance


/-- The chart normalization of the inverse.
Source: theorems `a3b3_ι_tanToNormal` and `a3b3_tanChartIso_fac`. -/
theorem a3b3_normalChart_tanToNormal_inv (U : Y.affineOpens) :
    letI := (a3b2_fieldMap k Y p U.1).toAlgebra
    haveI := a3b3_tanToNormal_isIso p HT HN
    a3b3_normalChart _ _ HN (a3b3_prodOpen p U) ≫ inv (a3b3_tanToNormal p HT HN) =
      Spec.map (CommRingCat.ofHom (a3b3_prodConormalEquiv p U).toRingHom) ≫
        a3b3_tangentChart p HT U := by
  let := (a3b2_fieldMap k Y p U.1).toAlgebra
  have := a3b3_tanToNormal_isIso p HT HN
  rw [IsIso.comp_inv_eq]
  have hc : a3b3_tangentChart p HT U = (a3b3_tanChartIso p HT U).inv ≫ (a3b3_tanOpen p HT U).ι := by
    rw [← a3b3_tanChartIso_fac, Iso.inv_hom_id_assoc]
  have hid : Spec.map (CommRingCat.ofHom (a3b3_prodConormalEquiv p U).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (a3b3_prodConormalEquiv p U).symm.toRingHom) = 𝟙 _ := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have : (a3b3_prodConormalEquiv p U).toRingHom.comp
        (a3b3_prodConormalEquiv p U).symm.toRingHom = RingHom.id _ :=
      RingHom.ext fun x => (a3b3_prodConormalEquiv p U).apply_symm_apply x
    rw [this]
    exact Spec.map_id _
  have e1 := congrArg (fun m => Spec.map (CommRingCat.ofHom
    (a3b3_prodConormalEquiv p U).toRingHom) ≫ (a3b3_tanChartIso p HT U).inv ≫ m)
    (a3b3_ι_tanToNormal p HT HN U)
  simp only [a3b3_tanPiece, Iso.inv_hom_id_assoc] at e1
  rw [hc, Category.assoc, Category.assoc, e1, reassoc_of% hid]

end pieces

end HodgeLean.Adapters
