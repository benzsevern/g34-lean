module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.GeometricFibrePolynomialDefs
public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFieldTransfer
public import HodgeLean.Foundations.Library.Curves.Picard.Families.PullbackHelpers

import HodgeLean.Foundations.Library.Hilbert.HilbertFieldBoundAdapterProofs
import HodgeLean.Foundations.Library.Hilbert.HilbertFibreIdentification
import HodgeLean.Foundations.Library.BaseChange.AffinePushforwardLocalization

/-! # Fibre-point independence of the fibre Hilbert polynomial (U5 lemma A, step 1)

PAPER: weil-qsqrt3-v1.5.tex l.357 (relative Hilbert schemes, citing Voisin II §3.3.2 pp.90-94). The
paper is silent; standard source Hartshorne III Prop 9.3 (flat base change), citation not checked
against the text.

* `globalSectionFinite_fieldExtension`: finiteness of global sections of a quasi-coherent sheaf on
  a qcqs scheme over a field is invariant under a field extension (the rank half is main's
  `globalSectionRank_fieldExtension`);
* `fibreHasHilbertPolynomial_fieldExtension_iff`: the fibre condition is invariant under a field
  extension of the base point;
* `fibreHasHilbertPolynomial_residuePoint_iff_of_fieldExtension`: step 1 of U5 lemma A, through the
  factorization `Spec K ⟶ Spec κ(x) ⟶ T` of a geometric point.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap productMap_isPullback)
open HodgeLean.Foundations.Curves.Picard.LineBundles (unit unit_isQuasicoherent)
open HodgeLean.Foundations.Library.BaseChange

open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Hilbert

namespace GeometricFibrePointIndependence

private theorem twist_isQuasicoherent_fibre (n d : ℕ) :
    (projectiveDegreeTwist n d).IsQuasicoherent := by
  let X := (degreeProjectiveSpace n).left
  let L := projectiveDegreeTwist n d
  letI : (unit X).IsQuasicoherent := unit_isQuasicoherent X
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    ((sheafOfModulesEquivalence X).functor.mapIso (MonoidalCategory.leftUnitor L))
    (ProjSpace.isQuasicoherent_tensor_twistingSheaf ℂ n (unit X) d)

private theorem comap_subscheme_isPullback {X Y : Scheme}
    (J : X.IdealSheafData) (a : Y ⟶ X) :
    let I := J.comap a
    IsPullback I.subschemeι
      (Scheme.IdealSheafData.subschemeMap I J a (J.le_map_comap a)) a J.subschemeι := by
  intro I
  apply isPullback_of_isClosedImmersion I.subschemeι J.subschemeι _ a
  · exact (Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _).symm
  · rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι]

-- choice-def: The section comparison uses only the existence of an isomorphism between these modules.
private def subschemeQuotientPullbackIso {X Y : Scheme} (a : Y ⟶ X)
    (J : X.IdealSheafData) (M : X.Modules) (N : Y.Modules) [M.IsQuasicoherent]
    (t : (Scheme.Modules.pullback a).obj M ≅ N) :
    (Scheme.Modules.pullback a).obj
      ((pushforward J.subschemeι).obj ((Scheme.Modules.pullback J.subschemeι).obj M)) ≅
      (pushforward (J.comap a).subschemeι).obj
        ((Scheme.Modules.pullback (J.comap a).subschemeι).obj N) := by
  let I := J.comap a
  let c := Scheme.IdealSheafData.subschemeMap I J a (J.le_map_comap a)
  let f := (affineRestriction_pullback_iso J.subschemeι I.subschemeι c a
    (comap_subscheme_isPullback J a) M).choose
  exact f ≪≫ (pushforward I.subschemeι).mapIso ((Scheme.Modules.pullback I.subschemeι).mapIso t)

private theorem finite_iff_of_linearEquiv {R A B : Type*} [Semiring R] [AddCommMonoid A]
    [AddCommMonoid B] [Module R A] [Module R B] (e : A ≃ₗ[R] B) :
    Module.Finite R A ↔ Module.Finite R B :=
  ⟨fun _ => Module.Finite.equiv e, fun _ => Module.Finite.equiv e.symm⟩

/-- Over fields, a vector space is finite-dimensional exactly when its scalar extension is. Source:
Bourbaki, Algebra I (1989), Ch. II §7.8, `dim_L (L ⊗_K V) = dim_K V`, citation not checked against
the text. -/
theorem finite_baseChange_iff_of_field {K L : Type} [Field K] [Field L] [Algebra K L]
    (V : Type) [AddCommGroup V] [Module K V] :
    Module.Finite L (L ⊗[K] V) ↔ Module.Finite K V := by
  rw [← Module.rank_lt_aleph0_iff, ← Module.rank_lt_aleph0_iff, Module.rank_baseChange,
    Cardinal.lift_lt_aleph0]

/-- Finiteness of global sections over `Γ(Spec R, ⊤)` agrees with finiteness over `R`.
Source: Hartshorne, Algebraic Geometry (1977), II Prop 2.2(c) (`Γ(Spec R, 𝒪) = R`). -/
theorem sectionsOverSpec_finite_iff {R : Type} [Field R] {Y : Scheme.{0}}
    (f : Y ⟶ Spec (.of R)) (F : Y.Modules) :
    Module.Finite Γ(Spec (.of R), ⊤) Γ((pushforward f).obj F, ⊤) ↔
      Module.Finite R (sectionModuleOverBase f F ⊤) := by
  let ρ := Scheme.ΓSpecIso (.of R)
  let j : Γ((pushforward f).obj F, ⊤) ≃+ sectionModuleOverBase f F ⊤ := AddEquiv.refl _
  have hscalar : ∀ (r : Γ(Spec (.of R), ⊤)) (x : Γ((pushforward f).obj F, ⊤)),
      j (r • x) = ρ.hom r • j x := by
    intro r x
    have hρ : ρ.hom ≫ ρ.inv ≫ f.appLE ⊤ ⊤ le_top = f.app ⊤ := by
      rw [Iso.hom_inv_id_assoc]
      exact Scheme.Hom.appLE_eq_app _
    have happ : (ρ.inv ≫ f.appLE ⊤ ⊤ le_top).hom (ρ.hom r) = (f.app ⊤).hom r :=
      congrArg (fun φ => φ.hom r) hρ
    change _ = (ρ.inv ≫ f.appLE ⊤ ⊤ le_top).hom (ρ.hom r) • (show Γ(F, ⊤) from x)
    rw [happ]
    rfl
  haveI : RingHomSurjective ρ.hom.hom := ⟨ρ.commRingCatIsoToRingEquiv.surjective⟩
  let g : Γ((pushforward f).obj F, ⊤) →ₛₗ[ρ.hom.hom] sectionModuleOverBase f F ⊤ :=
    { toFun := j
      map_add' := j.map_add
      map_smul' := hscalar }
  exact LinearMap.finite_iff_of_bijective g j.bijective

/-- Finiteness of the global sections of a quasi-coherent sheaf on a qcqs scheme over a field is
invariant under a field extension.
Source: Stacks Project, Lemma 30.5.2 (Tag 02KH), degree 0, with
`dim_L (L ⊗_K V) = dim_K V`, citation not checked against the text. -/
theorem globalSectionFinite_fieldExtension {K L : Type} [Field K] [Field L] [Algebra K L]
    {X XL : Scheme.{0}} (p : X ⟶ Spec (.of K)) (pL : XL ⟶ Spec (.of L)) (h : XL ⟶ X)
    (H : IsPullback h pL p (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    [QuasiCompact p] [QuasiSeparated p] (M : X.Modules) [M.IsQuasicoherent]
    (N : XL.Modules) (e : (Scheme.Modules.pullback h).obj M ≅ N) :
    Module.Finite Γ(Spec (.of K), ⊤) Γ((pushforward p).obj M, ⊤) ↔
      Module.Finite Γ(Spec (.of L), ⊤) Γ((pushforward pL).obj N, ⊤) := by
  have hbase := LinearMap.finite_iff_of_bijective
    (geometricSectionComparison p pL h H.w M ⊤)
    (qcqsSections_flatBaseChange_bijective p pL h H M ⊤
      (isCompact_top_of_quasiCompact p) (isQuasiSeparated_top_of_quasiSeparated p))
  rw [Scheme.Hom.preimage_top, finite_baseChange_iff_of_field] at hbase
  let eTop := (toOModulePresheafHom pL e.hom).app (⊤ : XL.Opens)
  let eTopInv := (toOModulePresheafHom pL e.inv).app (⊤ : XL.Opens)
  have hleft : Function.LeftInverse eTopInv eTop := by
    intro x
    change (e.hom.app ⊤ ≫ e.inv.app ⊤) x = x
    rw [← Scheme.Modules.Hom.comp_app, e.hom_inv_id, Scheme.Modules.Hom.id_app]
    rfl
  have hright : Function.RightInverse eTopInv eTop := by
    intro x
    change (e.inv.app ⊤ ≫ e.hom.app ⊤) x = x
    rw [← Scheme.Modules.Hom.comp_app, e.inv_hom_id, Scheme.Modules.Hom.id_app]
    rfl
  have heTop : Function.Bijective eTop := ⟨hleft.injective, hright.surjective⟩
  rw [sectionsOverSpec_finite_iff p M, sectionsOverSpec_finite_iff pL N, hbase]
  exact finite_iff_of_linearEquiv (LinearEquiv.ofBijective eTop heTop)

/-- The twisted section spaces of a fibre and of its scalar extension along `k ⊆ K` have the same
finiteness and the same dimension.
Source: Hartshorne, Algebraic Geometry (1977), III Prop 9.3 (flat base change), degree 0,
citation not checked against the text. -/
theorem fibreSections_fieldExtension (n : ℕ) {k K : Type} [Field k] [Field K] [Algebra k K]
    (s : Spec (.of k) ⟶ Spec ↧ℂ) (sK : Spec (.of K) ⟶ Spec ↧ℂ)
    (hs : Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ s = sK)
    (J : (Product (degreeProjectiveSpace n) (Over.mk s)).IdealSheafData) (d : ℕ) :
    let X := degreeProjectiveSpace n
    let J' := J.comap (productMap X
      (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap k K))) hs : Over.mk sK ⟶ Over.mk s))
    let M := (pushforward (J.subschemeι ≫ pullback.snd X.hom s)).obj
      ((Scheme.Modules.pullback (J.subschemeι ≫ pullback.fst X.hom s)).obj
        (projectiveDegreeTwist n d))
    let M' := (pushforward (J'.subschemeι ≫ pullback.snd X.hom sK)).obj
      ((Scheme.Modules.pullback (J'.subschemeι ≫ pullback.fst X.hom sK)).obj
        (projectiveDegreeTwist n d))
    (Module.Finite Γ(Spec (.of K), ⊤) Γ(M', ⊤) ↔ Module.Finite Γ(Spec (.of k), ⊤) Γ(M, ⊤)) ∧
      Module.finrank Γ(Spec (.of K), ⊤) Γ(M', ⊤) = Module.finrank Γ(Spec (.of k), ⊤) Γ(M, ⊤) := by
  intro X J' M M'
  let σ := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let τ : Over.mk sK ⟶ Over.mk s := Over.homMk σ hs
  let a := productMap X τ
  let p := pullback.snd X.hom s
  let pL := pullback.snd X.hom sK
  let r := pullback.fst X.hom s
  let rL := pullback.fst X.hom sK
  have ha : a ≫ r = rL := by simp [a, r, rL, productMap]
  have hL : IsPullback a pL p σ := productMap_isPullback X τ
  letI : IsProper p := inferInstanceAs (IsProper (pullback.snd (ProjSpace.π ℂ n) s))
  let T := projectiveDegreeTwist n d
  let Mr := (Scheme.Modules.pullback r).obj T
  let F := (pushforward J.subschemeι).obj ((Scheme.Modules.pullback J.subschemeι).obj Mr)
  let Mr' := (Scheme.Modules.pullback rL).obj T
  let F' := (pushforward J'.subschemeι).obj ((Scheme.Modules.pullback J'.subschemeι).obj Mr')
  letI : T.IsQuasicoherent := twist_isQuasicoherent_fibre n d
  letI : Mr.IsQuasicoherent := HilbertFibreIdentificationProofs.pullback_isQuasicoherent r T
  letI : ((Scheme.Modules.pullback J.subschemeι).obj Mr).IsQuasicoherent :=
    HilbertFibreIdentificationProofs.pullback_isQuasicoherent J.subschemeι Mr
  letI : F.IsQuasicoherent := isQuasicoherent_affinePushforward J.subschemeι _
  let t : (Scheme.Modules.pullback a).obj Mr ≅ Mr' :=
    (Scheme.Modules.pullbackComp a r).app T ≪≫ (Scheme.Modules.pullbackCongr ha).app T
  let f' := subschemeQuotientPullbackIso a J Mr Mr' t
  have hrank := globalSectionRank_fieldExtension p pL a hL F F' f'
  have hfin := globalSectionFinite_fieldExtension p pL a hL F F' f'
  let j := J.subschemeι
  let v := (pushforwardComp j p).app ((Scheme.Modules.pullback j).obj Mr) ≪≫
    (pushforward (j ≫ p)).mapIso ((Scheme.Modules.pullbackComp j r).app T)
  let ev := (SheafOfModules.evaluation (Spec (.of k)).ringCatSheaf (Opposite.op ⊤)).mapIso
    ((sheafOfModulesEquivalence (Spec (.of k))).functor.mapIso v)
  let j' := J'.subschemeι
  let v' := (pushforwardComp j' pL).app ((Scheme.Modules.pullback j').obj Mr') ≪≫
    (pushforward (j' ≫ pL)).mapIso ((Scheme.Modules.pullbackComp j' rL).app T)
  let ev' := (SheafOfModules.evaluation (Spec (.of K)).ringCatSheaf (Opposite.op ⊤)).mapIso
    ((sheafOfModulesEquivalence (Spec (.of K))).functor.mapIso v')
  refine ⟨?_, ?_⟩
  · exact (finite_iff_of_linearEquiv ev'.toLinearEquiv).symm.trans
      (hfin.symm.trans (finite_iff_of_linearEquiv ev.toLinearEquiv))
  · exact ev'.toLinearEquiv.finrank_eq.symm.trans (hrank.symm.trans ev.toLinearEquiv.finrank_eq)

/-- The fibre condition is invariant under a field extension `k ⊆ K` of the base point.
Source: Hartshorne, Algebraic Geometry (1977), III Prop 9.3 (flat base change), degree 0,
citation not checked against the text. -/
theorem fibreHasHilbertPolynomial_fieldExtension_iff (n : ℕ) (P : Polynomial ℚ)
    {k K : Type} [Field k] [Field K] [Algebra k K]
    (s : Spec (.of k) ⟶ Spec ↧ℂ) (sK : Spec (.of K) ⟶ Spec ↧ℂ)
    (hs : Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ s = sK)
    (J : (Product (degreeProjectiveSpace n) (Over.mk s)).IdealSheafData) :
    FibreHasHilbertPolynomial (degreeProjectiveSpace n) (projectiveDegreeTwist n) P K sK
        (J.comap (productMap (degreeProjectiveSpace n)
          (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap k K))) hs :
            Over.mk sK ⟶ Over.mk s))) ↔
      FibreHasHilbertPolynomial (degreeProjectiveSpace n) (projectiveDegreeTwist n) P k s J := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, fun d hd => ?_⟩
    obtain ⟨hf, hr⟩ := fibreSections_fieldExtension n s sK hs J d
    obtain ⟨h1, h2⟩ := hN d hd
    exact ⟨hf.1 h1, (congrArg (fun m : ℕ => (m : ℚ)) hr.symm).trans h2⟩
  · rintro ⟨N, hN⟩
    refine ⟨N, fun d hd => ?_⟩
    obtain ⟨hf, hr⟩ := fibreSections_fieldExtension n s sK hs J d
    obtain ⟨h1, h2⟩ := hN d hd
    exact ⟨hf.2 h1, (congrArg (fun m : ℕ => (m : ℚ)) hr).trans h2⟩

/-- A geometric point that factors through `Spec κ ⟶ T` has the fibre condition of that
`κ`-point.
Source: Hartshorne, Algebraic Geometry (1977), III Prop 9.3 (flat base change), degree 0,
citation not checked against the text. -/
theorem fibreHasHilbertPolynomial_factor_iff (n : ℕ) (P : Polynomial ℚ)
    (T : Over (Spec ↧ℂ)) (J : (Product (degreeProjectiveSpace n) T).IdealSheafData)
    {κ K : Type} [Field κ] [Field K] [Algebra κ K] (u₀ : Spec (.of κ) ⟶ T.left)
    (s : Spec (.of K) ⟶ Spec ↧ℂ) (t : Over.mk s ⟶ T)
    (ht : t.left = Spec.map (CommRingCat.ofHom (algebraMap κ K)) ≫ u₀) :
    FibreHasHilbertPolynomial (degreeProjectiveSpace n) (projectiveDegreeTwist n) P K s
        (J.comap (productMap (degreeProjectiveSpace n) t)) ↔
      FibreHasHilbertPolynomial (degreeProjectiveSpace n) (projectiveDegreeTwist n) P κ
        (u₀ ≫ T.hom)
        (J.comap (productMap (degreeProjectiveSpace n)
          (Over.homMk u₀ rfl : Over.mk (u₀ ≫ T.hom) ⟶ T))) := by
  let σ := Spec.map (CommRingCat.ofHom (algebraMap κ K))
  have hs : σ ≫ (u₀ ≫ T.hom) = s := by
    rw [← Category.assoc, ← ht]
    exact Over.w t
  let u : Over.mk (u₀ ≫ T.hom) ⟶ T := Over.homMk u₀ rfl
  let τ : Over.mk s ⟶ Over.mk (u₀ ≫ T.hom) := Over.homMk σ hs
  have htu : t = τ ≫ u := Over.OverMorphism.ext ht
  rw [htu, HodgeLean.Foundations.Curves.Picard.Families.ideal_pullback_comp]
  exact fibreHasHilbertPolynomial_fieldExtension_iff n P (u₀ ≫ T.hom) s hs _

/-- The fibre Hilbert polynomial at a geometric point agrees with the one at the residue geometric
point of its image: both are scalar extensions of the fibre over `κ(t y)`.
Source: Hartshorne, Algebraic Geometry (1977), III Prop 9.3 (flat base change), degree 0, applied
to `κ(x) ⊆ K` and `κ(x) ⊆ κ(x)‾`, citation not checked against the text. -/
theorem fibreHasHilbertPolynomial_residuePoint_iff_of_fieldExtension (n : ℕ) (P : Polynomial ℚ)
    (T : Over (Spec ↧ℂ)) (J : (Product (degreeProjectiveSpace n) T).IdealSheafData)
    (K : Type) [Field K] [IsAlgClosed K] (s : Spec (CommRingCat.of K) ⟶ Spec ↧ℂ)
    (t : Over.mk s ⟶ T) (y : Spec (CommRingCat.of K)) :
    FibreHasHilbertPolynomial (degreeProjectiveSpace n) (projectiveDegreeTwist n) P K s
        (J.comap (productMap (degreeProjectiveSpace n) t)) ↔
      FibreHasHilbertPolynomial (degreeProjectiveSpace n) (projectiveDegreeTwist n) P
        (AlgebraicClosure (T.left.residueField (t.left y)))
        (residueGeometricPointMap T (t.left y) ≫ T.hom)
        (J.comap (productMap (degreeProjectiveSpace n) (residueGeometricPoint T (t.left y)))) := by
  obtain rfl : y = IsLocalRing.closedPoint K := Subsingleton.elim _ _
  let x₀ := t.left (IsLocalRing.closedPoint K)
  haveI : IsLocalHom (Scheme.stalkClosedPointTo t.left).hom :=
    Scheme.isLocalHom_stalkClosedPointTo' t.left
  let ψ : T.left.residueField x₀ ⟶ CommRingCat.of K :=
    T.left.descResidueField (Scheme.stalkClosedPointTo t.left)
  letI : Algebra (T.left.residueField x₀) K := ψ.hom.toAlgebra
  have ht : t.left = Spec.map (CommRingCat.ofHom (algebraMap (T.left.residueField x₀) K)) ≫
      T.left.fromSpecResidueField x₀ :=
    (Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K T.left t.left).symm
  rw [fibreHasHilbertPolynomial_factor_iff n P T J (κ := T.left.residueField x₀)
      (T.left.fromSpecResidueField x₀) s t ht,
    fibreHasHilbertPolynomial_factor_iff n P T J (κ := T.left.residueField x₀)
      (T.left.fromSpecResidueField x₀) _ (residueGeometricPoint T x₀) rfl]


#print axioms globalSectionFinite_fieldExtension
#print axioms fibreHasHilbertPolynomial_fieldExtension_iff
#print axioms fibreHasHilbertPolynomial_residuePoint_iff_of_fieldExtension

end GeometricFibrePointIndependence

end HodgeLean.Foundations.Library.Hilbert
