module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.GrassmannianHilbertLocusDefs
public import HodgeLean.Foundations.Library.Hilbert.FixedHilbertGrassmannianPoint
public import HodgeLean.Foundations.Algebraic.GrassmannianSheafUniv
public import HodgeLean.Foundations.Library.BaseChange.GeometricFibreIso
public import HodgeLean.Foundations.Library.Hilbert.HilbertFibreIdentificationProofs
import all HodgeLean.Foundations.Library.Hilbert.HilbertKernelEvaluationProofs
import all HodgeLean.Foundations.Library.Hilbert.GrassmannianDegreeQuotientProofs
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Quasicoherent.QuasicoherentKernelGlobal

/-! # Proofs for the Hilbert locus in the Grassmannian (H-hilb unit U4)

On a flat fixed-polynomial kernel family over an affine locally Noetherian base, the tautological
quotient and the degree quotient of the family agree in high degree (the equal-rank argument),
from two one-step lemmas filled here: the evaluated tautological kernel vanishes on the subscheme
it cuts out (`coefficientIdeal_unit_eq_zero`), and an epimorphism between locally free sheaves of
the same finite rank is an isomorphism (`isIso_of_epi_free_affine`, through `tilde` and the
Orzech property).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

namespace GrassmannianHilbertLocusProofs


/-- The section quotient of `i`, pulled back along `f`, is the section quotient of `f ≫ i`.
Source: EGA I (Springer 1971), §9.7.4–9.7.5, the universal quotient pulled back along a
composite of base maps (`f5sheaf_pb_comp`). -/
theorem sectionQuotient_pb {n d k : ℕ} {H T : Over (Spec ↧ℂ)}
    (i : H ⟶ projectiveDegreeGrassmannian n d k) (f : T ⟶ H) :
    f5sheaf_QuotIso (f5sheaf_pb f.left (grassmannianLocusSectionQuotient i))
      (grassmannianLocusSectionQuotient (f ≫ i)) := by
  have h := f5sheaf_pb_comp f.left
    (i.left ≫ pullback.snd f5_complexStructure (f5_grassmannian k (projectiveDegreeRank n d)).hom)
    (f5sheaf_univπ k (projectiveDegreeRank n d))
  have e : f.left ≫ i.left ≫
      pullback.snd f5_complexStructure (f5_grassmannian k (projectiveDegreeRank n d)).hom =
      (f ≫ i).left ≫ pullback.snd f5_complexStructure
        (f5_grassmannian k (projectiveDegreeRank n d)).hom := by
    rw [Over.comp_left]
    exact (Category.assoc _ _ _).symm
  rw [e] at h
  exact h.symm

/-- The section quotient of the identity, pulled back along `g`, is the section quotient of `g`.
Source: EGA I (Springer 1971), §9.7.4–9.7.5 (`f5sheaf_pb_comp` at the identity). -/
theorem sectionQuotient_pb_id {n d k : ℕ} {T : Over (Spec ↧ℂ)}
    (g : T ⟶ projectiveDegreeGrassmannian n d k) :
    f5sheaf_QuotIso
      (f5sheaf_pb g.left (grassmannianLocusSectionQuotient (𝟙 (projectiveDegreeGrassmannian n d k))))
      (grassmannianLocusSectionQuotient g) := by
  have h := sectionQuotient_pb (𝟙 (projectiveDegreeGrassmannian n d k)) g
  rw [Category.comp_id] at h
  exact h


open Scheme.Modules in
/-- Pullback preserves local freeness of a given rank (copy of the private helper of
`GrassmannianDegreeQuotientProofs`).
Source: Stacks Project, Tag 01C5 (pullbacks of finite locally free modules). -/
theorem pullback_locallyFreeOfRank
    {X Y : Scheme.{0}} (g : X ⟶ Y) {k : ℕ} {L : Y.Modules} (hL : f5_IsLocallyFreeOfRank k L) :
    f5_IsLocallyFreeOfRank k ((Scheme.Modules.pullback g).obj L) := by
  intro x
  obtain ⟨U, hu, ⟨e⟩⟩ := hL (g x)
  let V := g ⁻¹ᵁ U
  let j := g.resLE U V le_rfl
  have w : V.ι ≫ g = j ≫ U.ι := (Scheme.Hom.resLE_comp_ι g le_rfl).symm
  let e₀ := (restrictFunctorIsoPullback U.ι).app L
  refine ⟨V, hu, ⟨?_⟩⟩
  exact (restrictFunctorIsoPullback V.ι).app _ ≪≫
    (pullbackComp V.ι g).app L ≪≫ (pullbackCongr w).app L ≪≫
    ((pullbackComp j U.ι).app L).symm ≪≫
    (Scheme.Modules.pullback j).mapIso (e₀.symm ≪≫ e) ≪≫ f5sheaf_pullbackFreeIso j (Fin k)

/-- In a line module, a section whose coordinate lies in the coefficient span of a map lies in
the range of that map. -/
private theorem mem_range_of_mem_coefficientSpan {R A B : Type} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (w : A →ₗ[R] B) (E : B ≃ₗ[R] R) (z : B) (hz : E z ∈ coefficientSpan w) :
    z ∈ LinearMap.range w := by
  let S : Submodule R R := (LinearMap.range w).map E.toLinearMap
  have hle : coefficientSpan w ≤ S := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨x, l, rfl⟩
    have hx : w x = E (w x) • E.symm 1 := by
      apply E.injective
      rw [map_smul, E.apply_symm_apply, smul_eq_mul, mul_one]
    rw [hx, map_smul, smul_eq_mul, mul_comm]
    exact S.smul_mem _ ⟨w x, LinearMap.mem_range_self w x, rfl⟩
  obtain ⟨y, hy, hyz⟩ := hle hz
  have hyz' : y = z := E.injective hyz
  exact hyz' ▸ hy

open Scheme.Modules in
/-- A map into a line module vanishes on the closed subscheme cut out by its coefficient ideal.
Source: EGA I (Springer 1971), §1.3 and §9.7.3 (quasi-coherent modules on a closed subscheme,
`M ⊗ 𝒪/I`), citation not checked against the text; local form `lineRestriction_coefficients_image`.
-/
theorem coefficientIdeal_unit_eq_zero {Y : Scheme.{0}} {K L : Y.Modules} (v : K ⟶ L)
    (hK : K.IsQuasicoherent) (hL : f5_IsLocallyFreeOfRank 1 L) :
    v ≫ (Scheme.Modules.pullbackPushforwardAdjunction
      (coefficientIdealOfModuleMap v).subschemeι).unit.app L = 0 := by
  classical
  let I := coefficientIdealOfModuleMap v
  let r := (Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app L
  have hloc : ∀ (W : Y.affineOpens)
      (e : L.restrict W.1.ι ≅ SheafOfModules.unit W.1.toScheme.ringCatSheaf)
      (s : Γ(K, W.1.ι ''ᵁ ⊤)), r.app (W.1.ι ''ᵁ ⊤) (v.app (W.1.ι ''ᵁ ⊤) s) = 0 := by
    intro W e s
    haveI : IsAffine W.1.toScheme := W.2
    let V : W.1.toScheme.affineOpens := ⟨⊤, isAffineOpen_top W.1.toScheme⟩
    let W' : Y.affineOpens := ⟨W.1.ι ''ᵁ V.1, V.2.image_of_isOpenImmersion W.1.ι⟩
    have hspan : coefficientSpan (sectionLinearMap (kernel.ι r) W'.1) = I.ideal W' :=
      lineRestriction_coefficients_image I L W.1.ι e V
    have hI : I.ideal W' = coefficientSpan (sectionLinearMap v W'.1) :=
      coefficientIdealOfModuleMap_ideal_aux v hK hL W'
    let E := line_sectionEquiv_image W.1.ι e V.1
    have hmem : E (v.app W'.1 s) ∈ coefficientSpan (sectionLinearMap (kernel.ι r) W'.1) := by
      rw [hspan, hI]
      exact Ideal.subset_span ⟨s, E.toLinearMap, rfl⟩
    exact (mem_range_kernel_app r W'.1 _).mp (mem_range_of_mem_coefficientSpan _ E _ hmem)
  let Nm := (Scheme.Modules.pushforward I.subschemeι).obj
    ((Scheme.Modules.pullback I.subschemeι).obj L)
  apply Scheme.Modules.hom_ext
  intro U
  ext s
  let NS : TopCat.Sheaf AddCommGrpCat Y := ⟨Nm.presheaf, Nm.isSheaf⟩
  let ι := {W : Y.affineOpens // W.1.ι ''ᵁ ⊤ ≤ U ∧
    Nonempty (L.restrict W.1.ι ≅ SheafOfModules.unit W.1.toScheme.ringCatSheaf)}
  refine NS.eq_of_locally_eq' (U := fun j : ι => j.1.1.ι ''ᵁ ⊤) U
    (fun j => homOfLE j.2.1) ?_ _ _ (fun j => ?_)
  · intro x hx
    obtain ⟨V, hxV, ht⟩ := hL x
    have hx' : x ∈ U ⊓ V := ⟨hx, hxV⟩
    obtain ⟨_, ⟨W : Y.Opens, hW, rfl⟩, hxW, hWV⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open hx' (U ⊓ V).isOpen
    have hWV : W ≤ U ⊓ V := hWV
    have hWeq : W.ι ''ᵁ ⊤ = W := W.ι.image_top_eq_opensRange.trans W.opensRange_ι
    refine TopologicalSpace.Opens.mem_iSup.mpr
      ⟨⟨⟨W, hW⟩, ?_, ⟨line_restrictUnitIso (hWV.trans inf_le_right) ht.some⟩⟩, ?_⟩
    · change W.ι ''ᵁ ⊤ ≤ U
      rw [hWeq]
      exact hWV.trans inf_le_left
    · change x ∈ W.ι ''ᵁ ⊤
      rw [hWeq]
      exact hxW
  · change Nm.presheaf.map _ ((v ≫ r).app U s) = Nm.presheaf.map _ ((0 : K ⟶ Nm).app U s)
    rw [f5sheaf_hom_naturality_apply, f5sheaf_hom_naturality_apply]
    change r.app _ (v.app _ _) = 0
    exact hloc j.1 j.2.2.some _

theorem grassmannianLocus_evaluatedKernel_restriction_eq_zero_aux {n d k : ℕ}
    {H T : Over (Spec ↧ℂ)} (i : H ⟶ projectiveDegreeGrassmannian n d k) (f : T ⟶ H) :
    let p := pullback.snd (degreeProjectiveSpace n).hom T.hom
    kernel.ι (f5sheaf_pb f.left (grassmannianLocusSectionQuotient i)) ≫
      projectiveDegreeSectionComparison n d T ≫ (Scheme.Modules.pushforward p).map
        (hilbertTwistRestriction ((grassmannianLocusDegreeIdeal i).comap
          (productMap (degreeProjectiveSpace n) f)) (projectiveDegreeTwist n d)) = 0 := by
  intro p
  let N := projectiveDegreeRank n d
  let S := i.left ≫ pullback.snd f5_complexStructure (f5_grassmannian k N).hom
  let ψ := f5sheaf_pb f.left (grassmannianLocusSectionQuotient i)
  let r := pullback.fst (degreeProjectiveSpace n).hom T.hom
  let adj := Scheme.Modules.pullbackPushforwardAdjunction p
  let w := (f5sheaf_pullbackFreeIso p (Fin N)).hom ≫ f5sheaf_pb r (projectiveDegreeEvaluation n d)
  let v := (Scheme.Modules.pullback p).map (kernel.ι ψ) ≫ w
  have hJ : (grassmannianLocusDegreeIdeal i).comap (productMap (degreeProjectiveSpace n) f) =
      coefficientIdealOfModuleMap v :=
    GrassmannianDegreeQuotientProofs.pullback_locusDegreeIdeal_eq_evaluatedKernel i f
  rw [hJ]
  have hU : f5_IsLocallyFreeOfRank k ((Scheme.Modules.pullback f.left).obj
      ((Scheme.Modules.pullback S).obj (f5sheaf_univQ k N))) :=
    pullback_locallyFreeOfRank f.left (pullback_locallyFreeOfRank S f5sheaf_univQ_locallyFree)
  haveI := locallyFree_quasicoherent hU
  haveI : (f5sheaf_free T.left (Fin N)).IsQuasicoherent := inferInstance
  haveI : (kernel ψ).IsQuasicoherent := Scheme.Modules.isQuasicoherent_kernel ψ
  have hK := HilbertFibreIdentificationProofs.pullback_isQuasicoherent p (kernel ψ)
  have hline := GrassmannianDegreeQuotientProofs.productDegreeTwist_line n d T
  have hzero : v ≫ hilbertTwistRestriction (coefficientIdealOfModuleMap v)
      (projectiveDegreeTwist n d) = 0 :=
    coefficientIdeal_unit_eq_zero v hK hline
  haveI : (Scheme.Modules.pushforward p).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_isRightAdjoint _
  change kernel.ι ψ ≫ adj.homEquiv _ _ w ≫ (Scheme.Modules.pushforward p).map
    (hilbertTwistRestriction (coefficientIdealOfModuleMap v) (projectiveDegreeTwist n d)) = 0
  rw [← adj.homEquiv_naturality_right, ← adj.homEquiv_naturality_left, ← Category.assoc]
  change adj.homEquiv _ _ (v ≫ hilbertTwistRestriction (coefficientIdealOfModuleMap v)
    (projectiveDegreeTwist n d)) = 0
  rw [hzero, Adjunction.homEquiv_unit, Functor.map_zero, Limits.comp_zero]

open Scheme.Modules in
/-- On the spectrum of a ring an epimorphism between free modules of the same finite rank is an
isomorphism: through `tilde` it is a surjective endomorphism of `A^r`. Source: Matsumura,
Commutative Ring Theory (CUP 1986), Theorem 2.4, citation not checked against the text; Mathlib's
`OrzechProperty.injective_of_surjective_endomorphism`. -/
theorem isIso_of_epi_free_affine {A : CommRingCat.{0}} {M N : (Spec A).Modules} {r : ℕ}
    (eM : M ≅ SheafOfModules.free (Fin r)) (eN : N ≅ SheafOfModules.free (Fin r))
    (φ : M ⟶ N) [Epi φ] : IsIso φ := by
  let Q : ModuleCat.{0} A := ModuleCat.of A (Fin r →₀ A)
  haveI : Module.Finite A Q := inferInstanceAs (Module.Finite A (Fin r →₀ A))
  let tQ : (tilde.functor A).obj Q ≅ SheafOfModules.free (Fin r) := tildeFinsupp (R := A) (Fin r)
  let e₁ : (tilde.functor A).obj Q ≅ M := tQ ≪≫ eM.symm
  let e₂ : (tilde.functor A).obj Q ≅ N := tQ ≪≫ eN.symm
  let ψ : (tilde.functor A).obj Q ⟶ (tilde.functor A).obj Q := e₁.hom ≫ φ ≫ e₂.inv
  let f : Q ⟶ Q := (tilde.fullyFaithfulFunctor (R := A)).preimage ψ
  have hf : (tilde.functor A).map f = ψ := (tilde.fullyFaithfulFunctor (R := A)).map_preimage _
  haveI : Epi ψ := by
    dsimp only [ψ]
    infer_instance
  haveI : (tilde.functor A).Faithful := (tilde.fullyFaithfulFunctor (R := A)).faithful
  haveI : Epi f := (tilde.functor A).epi_of_epi_map (by rw [hf]; infer_instance)
  have hs : Function.Surjective f.hom := (ModuleCat.epi_iff_surjective f).mp inferInstance
  have hi : Function.Injective f.hom :=
    OrzechProperty.injective_of_surjective_endomorphism f.hom hs
  haveI : Mono f := (ModuleCat.mono_iff_injective f).mpr hi
  haveI : IsIso f := isIso_of_mono_of_epi f
  haveI : IsIso ψ := by
    rw [← hf]
    infer_instance
  have hφ : φ = e₁.inv ≫ ψ ≫ e₂.hom := by
    simp only [ψ, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hφ]
  infer_instance

open Scheme.Modules in
/-- A trivialization of a module on an open `U` restricts to one on the spectrum of the ring of
sections of any affine open inside `U`.
Source: Stacks Project, Tag 01C5 (restriction of local trivializations). -/
noncomputable def pullbackFromSpecFreeIso {X : Scheme.{0}} {F : X.Modules} {r : ℕ}
    {U V : X.Opens} (hV : IsAffineOpen V) (hVU : V ≤ U)
    (e : F.restrict U.ι ≅ SheafOfModules.free (Fin r)) :
    (Scheme.Modules.pullback hV.fromSpec).obj F ≅ SheafOfModules.free (Fin r) :=
  let j' : Spec Γ(X, V) ⟶ U := hV.isoSpec.inv ≫ X.homOfLE hVU
  have hj : j' ≫ U.ι = hV.fromSpec := by
    change hV.isoSpec.inv ≫ X.homOfLE hVU ≫ U.ι = hV.fromSpec
    rw [Scheme.homOfLE_ι, ← hV.isoSpec_hom_fromSpec, Iso.inv_hom_id_assoc]
  (Scheme.Modules.pullbackCongr hj).symm.app F ≪≫
    (Scheme.Modules.pullbackComp j' U.ι).symm.app F ≪≫
    (Scheme.Modules.pullback j').mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app F).symm ≪≫
    (Scheme.Modules.pullback j').mapIso e ≪≫ f5_pullbackFreeIso j' (Fin r)

open Scheme.Modules in
theorem isIso_of_epi_of_locallyFreeOfRank_aux {X : Scheme.{0}} {F G : X.Modules} {r : ℕ}
    (φ : F ⟶ G) [Epi φ] (hF : f5_IsLocallyFreeOfRank r F) (hG : f5_IsLocallyFreeOfRank r G) :
    IsIso φ := by
  refine Scheme.Modules.Hom.isIso_of_forall_exists_isIso_pullback_map φ fun x => ?_
  obtain ⟨U₁, hx₁, ⟨e₁⟩⟩ := hF x
  obtain ⟨U₂, hx₂, ⟨e₂⟩⟩ := hG x
  have hx : x ∈ U₁ ⊓ U₂ := ⟨hx₁, hx₂⟩
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx (U₁ ⊓ U₂).isOpen
  let V : X.Opens := V
  have hVU : V ≤ U₁ ⊓ U₂ := hVU
  refine ⟨V, hxV, ?_⟩
  let eF := pullbackFromSpecFreeIso hV (hVU.trans inf_le_left) e₁
  let eG := pullbackFromSpecFreeIso hV (hVU.trans inf_le_right) e₂
  haveI : IsIso ((Scheme.Modules.pullback hV.fromSpec).map φ) := isIso_of_epi_free_affine eF eG _
  have hβ : Scheme.Modules.pullback V.ι ≅
      Scheme.Modules.pullback hV.fromSpec ⋙ Scheme.Modules.pullback hV.isoSpec.hom :=
    (pullbackCongr hV.isoSpec_hom_fromSpec).symm ≪≫ (pullbackComp hV.isoSpec.hom hV.fromSpec).symm
  exact (NatIso.isIso_map_iff hβ φ).mpr (by dsimp only [Functor.comp_map]; infer_instance)

theorem grassmannianHilbertLocus_quotientAgreement_aux (n : ℕ) (P : Polynomial ℚ) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ (T : Over (Spec ↧ℂ)) [IsAffine T.left] [IsLocallyNoetherian T.left]
      (g : T ⟶ projectiveDegreeGrassmannian n d ⌊P.eval (d : ℚ)⌋₊),
      IsFixedHilbertFamily (degreeProjectiveSpace n) T (projectiveDegreeTwist n) P
        ((grassmannianUniversalDegreeIdeal n d ⌊P.eval (d : ℚ)⌋₊).comap
          (productMap (degreeProjectiveSpace n) g)) →
      let p := pullback.snd (degreeProjectiveSpace n).hom T.hom
      f5sheaf_QuotIso (grassmannianLocusSectionQuotient g)
        (projectiveDegreeSectionComparison n d T ≫ (Scheme.Modules.pushforward p).map
          (hilbertTwistRestriction
            ((grassmannianUniversalDegreeIdeal n d ⌊P.eval (d : ℚ)⌋₊).comap
              (productMap (degreeProjectiveSpace n) g))
            (projectiveDegreeTwist n d))) := by
  obtain ⟨D, hD⟩ := flatProjectiveTwist_baseChange n P
  refine ⟨D, fun d hd T _ _ g hfam => ?_⟩
  intro p
  let k := ⌊P.eval (d : ℚ)⌋₊
  let N := projectiveDegreeRank n d
  let Gr := projectiveDegreeGrassmannian n d k
  let J := (grassmannianUniversalDegreeIdeal n d k).comap (productMap (degreeProjectiveSpace n) g)
  let S := (𝟙 Gr : Gr ⟶ Gr).left ≫ pullback.snd f5_complexStructure (f5_grassmannian k N).hom
  let ψ := f5sheaf_pb g.left (grassmannianLocusSectionQuotient (𝟙 Gr))
  let Q := projectiveDegreeSectionComparison n d T ≫ (Scheme.Modules.pushforward p).map
    (hilbertTwistRestriction J (projectiveDegreeTwist n d))
  obtain ⟨hepi, hfree, -⟩ := hD T J hfam d hd
  haveI : Epi ((Scheme.Modules.pushforward p).map
      (hilbertTwistRestriction J (projectiveDegreeTwist n d))) := hepi
  have hiso := projectiveDegreeSectionComparison_isIso n d T
  haveI : Epi Q := epi_comp _ _
  haveI : Epi (grassmannianLocusSectionQuotient (𝟙 Gr)) := by
    unfold grassmannianLocusSectionQuotient f5sheaf_pb
    infer_instance
  haveI : Epi ψ := by
    unfold ψ f5sheaf_pb
    infer_instance
  have hU : f5_IsLocallyFreeOfRank k ((Scheme.Modules.pullback g.left).obj
      ((Scheme.Modules.pullback S).obj (f5sheaf_univQ k N))) :=
    pullback_locallyFreeOfRank g.left (pullback_locallyFreeOfRank S f5sheaf_univQ_locallyFree)
  have hzero : kernel.ι ψ ≫ Q = 0 :=
    grassmannianLocus_evaluatedKernel_restriction_eq_zero_aux (𝟙 Gr) g
  let c := Abelian.epiIsCokernelOfKernel _ (kernelIsKernel ψ)
  let φ := c.desc (CokernelCofork.ofπ Q hzero)
  have hφ : ψ ≫ φ = Q := c.fac (CokernelCofork.ofπ Q hzero) WalkingParallelPair.one
  haveI : Epi φ := epi_of_epi_fac hφ
  haveI : IsIso φ := isIso_of_epi_of_locallyFreeOfRank_aux φ hU hfree
  exact (sectionQuotient_pb_id g).symm.trans ⟨asIso φ, hφ⟩

end GrassmannianHilbertLocusProofs

end HodgeLean.Foundations.Library.Hilbert
