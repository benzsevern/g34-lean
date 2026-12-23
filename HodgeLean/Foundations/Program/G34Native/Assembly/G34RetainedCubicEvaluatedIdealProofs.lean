module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicGrassmannianDefs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicMatrixStep
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.LocalMorphisms
import HodgeLean.Foundations.Library.Hilbert.GrassmannianDegreeQuotient
import all HodgeLean.Foundations.Algebraic.ConstantRankProofs
import all HodgeLean.Foundations.Library.Hilbert.GrassmannianDegreeQuotientProofs
import all HodgeLean.Foundations.Library.Hilbert.HilbertCohomologyInputsProofs
import all HodgeLean.Foundations.Library.Hilbert.ProjectiveDegreeSectionComparisonProofs
import HodgeLean.Foundations.Library.Hilbert.ProjectiveTwistSections
import all HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicGrassmannianProofs

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HodgeLean.Papers Opposite
open AlgebraicGeometry.Scheme.Modules
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus (coefficientSpec coefficientSpecMap)
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus (graphCubeFrameAt)

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "Forms[" n "," d "]" => homogeneousSubmodule (Fin (n + 1)) ℂ d

namespace G34RetainedCubicEvaluatedIdealProofs

private theorem quotient_of_top_kernels
    {S : Scheme.{0}} [Subsingleton S] {A B C : S.Modules} (f : A ⟶ B) [Epi f] (g : A ⟶ C)
    (hg : Function.Surjective (g.app ⊤))
    (h : ∀ x, f.app ⊤ x = 0 ↔ g.app ⊤ x = 0) : f5sheaf_QuotIso f g := by
  have top_of_mem {U : S.Opens} {x : S} (hx : x ∈ U) : U = ⊤ :=
    top_unique (fun y _ => Subsingleton.elim x y ▸ hx)
  have epi_top {M N : S.Modules} (m : M ⟶ N) (hm : Function.Surjective (m.app ⊤)) : Epi m := by
    apply (Hom.epi_iff_locallySurjective m).mpr
    intro U s x hx
    have hU := top_of_mem hx
    subst U
    exact ⟨⊤, le_rfl, hx, hm _⟩
  have kill {D E : S.Modules} (a : A ⟶ D) (a' : A ⟶ E)
      (haa' : ∀ x, a.app ⊤ x = 0 → a'.app ⊤ x = 0) : kernel.ι a ≫ a' = 0 := by
    apply Scheme.Modules.hom_ext
    intro U
    ext x
    by_cases hU : U = ⊤
    · subst U
      change a'.app ⊤ ((kernel.ι a).app ⊤ x) = 0
      exact haa' _ (congrArg (fun m : kernel a ⟶ D => m.app ⊤ x) (kernel.condition a))
    · have hbot : U = ⊥ := TopologicalSpace.Opens.ext
        (Set.eq_empty_of_forall_notMem (fun _ hx => hU (top_of_mem hx)))
      let T : TopCat.Sheaf AddCommGrpCat S := ⟨E.presheaf, E.isSheaf⟩
      have hT := T.isTerminalOfEqEmpty hbot
      have hz : (𝟙 (E.presheaf.obj (op U)) : _ ⟶ _) = 0 := hT.hom_ext _ _
      have zero (y : Γ(E, U)) : y = 0 := by
        simpa using congrArg (fun m : E.presheaf.obj (op U) ⟶ _ => m.hom y) hz
      exact (zero _).trans (zero _).symm
  let := epi_top g hg
  exact f5sheaf_QuotIso.of_kernel f g (kill f g fun x => (h x).mp) (kill g f fun x => (h x).mpr)

open ProjectiveDegreeSectionComparisonProofs (sectionComparison₀) in
set_option maxHeartbeats 400000 in
private theorem matrix_compares_to_restriction
    {b : wtr_Domain 4} {d k s : ℕ} (w : (graphCubeFrameAt b).domain)
    (order : Fin k ⊕ Fin s ≃ RetainedCubicMonomial (graphCubeFrameAt b).n d) (B : Fin s → Fin k → ℂ)
    (hs : Function.Surjective (retainedCubicRestriction w d))
    (hker : (retainedDegreeProjection order B).ker = (retainedCubicRestriction w d).ker) :
    let N := (graphCubeFrameAt b).n
    let p := (degreeProjectiveSpace N).hom
    let q := (pullbackPushforwardAdjunction (retainedCubicImmersion w).ker.subschemeι).unit.app
      (projectiveDegreeTwist N d)
    f5sheaf_QuotIso (f5sheaf_matHom (retainedDegreeQuotientMatrix order B))
      (sectionComparison₀ p (projectiveDegreeEvaluation N d) ≫ (pushforward p).map q) := by
  classical
  intro N p q
  let k₀ := projectiveDegreeRank N d
  let mat := retainedDegreeQuotientMatrix order B
  let R := Spec ↧ℂ
  let ρ := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.symm
  let c := degreeCoordinates N d
  let coord (l : ℕ) := Equiv.piCongrRight fun _ : Fin l => ρ.toEquiv
  let u := c.toEquiv.trans ((coord k₀).trans
    (ProjectiveDegreeSectionComparisonProofs.freeTopEquiv R k₀).symm.toEquiv)
  let v := (coord k).trans (ConstantRank.freeTopEquiv R k).symm.toEquiv
  let L := retainedDegreeProjection order B
  let f := f5sheaf_matHom mat
  let g := sectionComparison₀ p (projectiveDegreeEvaluation N d) ≫ (pushforward p).map q
  have hf (a : Forms[N,d]) : f.app ⊤ (u a) = v (L a) := by
    apply (ConstantRank.freeTopEquiv R k).injective
    change (ConstantRank.freeTopEquiv R k)
      (((ConstantRank.topSections R).map f).hom
        ((ConstantRank.freeTopEquiv R k₀).symm (fun j => ρ (c a j)))) = _
    refine (LinearMap.congr_fun (ConstantRank.freeTopEquiv_matHom mat) (fun j => ρ (c a j))).symm.trans ?_
    have hmul : mat.mulVec (fun j => ρ (c a j)) = fun l => ρ (L a l) :=
      G34RetainedCubicMatrixStep.retainedDegreeQuotientMatrix_mulVec order B a
    exact (Matrix.mulVecLin_apply mat _).trans (hmul.trans
      ((ConstantRank.freeTopEquiv R k).apply_symm_apply _).symm)
  have hg (a : Forms[N,d]) : g.app ⊤ (u a) = retainedCubicRestriction w d a := by
    have h := ProjectiveDegreeSectionComparisonProofs.point_top_formula N d (c a)
    rw [c.symm_apply_apply] at h
    change q.app ⊤ ((sectionComparison₀ p (projectiveDegreeEvaluation N d)).app ⊤ (u a)) = _
    exact congrArg (fun t => q.app ⊤ t) h
  have hv0 : v 0 = 0 := by
    change (ConstantRank.freeTopEquiv R k).symm (fun j => ρ ((0 : Fin k → ℂ) j)) = _
    exact (congrArg (ConstantRank.freeTopEquiv R k).symm (funext fun j => ρ.map_zero)).trans
      (map_zero (ConstantRank.freeTopEquiv R k).symm)
  let : Subsingleton (coefficientSpec ℂ).left := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  let : Epi f := G34RetainedCubicGrassmannianProofs.splitDegreeMatrix order B
  refine quotient_of_top_kernels (S := (coefficientSpec ℂ).left) f g ?_ ?_
  · intro x
    obtain ⟨a, ha⟩ := hs x
    exact ⟨u a, (hg a).trans ha⟩
  · intro x
    obtain ⟨a, rfl⟩ := u.surjective x
    calc
      f.app ⊤ (u a) = 0 ↔ v (L a) = v 0 :=
        Iff.of_eq (congrArg₂ (fun x y => x = y) (hf a) hv0.symm)
      _ ↔ L a = 0 := v.injective.eq_iff
      _ ↔ a ∈ L.ker := LinearMap.mem_ker.symm
      _ ↔ a ∈ (retainedCubicRestriction w d).ker := by rw [hker]
      _ ↔ retainedCubicRestriction w d a = 0 := LinearMap.mem_ker
      _ ↔ g.app ⊤ (u a) = 0 :=
        Iff.of_eq (congrArg (fun x => x = 0) (hg a).symm)

open GrassmannianDegreeQuotientProofs in
private theorem evaluated_comap_of_absolute_quotient {N d k : ℕ}
    (x : coefficientSpec ℂ ⟶ projectiveDegreeGrassmannian N d k)
    (J : (degreeProjectiveSpace N).left.IdealSheafData)
    (hgen : Epi ((pullbackPushforwardAdjunction (degreeProjectiveSpace N).hom).counit.app
      (kernel ((pullbackPushforwardAdjunction J.subschemeι).unit.app (projectiveDegreeTwist N d)))))
    (hquot : f5sheaf_QuotIso (grassmannianLocusSectionQuotient x)
      (ProjectiveDegreeSectionComparisonProofs.sectionComparison₀ (degreeProjectiveSpace N).hom
        (projectiveDegreeEvaluation N d) ≫
          (pushforward (degreeProjectiveSpace N).hom).map
            ((pullbackPushforwardAdjunction J.subschemeι).unit.app (projectiveDegreeTwist N d)))) :
    grassmannianLocusDegreeIdeal x =
      J.comap (pullback.fst (degreeProjectiveSpace N).hom (coefficientSpec ℂ).hom) := by
  let X := degreeProjectiveSpace N
  let D := Fin (projectiveDegreeRank N d)
  let M := projectiveDegreeTwist N d
  let a := projectiveDegreeEvaluation N d
  let π := X.hom
  let P := Scheme.Modules.pullback π
  let u := grassmannianLocusSectionQuotient x
  let Q := (Scheme.Modules.pushforward J.subschemeι).obj ((Scheme.Modules.pullback J.subschemeι).obj M)
  let q : M ⟶ Q := (pullbackPushforwardAdjunction J.subschemeι).unit.app M
  let v := P.map (kernel.ι u) ≫ (f5sheaf_pullbackFreeIso π D).hom ≫ a
  obtain ⟨e, he⟩ := evaluatedKernelTransport π ((f5sheaf_pullbackFreeIso π D).hom ≫ a) u q
    (ProjectiveDegreeSectionComparisonProofs.point_isIso N d) hquot
  let : QuasiCompact π := inferInstanceAs (QuasiCompact (ProjSpace.π ℂ N))
  let : QuasiSeparated π := inferInstanceAs (QuasiSeparated (ProjSpace.π ℂ N))
  have invM : M.IsInvertible := HilbertCohomologyInputsProofs.isInvertible_tensorPow
    (ProjSpace.isInvertible_twistingSheaf ℂ N) d
  let : M.IsQuasicoherent :=
    HodgeLean.Foundations.Curves.Picard.LineBundles.Line.isQuasicoherent
      (HilbertCohomologyInputsProofs.lineOfInvertible invM)
  let := pullbackQuasicoherent J.subschemeι M
  let : Q.IsQuasicoherent :=
    isQuasicoherent_affinePushforward J.subschemeι ((Scheme.Modules.pullback J.subschemeι).obj M)
  let : ((Scheme.Modules.pushforward π).obj Q).IsQuasicoherent :=
    pushforward_isQuasicoherent_of_qcqs π Q
  let : ((Scheme.Modules.pushforward π).obj M).IsQuasicoherent :=
    pushforward_isQuasicoherent_of_qcqs π M
  let := isQuasicoherent_kernel ((Scheme.Modules.pushforward π).map q)
  have hK := pullbackQuasicoherent π (kernel ((Scheme.Modules.pushforward π).map q))
  have hKu := (SheafOfModules.isQuasicoherent X.left.ringCatSheaf).prop_of_iso (P.mapIso e).symm hK
  have hM : f5_IsLocallyFreeOfRank 1 M := by
    intro y
    obtain ⟨U, hy, ⟨ξ⟩⟩ := invM.exists_trivialization y
    exact ⟨U, hy, ⟨(restrictFunctorIsoPullback U.ι).app M ≪≫ ξ ≪≫
      (coproductUniqueIso (fun _ : Fin 1 => SheafOfModules.unit U.toScheme.ringCatSheaf)).symm⟩⟩
  have habs : coefficientIdealOfModuleMap v = J := by
    calc
      _ = coefficientIdealOfModuleMap ((P.mapIso e).hom ≫
          P.map (kernel.ι ((pushforward π).map q)) ≫ (pullbackPushforwardAdjunction π).counit.app M) :=
        congrArg coefficientIdealOfModuleMap he
      _ = hilbertIdealOfSectionQuotient π ((pushforward π).map q) :=
        coefficientIdeal_precomposeIso (P.mapIso e) _
      _ = _ := hilbertIdealOfSectionQuotient_recover π J M hM hK hgen
  let T := coefficientSpec ℂ
  let r := pullback.fst π T.hom
  let p := pullback.snd π T.hom
  let F := Scheme.Modules.pullback r
  have hbase : T.hom = 𝟙 (Spec ↧ℂ) := by
    change Spec.map (𝟙 (CommRingCat.of ℂ)) = _
    rw [Spec.map_id]
  have hp : r ≫ π = p :=
    pullback.condition.trans ((congrArg (p ≫ ·) hbase).trans (Category.comp_id p))
  let C := pullbackComp r π ≪≫ pullbackCongr hp
  have hfree : C.hom.app (f5sheaf_free _ D) ≫ (f5sheaf_pullbackFreeIso p D).hom =
      F.map (f5sheaf_pullbackFreeIso π D).hom ≫ (f5sheaf_pullbackFreeIso r D).hom := by
    simp only [C, Iso.trans_hom, NatTrans.comp_app, Category.assoc]
    rw [pullbackCongr_free hp D, f5sheaf_pullbackComp_free]
  have hnat := C.hom.naturality (kernel.ι u)
  change F.map (P.map (kernel.ι u)) ≫ C.hom.app _ =
    C.hom.app _ ≫ (Scheme.Modules.pullback p).map (kernel.ι u) at hnat
  have hmap : F.map v =
      (C.app (kernel u)).hom ≫ (Scheme.Modules.pullback p).map (kernel.ι u) ≫
        (f5sheaf_pullbackFreeIso p D).hom ≫ f5sheaf_pb r a := by
    simp only [v, Functor.map_comp, f5sheaf_pb]
    change _ = C.hom.app (kernel u) ≫ (Scheme.Modules.pullback p).map (kernel.ι u) ≫ _
    rw [← reassoc_of% hnat, reassoc_of% hfree, Iso.hom_inv_id_assoc]
  rw [← habs, coefficientIdealOfModuleMap_comap r v hKu hM, hmap,
    coefficientIdeal_precomposeIso (C.app (kernel u))]
  rfl

theorem retainedCubic_evaluatedIdeal_aux
    {b : wtr_Domain 4} {d k s : ℕ} (W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain)
    {R₀ : Type} [CommRing R₀] [Algebra ℂ R₀] (q₀ : W₀ → R₀ →ₐ[ℂ] ℂ)
    (i : coefficientSpec R₀ ⟶ projectiveDegreeGrassmannian (graphCubeFrameAt b).n d k)
    (order : Fin k ⊕ Fin s ≃ RetainedCubicMonomial (graphCubeFrameAt b).n d)
    (B : Fin s → Fin k → R₀)
    (hquot : ∀ w : W₀,
      f5sheaf_QuotIso (grassmannianLocusSectionQuotient (coefficientSpecMap (q₀ w) ≫ i))
        (f5sheaf_matHom (retainedDegreeQuotientMatrix order (fun j l ↦ q₀ w (B j l)))) ∧
      (retainedDegreeProjection order (fun j l ↦ q₀ w (B j l))).ker =
        (retainedCubicRestriction w.val d).ker)
    (hs : ∀ w : W₀, Function.Surjective (retainedCubicRestriction w.val d))
    (hgen : ∀ w : W₀, Epi ((pullbackPushforwardAdjunction (degreeProjectiveSpace (graphCubeFrameAt b).n).hom).counit.app
      (kernel ((pullbackPushforwardAdjunction (retainedCubicImmersion w.val).ker.subschemeι).unit.app
        (projectiveDegreeTwist (graphCubeFrameAt b).n d)))))
    (hpoly : ∀ w : W₀, HasGeometricHilbertPolynomial
      (degreeProjectiveSpace (graphCubeFrameAt b).n) (coefficientSpec ℂ)
      (projectiveDegreeTwist (graphCubeFrameAt b).n) retainedCubicPolynomial (retainedCubicIdeal w.val)) :
    (∀ w : W₀, grassmannianLocusDegreeIdeal (coefficientSpecMap (q₀ w) ≫ i) = retainedCubicIdeal w.val) ∧
    ∀ w : W₀, HasGeometricHilbertPolynomial
      (degreeProjectiveSpace (graphCubeFrameAt b).n) (coefficientSpec ℂ)
      (projectiveDegreeTwist (graphCubeFrameAt b).n) retainedCubicPolynomial
      (grassmannianLocusDegreeIdeal (coefficientSpecMap (q₀ w) ≫ i)) := by
  have he (w : W₀) : grassmannianLocusDegreeIdeal (coefficientSpecMap (q₀ w) ≫ i) =
      retainedCubicIdeal w.val :=
    evaluated_comap_of_absolute_quotient _ _ (hgen w) ((hquot w).1.trans
      (matrix_compares_to_restriction w.val order (fun j l => q₀ w (B j l)) (hs w) (hquot w).2))
  exact ⟨he, fun w => (he w).symm ▸ hpoly w⟩

#print axioms retainedCubic_evaluatedIdeal_aux

end G34RetainedCubicEvaluatedIdealProofs

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
