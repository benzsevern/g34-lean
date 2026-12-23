module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFibrePolynomialDefs

import HodgeLean.Foundations.Library.Hilbert.PolynomialValues
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFieldTransfer
import HodgeLean.Foundations.Library.Hilbert.HilbertCohomologyInputs
import HodgeLean.Foundations.Library.BaseChange.LineCoherence
import HodgeLean.Foundations.Library.BaseChange.ProjectiveCoherentFiniteness
import HodgeLean.Foundations.Library.BaseChange.ProjectivePullbackSnd
import HodgeLean.Foundations.Program.G32Native.PolynomialProjProjective
import HodgeLean.Foundations.Program.SchoenSelectedGeometryProjectiveSubscheme
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFibreEuler
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFibreEulerValues
import HodgeLean.Foundations.Library.BaseChange.FibreEulerConstancy

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert.ProjectiveFibrePolynomialProofs

theorem projectiveFibrePolynomial_locallyConstant_aux (n : ℕ) (S : Over (Spec ↧ℂ)) [IsLocallyNoetherian S.left]
    (I : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (hflat : Flat (I.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom)) :
    ∃ Q : S.left → Polynomial ℚ, IsLocallyConstant Q ∧
      ∀ x, x ∈ residueFibrePolynomialLocus n I (Q x) :=
  by
    have hfield := fun x : S.left => projectiveFibreEuler_fieldPolynomial
      HodgeLean.Foundations.Library.BaseChange.FibreEulerConstancy.closedImmersionEulerPolynomial
      n I (S.left.residueField x)
      (Over.homMk (S.left.fromSpecResidueField x) rfl :
        Over.mk (S.left.fromSpecResidueField x ≫ S.hom) ⟶ S)
    choose Q hdeg hval hmatch using hfield
    have hchart := fun d : Fin (n + 1) => projectiveFibreEuler_locallyConstant
      HodgeLean.Foundations.Library.BaseChange.FibreEulerConstancy.projectiveFibreEulerOnSpec
      n d.val S I hflat
    choose χ hχ hχval using hchart
    refine ⟨Q, HodgeLean.Foundations.Library.BaseChange.FibreEulerConstancy.locallyConstantOfBoundedEvaluations
      Q n hdeg fun d => ?_, hmatch⟩
    have heq : (fun x => (Q x).eval (d.val : ℚ)) = fun x => ((χ d x : ℤ) : ℚ) := by
      funext x
      obtain ⟨c, hc, hcval⟩ := hval x d.val
      rw [← hc]
      exact congrArg (fun z : ℤ => (z : ℚ))
        (ProjectiveFibreEulerValues.projectiveFibreEulerValue_unique n I _ _ d.val hcval (hχval d x))
    rw [heq]
    exact (hχ d).comp _

#print axioms projectiveFibrePolynomial_locallyConstant_aux

theorem projectiveFibrePolynomial_isClopen_aux (n : ℕ) (S : Over (Spec ↧ℂ)) [IsLocallyNoetherian S.left]
    (I : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (hflat : Flat (I.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom))
    (P : Polynomial ℚ) : IsClopen (residueFibrePolynomialLocus n I P) :=
  by
    obtain ⟨Q, hQ, hmem⟩ := projectiveFibrePolynomial_locallyConstant_aux n S I hflat
    have hlocus : residueFibrePolynomialLocus n I P = {x | Q x = P} := by
      ext x
      change x ∈ residueFibrePolynomialLocus n I P ↔ Q x = P
      constructor
      · intro hx
        obtain ⟨a, ha⟩ := hmem x
        obtain ⟨b, hb⟩ := hx
        apply polynomial_eq_of_eventual_nat_eval_eq (Q x) P (max a b)
        intro d hd
        exact (ha d ((le_max_left a b).trans hd)).2.symm.trans
          (hb d ((le_max_right a b).trans hd)).2
      · intro hx
        exact hx ▸ hmem x
    rw [hlocus]
    exact hQ.isClopen_fiber P

#print axioms projectiveFibrePolynomial_isClopen_aux

open Scheme.Modules in
private theorem finite_pushed_sections {K : Type} [Field K] {Z : Scheme}
    (p : Z ⟶ Spec (.of K)) [IsProjective p]
    (M : Z.Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    Module.Finite Γ(Spec (.of K), ⊤) Γ((pushforward p).obj M, ⊤) := by
  let ρ := Scheme.ΓSpecIso (.of K)
  let e : sectionModuleOverBase p M ⊤ →ₛₗ[ρ.inv.hom] Γ((pushforward p).obj M, ⊤) :=
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by
        have hApp : p.appLE ⊤ ⊤ le_top = p.app ⊤ := Scheme.Hom.appLE_eq_app p
        have hScalar : (p.appLE ⊤ ⊤ le_top).hom (ρ.inv r) =
            (p.app ⊤).hom (ρ.inv r) :=
          congrArg (fun f : Γ(Spec (.of K), ⊤) ⟶ Γ(Z, ⊤) => f.hom (ρ.inv r)) hApp
        exact congrArg (fun a : Γ(Z, ⊤) => a • (show Γ(M, ⊤) from x)) hScalar }
  letI := projective_finite_globalSections p M
  exact Module.Finite.of_surjective e (fun x => ⟨x, rfl⟩)

open Scheme.Modules HodgeLean.Foundations.Curves.Picard.LineBundles in
private theorem degreeTwist_line (n d : ℕ) {Z : Scheme}
    (j : Z ⟶ (degreeProjectiveSpace n).left) :
    ∃ L : Line Z, L.module = ((Scheme.Modules.pullback j).obj (projectiveDegreeTwist n d)) := by
  let M := (Scheme.Modules.pullback j).obj (projectiveDegreeTwist n d)
  have hM : M.IsInvertible :=
    (HilbertCohomologyInputsProofs.isInvertible_tensorPow
      (ProjSpace.isInvertible_twistingSheaf ℂ n) d).pullback j
  exact ⟨{ module := M
           trivial := fun x => by
             obtain ⟨U, hx, ⟨e⟩⟩ := hM.exists_trivialization x
             exact ⟨U, hx, ⟨(restrictFunctorIsoPullback U.ι).app M ≪≫ e⟩⟩ }, rfl⟩

open Scheme.Modules in
set_option maxHeartbeats 400000 in
theorem projectiveFibrePolynomial_mem_iff_aux (n : ℕ) (S : Over (Spec ↧ℂ))
    (I : (Product (degreeProjectiveSpace n) S).IdealSheafData) (P : Polynomial ℚ)
    (K : Type) [Field K] [IsAlgClosed K] {s : Spec (CommRingCat.of K) ⟶ Spec ↧ℂ}
    (t : Over.mk s ⟶ S) :
    t.left (IsLocalRing.closedPoint K) ∈ residueFibrePolynomialLocus n I P ↔
      projectiveFibreSectionsMatch n I K t P :=
  by
    let X := degreeProjectiveSpace n
    let x : S.left := t.left (IsLocalRing.closedPoint K)
    let R := S.left.residueField x
    let r := S.left.fromSpecResidueField x
    let v := Scheme.descResidueField (Scheme.stalkClosedPointTo t.left)
    letI : Algebra R K := v.hom.toAlgebra
    let k := Spec.map v
    have hkr : k ≫ r = t.left :=
      Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K S.left t.left
    let B := Over.mk (r ≫ S.hom)
    let u : B ⟶ S := Over.homMk r rfl
    let w : Over.mk s ⟶ B := Over.homMk k (by
      change k ≫ (r ≫ S.hom) = s
      rw [← Category.assoc, hkr]
      exact t.w)
    have hwu : w ≫ u = t := Over.OverMorphism.ext hkr
    let J := I.comap (productMap X u)
    have hcomp : J.comap (productMap X w) = I.comap (productMap X t) := by
      rw [← HodgeLean.Foundations.Curves.Picard.Families.ideal_pullback_comp, hwu]
    let J' := J.comap (productMap X w)
    let p := J.subschemeι ≫ pullback.snd X.hom B.hom
    let p' := J'.subschemeι ≫ pullback.snd X.hom s
    let j := J.subschemeι ≫ pullback.fst X.hom B.hom
    let j' := J'.subschemeι ≫ pullback.fst X.hom s
    let a := productMap X w
    let h := (J.comapIso a).hom ≫ pullback.snd a J.subschemeι
    have H : IsPullback h p' p (Spec.map (CommRingCat.ofHom (algebraMap R K))) :=
      HodgeLean.Foundations.Curves.Picard.Families.ideal_parameter_square X w J
    have hj : h ≫ j = j' := by
      have hι : h ≫ J.subschemeι = J'.subschemeι ≫ a := by
        change ((J.comapIso a).hom ≫ pullback.snd a J.subschemeι) ≫ J.subschemeι = _
        rw [Category.assoc, ← pullback.condition, ← Category.assoc, J.comapIso_hom_fst]
      have hf : a ≫ pullback.fst X.hom B.hom = pullback.fst X.hom s := by
        change productMap X w ≫ pullback.fst X.hom B.hom = _
        change productMap X w ≫ pullback.fst X.hom B.hom =
          pullback.fst X.hom (Over.mk s).hom
        simp only [productMap, pullback.map, pullback.lift_fst, Category.comp_id]
      change h ≫ J.subschemeι ≫ pullback.fst X.hom B.hom = _
      rw [← Category.assoc, hι, Category.assoc, hf]
    letI : IsProjective X.hom :=
      HodgeLean.Foundations.Program.g32l4_polynomialProj_isProjective ℂ n
    letI : IsProjective (pullback.snd X.hom B.hom) :=
      HodgeLean.Foundations.Library.BaseChange.projective_pullback_snd _ _
    letI : IsProjective (pullback.snd X.hom s) :=
      HodgeLean.Foundations.Library.BaseChange.projective_pullback_snd _ _
    letI : IsProjective p :=
      HodgeLean.Foundations.Program.s0_projective_comp_closedImmersion J.subschemeι _
    letI : IsProjective p' :=
      HodgeLean.Foundations.Program.s0_projective_comp_closedImmersion J'.subschemeι _
    letI : IsProper p := IsProjective.isProper
    have compare (d : ℕ) :
        let M := (Scheme.Modules.pullback j).obj (projectiveDegreeTwist n d)
        let N := (Scheme.Modules.pullback j').obj (projectiveDegreeTwist n d)
        Module.Finite Γ(Spec (.of R), ⊤) Γ((pushforward p).obj M, ⊤) ∧
        Module.Finite Γ(Spec (.of K), ⊤) Γ((pushforward p').obj N, ⊤) ∧
        Module.finrank Γ(Spec (.of R), ⊤) Γ((pushforward p).obj M, ⊤) =
          Module.finrank Γ(Spec (.of K), ⊤) Γ((pushforward p').obj N, ⊤) := by
      let M := (Scheme.Modules.pullback j).obj (projectiveDegreeTwist n d)
      let N := (Scheme.Modules.pullback j').obj (projectiveDegreeTwist n d)
      obtain ⟨L, hL⟩ := degreeTwist_line n d j
      obtain ⟨L', hL'⟩ := degreeTwist_line n d j'
      haveI : M.IsQuasicoherent := by
        dsimp only [M]
        rw [← hL]
        exact L.isQuasicoherent
      haveI : M.IsFiniteType := by
        dsimp only [M]
        rw [← hL]
        exact L.isFiniteType
      haveI : N.IsQuasicoherent := by
        dsimp only [N]
        rw [← hL']
        exact L'.isQuasicoherent
      haveI : N.IsFiniteType := by
        dsimp only [N]
        rw [← hL']
        exact L'.isFiniteType
      let e : (Scheme.Modules.pullback h).obj M ≅ N :=
        (pullbackComp h j).app (projectiveDegreeTwist n d) ≪≫
          (pullbackCongr hj).app (projectiveDegreeTwist n d)
      exact ⟨finite_pushed_sections (K := R) p M, finite_pushed_sections (K := K) p' N,
        globalSectionRank_fieldExtension (K := R) (L := K) p p' h H M N e⟩
    change projectiveFibreSectionsMatch n I R u P ↔ projectiveFibreSectionsMatch n I K t P
    let geometricTest (A : (Product X (Over.mk s)).IdealSheafData) : Prop :=
      let q := A.subschemeι ≫ pullback.snd X.hom s
      let i := A.subschemeι ≫ pullback.fst X.hom s
      ∃ D : ℕ, ∀ d ≥ D,
        let F := (pushforward q).obj ((Scheme.Modules.pullback i).obj (projectiveDegreeTwist n d))
        Module.Finite Γ(Spec (.of K), ⊤) Γ(F, ⊤) ∧
          (Module.finrank Γ(Spec (.of K), ⊤) Γ(F, ⊤) : ℚ) = P.eval (d : ℚ)
    change projectiveFibreSectionsMatch n I R u P ↔ geometricTest (I.comap (productMap X t))
    rw [← hcomp]
    change projectiveFibreSectionsMatch n I R u P ↔ geometricTest J'
    unfold projectiveFibreSectionsMatch geometricTest
    constructor
    · rintro ⟨D, hD⟩
      exact ⟨D, fun d hd => ⟨(compare d).2.1,
        (congrArg (fun m : ℕ => (m : ℚ)) (compare d).2.2).symm.trans (hD d hd).2⟩⟩
    · rintro ⟨D, hD⟩
      exact ⟨D, fun d hd => ⟨(compare d).1,
        (congrArg (fun m : ℕ => (m : ℚ)) (compare d).2.2).trans (hD d hd).2⟩⟩

#print axioms projectiveFibrePolynomial_mem_iff_aux

end HodgeLean.Foundations.Library.Hilbert.ProjectiveFibrePolynomialProofs
