module

public import HodgeLean.Foundations.Library.Hilbert.ComplexFieldRegularity
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.Cover

import HodgeLean.Foundations.Library.Hilbert.QuotientHilbertCech
import HodgeLean.Foundations.Library.Hilbert.LocalEquations
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.LocalMorphisms
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Submodules.KernelSubmodule
import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheafCechComparison
import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Sheaves.OModulePresheafHom
import all HodgeLean.Foundations.Library.Hilbert.QuotientTwistComparisonProofs

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ProjSpaceCech Opposite
open AlgebraicGeometry.Scheme.Modules

namespace HodgeLean.Foundations.Library.Hilbert.ComplexFieldKernelCechProofs

open AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace.ClosedImmCech
  (Dι mkQHom quotSecEquiv idxEquiv altImg_nonempty altOpen_eq)

local notation "chartKernel" =>
  AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace.ClosedImmCech.J

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem idealSection_range_eq_quotientKernel {n : ℕ} {I : SaturatedIdeal n}
    {J : (degreeProjectiveSpace n).left.IdealSheafData} (hIJ : ComplexProjPresents I J)
    (d : ℕ)
    (S : Finset (Fin (n + 1))) :
    LinearMap.range (GradedModule.Hom.secMap ((idealCechInclusion n I.ideal).shift (d : ℤ)) S) =
      LinearMap.ker (GradedModule.Hom.secMap ((mkQHom J.subschemeι).shift (d : ℤ)) S) := by
  let B := GradedModule.free ℂ n
  let g := mkQHom J.subschemeι
  have mem_chartKernel {k : ℕ} (p : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ k) :
      p.val ∈ I.ideal ↔ p.val ∈ chartKernel J.subschemeι := by
    change p ∈ equationSpace n I.ideal k ↔
      p ∈ (chartKernel J.subschemeι).comap (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ k).subtype
    rw [equationSpace_eq_closedImmersionKernel hIJ k]
  have homogeneousNumerator (a : GradedModule.Frac (B.shift (d : ℤ)) S) :
      a.num ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ ((∑ j, a.denExp j) + d) := by
    have h := a.hnum
    change a.num ∈ GradedModule.freeGrade ℂ n ((∑ j, (a.denExp j : ℤ)) + (d : ℤ)) at h
    rw [← Nat.cast_sum, ← Nat.cast_add,
      GradedModule.freeGrade_of_nonneg ℂ n (Int.natCast_nonneg _), Int.toNat_natCast] at h
    exact h
  ext z
  induction z using Quotient.inductionOn with
  | _ x =>
    constructor
    · rintro ⟨⟨y⟩, h⟩
      rw [← h, LinearMap.mem_ker]
      change GradedModule.sec.mk ((Dι J.subschemeι).shift (d : ℤ)) S
        ⟨y.denExp, y.hden, g.toLinearMap y.num, (g.shift (d : ℤ)).mem_grade _ _ y.hnum.1⟩ = 0
      have hz : g.toLinearMap y.num = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr
          ((mem_chartKernel ⟨y.num, homogeneousNumerator ⟨y.denExp, y.hden, y.num, y.hnum.1⟩⟩).mp y.hnum.2)
      apply (GradedModule.sec_mk_eq _ S).mpr
      refine ⟨0, fun _ _ => rfl, ?_⟩
      change GradedModule.monMul (Dι J.subschemeι) (0 + 0) (g.toLinearMap y.num) =
        GradedModule.monMul (Dι J.subschemeι) (0 + y.denExp) 0
      rw [hz, map_zero, map_zero]
    · intro h
      have hzero := LinearMap.mem_ker.mp h
      change GradedModule.sec.mk ((Dι J.subschemeι).shift (d : ℤ)) S
        ⟨x.denExp, x.hden, g.toLinearMap x.num, (g.shift (d : ℤ)).mem_grade _ _ x.hnum⟩ = 0 at hzero
      obtain ⟨c, hc, heq⟩ := (GradedModule.sec_mk_eq _ S).mp hzero
      change GradedModule.monMul (Dι J.subschemeι) (c + 0) (g.toLinearMap x.num) =
        GradedModule.monMul (Dι J.subschemeι) (c + x.denExp) 0 at heq
      rw [add_zero, map_zero] at heq
      have hm := GradedModule.monMul_mem_grade (B.shift (d : ℤ)) c _ x.num x.hnum
      let y : GradedModule.Frac (B.shift (d : ℤ)) S :=
        ⟨x.denExp + c, GradedModule.Frac.supp_add S x.hden hc,
          GradedModule.monMul B c x.num, by
            change GradedModule.monMul B c x.num ∈ B.grade
              ((∑ j, (((x.denExp + c) j : ℕ) : ℤ)) + (d : ℤ))
            change GradedModule.monMul B c x.num ∈ B.grade
              (((∑ j, (x.denExp j : ℤ)) + ∑ j, (c j : ℤ)) + (d : ℤ)) at hm
            simpa only [Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib] using hm⟩
      have hy : y.num ∈ I.ideal :=
        (mem_chartKernel ⟨y.num, homogeneousNumerator y⟩).mpr
          ((Submodule.Quotient.mk_eq_zero _).mp
            ((GradedModule.Hom.map_monMul g c x.num).trans heq))
      let z : GradedModule.Frac ((idealCechModule n I.ideal).shift (d : ℤ)) S :=
        ⟨y.denExp, y.hden, y.num, ⟨y.hnum, hy⟩⟩
      refine ⟨GradedModule.sec.mk _ S z, (GradedModule.sec_mk_eq _ S).mpr ?_⟩
      refine ⟨0, fun _ _ => rfl, ?_⟩
      change GradedModule.monMul B (0 + x.denExp) (GradedModule.monMul B c x.num) =
        GradedModule.monMul B (0 + (x.denExp + c)) x.num
      simpa only [zero_add] using (GradedModule.monMul_add_apply B x.denExp c x.num).symm

private def equivOfEqualRange {A B C : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [Module ℂ A] [Module ℂ B] [Module ℂ C]
    (f : A →ₗ[ℂ] C) (g : B →ₗ[ℂ] C)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (h : LinearMap.range f = LinearMap.range g) : A ≃ₗ[ℂ] B :=
  (LinearEquiv.ofInjective f hf).trans
    ((LinearEquiv.ofEq _ _ h).trans (LinearEquiv.ofInjective g hg).symm)

private theorem equivOfEqualRange_apply {A B C : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [Module ℂ A] [Module ℂ B] [Module ℂ C]
    (f : A →ₗ[ℂ] C) (g : B →ₗ[ℂ] C)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (h : LinearMap.range f = LinearMap.range g) (x : A) :
    g (equivOfEqualRange f g hf hg h x) = f x :=
  congrArg Subtype.val ((LinearEquiv.ofInjective g hg).apply_symm_apply
    ((LinearEquiv.ofEq _ _ h) (LinearEquiv.ofInjective f hf x)))

private theorem kernelSection_image {n : ℕ}
    {M N : (degreeProjectiveSpace n).left.Modules} (q : M ⟶ N)
    (U : (degreeProjectiveSpace n).left.Opens) :
    let p := (degreeProjectiveSpace n).hom
    LinearMap.range ((toOModulePresheafHom p (kernel.ι q)).app U) =
      LinearMap.ker ((toOModulePresheafHom p q).app U) := by
  dsimp only
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    apply LinearMap.mem_ker.mpr
    change q.app U ((kernel.ι q).app U y) = 0
    change (((kernel.ι q).app U) ≫ q.app U) y = 0
    rw [← Hom.comp_app, kernel.condition, Hom.zero_app]
    rfl
  · intro hx
    let e := SheafOfModules.kernelSubmoduleIso q
    let y : Γ((SheafOfModules.kernelSubmodule q).toSheafOfModules, U) := ⟨x, hx⟩
    let a := Hom.app (X := (degreeProjectiveSpace n).left) e.hom U
    refine ⟨a y, ?_⟩
    have h := congrArg
      (fun φ : (SheafOfModules.kernelSubmodule q).toSheafOfModules ⟶ M =>
        Hom.app (X := (degreeProjectiveSpace n).left) φ U y)
      (SheafOfModules.kernelSubmoduleIso_hom_ι q)
    have happ := Hom.comp_app (X := (degreeProjectiveSpace n).left) (U := U)
      e.hom (kernel.ι q)
    exact (congrArg (fun f => f y) happ).symm.trans h

open QuotientTwistComparison in
private theorem quotientFraction_restriction_unit {n d : ℕ}
    (J : (degreeProjectiveSpace n).left.IdealSheafData)
    {S : Finset (Fin (n + 1))} {j : Fin (n + 1)} (hj : j ∈ S)
    (w : GradedModule.sec ((GradedModule.free ℂ n).shift (d : ℤ)) S) :
    chartEquivAt J.subschemeι d hj (((mkQHom J.subschemeι).shift (d : ℤ)).secMap S w) =
      ((Scheme.Modules.pullbackPushforwardAdjunction J.subschemeι).unit.app
        (projectiveDegreeTwist n d)).app (ProjSpace.coordinateIntersection ℂ n S)
          (ProjSpace.twistingFractionSectionEquivAt ℂ n d j hj w) := by
  let ι := J.subschemeι
  let M := projectiveDegreeTwist n d
  let V := ProjSpace.coordinateIntersection ℂ n S
  let hV : V ≤ ⊤ := le_top
  let η := (pullbackPushforwardAdjunction ι).unit.app M
  rw [ProjSpace.twistingFractionSectionEquivAt_apply]
  change (_ : Γ(restrictedTwist ι d, chart ι S)) =
    η.app V ((show Γ((degreeProjectiveSpace n).left, V) from
      ProjSpace.twistingFractionCoefficientEquiv ℂ n d j hj w) •
      M.presheaf.map (homOfLE hV).op
        (tensorPowSection (ProjSpace.twistingCoordinateSection ℂ n j) d))
  rw [Hom.app_smul]
  change (show Γ(J.subscheme, chart ι S) from
    quotSecEquiv ι S ⟨j, hj⟩
      (GradedModule.coordinateShiftEquiv (Dι ι) d j hj (((mkQHom ι).shift d).secMap S w))) •
    (restrictedTwist ι d).presheaf.map (homOfLE (le_top : chart ι S ≤ ⊤)).op
      (coordinateFrame ι d j) = _
  rw [QuotientTwistComparison.quotientCoefficient_on_free d hj w]
  exact congrArg ((ι.app V).hom (ProjSpace.twistingFractionCoefficientEquiv ℂ n d j hj w) • ·)
    (AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_bijective_smul_unit_app_of_bijective_smul.AlgebraicGeometry.Scheme.Modules.FramePullback.res_eta
      ι M hV (tensorPowSection (ProjSpace.twistingCoordinateSection ℂ n j) d))

private def quotientOfCyclesEquiv {A B C A' B' C' : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
    [Module ℂ A] [Module ℂ B] [Module ℂ C]
    [Module ℂ A'] [Module ℂ B'] [Module ℂ C']
    (f : A →ₗ[ℂ] B) (g : B →ₗ[ℂ] C)
    (f' : A' →ₗ[ℂ] B') (g' : B' →ₗ[ℂ] C')
    (eA : A ≃ₗ[ℂ] A') (eB : B ≃ₗ[ℂ] B') (eC : C ≃ₗ[ℂ] C')
    (hf : ∀ x, eB (f x) = f' (eA x)) (hg : ∀ x, eC (g x) = g' (eB x)) :
    ((LinearMap.ker g) ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype) ≃ₗ[ℂ]
      ((LinearMap.ker g') ⧸ (LinearMap.range f').comap (LinearMap.ker g').subtype) := by
  have hzero (x : B) : g' (eB x) = 0 ↔ g x = 0 := by
    rw [← hg, ← eC.map_zero]
    exact eC.injective.eq_iff
  let e : LinearMap.ker g ≃ₗ[ℂ] LinearMap.ker g' :=
    { toFun := fun x => ⟨eB x, (hzero x).mpr x.property⟩
      invFun := fun y => ⟨eB.symm y, (hzero _).mp (by rw [eB.apply_symm_apply]; exact y.property)⟩
      left_inv := fun x => Subtype.ext (eB.symm_apply_apply x)
      right_inv := fun y => Subtype.ext (eB.apply_symm_apply y)
      map_add' := fun x y => Subtype.ext (eB.map_add (x : B) (y : B))
      map_smul' := fun r x => Subtype.ext (eB.map_smul r (x : B)) }
  apply Submodule.Quotient.equiv _ _ e
  ext z
  constructor
  · rintro ⟨x, ⟨y, hy⟩, rfl⟩
    exact ⟨eA y, (hf y).symm.trans (congrArg eB hy)⟩
  · rintro ⟨y, hy⟩
    refine ⟨e.symm z, ⟨eA.symm y, ?_⟩, e.apply_symm_apply z⟩
    apply eB.injective
    rw [hf, eA.apply_symm_apply, hy]
    exact (congrArg Subtype.val (e.apply_symm_apply z)).symm

private theorem ambientSection_mem_restrictionKernel {n d : ℕ}
    {I : SaturatedIdeal n} {J : (degreeProjectiveSpace n).left.IdealSheafData}
    (hIJ : ComplexProjPresents I J)
    {S : Finset (Fin (n + 1))} (hS : S.Nonempty)
    (w : GradedModule.sec ((GradedModule.free ℂ n).shift (d : ℤ)) S) :
    let q := (pullbackPushforwardAdjunction J.subschemeι).unit.app (projectiveDegreeTwist n d)
    q.app (ProjSpace.coordinateIntersection ℂ n S)
      (ProjSpace.twistingFractionSectionEquiv ℂ n d S hS w) = 0 ↔
    w ∈ LinearMap.range (((idealCechInclusion n I.ideal).shift (d : ℤ)).secMap S) := by
  dsimp only
  rw [idealSection_range_eq_quotientKernel hIJ d S, LinearMap.mem_ker]
  let hj := Finset.min'_mem S hS
  change ((pullbackPushforwardAdjunction J.subschemeι).unit.app (projectiveDegreeTwist n d)).app
        (ProjSpace.coordinateIntersection ℂ n S)
        (ProjSpace.twistingFractionSectionEquivAt ℂ n d (S.min' hS) hj w) = 0 ↔ _
  rw [← quotientFraction_restriction_unit J hj w]
  exact (QuotientTwistComparison.chartEquivAt J.subschemeι d hj).map_eq_zero_iff

theorem complexProj_kernel_standard_cech_aux {n : ℕ} {I : SaturatedIdeal n}
    {J : (degreeProjectiveSpace n).left.IdealSheafData}
    (hIJ : ComplexProjPresents I J) (d i : ℕ) :
    let q := (Scheme.Modules.pullbackPushforwardAdjunction J.subschemeι).unit.app
      (projectiveDegreeTwist n d)
    Nonempty (GradedModule.H ((idealCechModule n I.ideal).shift (d : ℤ)) (i + 1) ≃ₗ[ℂ]
      (toOModulePresheaf (R := ℂ) (degreeProjectiveSpace n).hom (kernel q)).HSucc
        (AlgebraicGeometry.ProjSpace.stdCover ℂ n) i) := by
  classical
  dsimp only
  let M := projectiveDegreeTwist n d
  let N := (Scheme.Modules.pushforward J.subschemeι).obj ((Scheme.Modules.pullback J.subschemeι).obj M)
  let q : M ⟶ N := (pullbackPushforwardAdjunction J.subschemeι).unit.app M
  let p := (degreeProjectiveSpace n).hom
  let K := ProjSpace.stdCover ℂ n
  let F := toOModulePresheaf p M
  let Q := toOModulePresheaf p N
  let G := toOModulePresheaf p (kernel q)
  let D := (idealCechModule n I.ideal).shift (d : ℤ)
  let B := GradedModule.FD ℂ n d
  let inc := (idealCechInclusion n I.ideal).shift (d : ℤ)
  let j := (toOModulePresheafHom p (kernel.ι q)).toAffHom
  let a (k : ℕ) : GradedModule.cochain B k ≃ₗ[ℂ] F.cochain K k :=
    ProjSpace.twistingCochainEquiv ℂ n d k
  let L (k : ℕ) := (a k).toLinearMap.comp (inc.cochainMap k)
  let R (k : ℕ) := j.cochainMap K k
  have hi (k : ℕ) : Function.Injective (L k) := by
    intro x y h
    have hx := (a k).injective h
    funext s
    exact idealCechInclusion_sec_injective n I.ideal (d : ℤ) (Idx.img n s)
      (congrFun hx s)
  have hj (U : (degreeProjectiveSpace n).left.Opens) :
      Function.Injective ((kernel.ι q).app U) :=
    (Hom.mono_iff_injective (kernel.ι q)).mp inferInstance U
  have hjc (k : ℕ) : Function.Injective (R k) := by
    intro x y h
    funext s
    exact hj (K.inter s) (congrFun h s)
  have hr (k : ℕ) : LinearMap.range (L k) = LinearMap.range (R k) := by
    let ι := 𝟙 (degreeProjectiveSpace n).left
    let κ (s : K.Idx k) : Idx n k := idxEquiv ι k s
    let S (s : K.Idx k) := Idx.img n (κ s)
    have hz (w : GradedModule.cochain B k) (s : K.Idx k) :
        q.app (K.inter s) (a k w s) = 0 ↔
          w (κ s) ∈ LinearMap.range (inc.secMap (S s)) := by
      let V := ProjSpace.coordinateIntersection ℂ n (S s)
      have hV : K.inter s = V := altOpen_eq ι k s
      let v := ProjSpace.twistingFractionSectionEquiv ℂ n d (S s)
        (altImg_nonempty (κ s)) (w (κ s))
      have hav : a k w s = F.res hV.le v := ProjSpace.twistingCochainEquiv_apply ℂ n d k w s
      let f := toOModulePresheafHom p q
      rw [hav]
      change f.app (K.inter s) (F.res hV.le v) = 0 ↔ _
      have hnat : f.app (K.inter s) (F.res hV.le v) =
          Q.res hV.le (f.app V v) :=
        f.naturality_apply hV.le v
      refine Iff.trans (congrArg (fun z => z = 0) hnat).to_iff ?_
      have hzero : Q.res hV.le (f.app V v) = 0 ↔ f.app V v = 0 :=
        (ProjSpace.restrictionAlongEquality Q hV.symm).map_eq_zero_iff (x := f.app V v)
      exact hzero.trans (ambientSection_mem_restrictionKernel hIJ (altImg_nonempty (κ s)) (w (κ s)))
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      have hx (s : K.Idx k) : (L k u) s ∈
          LinearMap.range ((toOModulePresheafHom p (kernel.ι q)).app (K.inter s)) := by
        rw [kernelSection_image q]
        exact LinearMap.mem_ker.mpr ((hz (inc.cochainMap k u) s).mpr ⟨u (κ s), rfl⟩)
      choose v hv using hx
      exact ⟨v, funext hv⟩
    · rintro ⟨v, rfl⟩
      let w := (a k).symm (R k v)
      have hw : a k w = R k v := (a k).apply_symm_apply _
      have hx (s : K.Idx k) : w (κ s) ∈ LinearMap.range (inc.secMap (S s)) := by
        apply (hz w s).mp
        rw [hw]
        have hh : (R k v) s ∈
            LinearMap.range ((toOModulePresheafHom p (kernel.ι q)).app (K.inter s)) :=
          ⟨v s, rfl⟩
        rw [kernelSection_image q] at hh
        exact hh
      have hall (s : Idx n k) : w s ∈ LinearMap.range (inc.secMap (Idx.img n s)) := by
        obtain ⟨t, rfl⟩ := (idxEquiv ι k).surjective s
        exact hx t
      choose u hu using hall
      exact ⟨u, (congrArg (a k) (funext hu)).trans hw⟩
  let e (k : ℕ) := equivOfEqualRange (L k) (R k) (hi k) (hjc k) (hr k)
  have he (k : ℕ) (x : GradedModule.cochain D k) :
      R k (e k x) = L k x := equivOfEqualRange_apply _ _ _ _ _ x
  have hd (k : ℕ) (x : GradedModule.cochain D k) :
      e (k + 1) (GradedModule.d D k x) = G.d K k (e k x) := by
    apply hjc (k + 1)
    rw [he]
    have hl := LinearMap.congr_fun (GradedModule.Hom.cochainMap_comm inc k) x
    have hR := LinearMap.congr_fun (j.cochainMap_comp_d K k) (e k x)
    change R (k + 1) (G.d K k (e k x)) = F.d K k (R k (e k x)) at hR
    rw [hR, he]
    change a (k + 1) (inc.cochainMap (k + 1) (GradedModule.d D k x)) =
      F.d K k (a k (inc.cochainMap k x))
    change GradedModule.d B k (inc.cochainMap k x) =
      inc.cochainMap (k + 1) (GradedModule.d D k x) at hl
    rw [← hl]
    exact ProjSpace.twistingCochainEquiv_d ℂ n d k (inc.cochainMap k x)
  refine ⟨?_⟩
  exact quotientOfCyclesEquiv (GradedModule.d D i) (GradedModule.d D (i + 1))
    (G.d K i) (G.d K (i + 1)) (e i) (e (i + 1)) (e (i + 2)) (hd i) (hd (i + 1))

#print axioms complexProj_kernel_standard_cech_aux

end HodgeLean.Foundations.Library.Hilbert.ComplexFieldKernelCechProofs
