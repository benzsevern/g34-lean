module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.QuotientTwistComparisonDefs

import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingFractionSections

/-! # Proofs for the quotient twist comparison -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MvPolynomial Opposite
open AlgebraicGeometry.Scheme.Modules
open AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace.ClosedImmCech
  (Dι idxEquiv altImg_nonempty altOpen_eq moduleΓ quotSecEquiv quotSecEquiv_face mkQHom freeSec secAux testAtI quotSecEquiv_gradSecMap)

namespace HodgeLean.Foundations.Library.Hilbert.QuotientTwistComparison

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] {n : ℕ} {Z : Scheme.{u}}

local notation "P" => Proj (homogeneousSubmodule (Fin (n + 1)) R)
local notation "𝒜" => homogeneousSubmodule (Fin (n + 1)) R

open ProjSpaceCech.GradedModule in
private theorem quotientCoefficient_on_free
    {ι : Z ⟶ P} [IsClosedImmersion ι] (d : ℕ)
    {s : Finset (Fin (n + 1))} {j : Fin (n + 1)} (hj : j ∈ s)
    (w : sec ((free R n).shift (d : ℤ)) s) :
    (show Γ(Z, chart ι s) from quotSecEquiv ι s ⟨j, hj⟩
        (coordinateShiftEquiv (Dι ι) d j hj (((mkQHom ι).shift d).secMap s w))) =
      (ι.app (ProjSpace.coordinateIntersection R n s)).hom
        (ProjSpace.twistingFractionCoefficientEquiv R n d j hj w) := by
  letI : ∀ U : Z.Opens, Module R Γ(Z, U) := moduleΓ (ι ≫ ProjSpace.π R n)
  change quotSecEquiv ι s ⟨j, hj⟩
      (coordinateShiftEquiv (Dι ι) d j hj (((mkQHom ι).shift d).secMap s w)) =
    (ι.app _).hom (freeSec (𝟙 P) s ⟨j, hj⟩
      (coordinateShiftEquiv (free R n) d j hj w))
  obtain ⟨w⟩ := w
  let v := coordinateDenominatorFrac (free R n) d j hj w
  have hshift :
      coordinateShiftEquiv (Dι ι) d j hj
          (((mkQHom ι).shift d).secMap s (sec.mk _ s w)) =
        (mkQHom ι).secMap s (coordinateShiftEquiv (free R n) d j hj (sec.mk _ s w)) := by
    change coordinateShiftEquiv (Dι ι) d j hj (sec.mk _ s _) =
      (mkQHom ι).secMap s (coordinateShiftEquiv (free R n) d j hj (sec.mk _ s w))
    rw [coordinateShiftEquiv_apply_mk, coordinateShiftEquiv_apply_mk]
    rfl
  refine (congrArg (quotSecEquiv ι s ⟨j, hj⟩) hshift).trans ?_
  have heval := LinearMap.congr_fun (quotSecEquiv_gradSecMap ι s ⟨j, hj⟩)
    (coordinateShiftEquiv (free R n) d j hj (sec.mk _ s w))
  change quotSecEquiv ι s ⟨j, hj⟩
      ((mkQHom ι).secMap s (coordinateShiftEquiv (free R n) d j hj (sec.mk _ s w))) =
    freeSec ι s ⟨j, hj⟩ (coordinateShiftEquiv (free R n) d j hj (sec.mk _ s w)) at heval
  refine heval.trans ?_
  have hv := coordinateShiftEquiv_apply_mk (free R n) d j hj w
  refine (congrArg (freeSec ι s ⟨j, hj⟩) hv).trans
    (Eq.trans ?_ (congrArg (fun a => (ι.app _).hom (freeSec (𝟙 P) s ⟨j, hj⟩ a)) hv).symm)
  change secAux ι s v = (ι.app _).hom (secAux (𝟙 P) s v)
  unfold secAux testAtI
  rw [Scheme.Hom.id_app]
  rfl

open ProjSpaceCech.GradedModule in
theorem chartEquivAt_independent_aux
    {ι : Z ⟶ P} [IsClosedImmersion ι] (d : ℕ)
    {s : Finset (Fin (n + 1))} {j k : Fin (n + 1)} (hj : j ∈ s) (hk : k ∈ s)
    (z : ProjSpaceCech.GradedModule.sec ((Dι ι).shift (d : ℤ)) s) :
    chartEquivAt ι d hj z = chartEquivAt ι d hk z := by
  obtain ⟨z⟩ := z
  obtain ⟨m, hm, hq⟩ := z.hnum
  let w : sec ((free R n).shift (d : ℤ)) s := sec.mk _ s ⟨z.denExp, z.hden, m, hm⟩
  have hw : ((mkQHom ι).shift d).secMap s w = sec.mk _ s z := by
    refine (sec_mk_eq _ s).mpr ⟨0, fun _ _ => rfl, ?_⟩
    simp only [zero_add]
    exact congrArg _ hq
  change chartEquivAt ι d hj (sec.mk _ s z) = chartEquivAt ι d hk (sec.mk _ s z)
  rw [← hw]
  let M := (ProjSpace.twistingSheaf R n).tensorPow d
  let V := ProjSpace.coordinateIntersection R n s
  let hV : V ≤ ⊤ := le_top
  let η := (pullbackPushforwardAdjunction ι).unit.app M
  have hcompare (i : Fin (n + 1)) (hi : i ∈ s) :
      chartEquivAt ι d hi (((mkQHom ι).shift d).secMap s w) =
        η.app V (ProjSpace.twistingFractionSectionEquivAt R n d i hi w) := by
    rw [ProjSpace.twistingFractionSectionEquivAt_apply]
    change (_ : Γ(restrictedTwist ι d, chart ι s)) =
      η.app V ((show Γ(P, V) from ProjSpace.twistingFractionCoefficientEquiv R n d i hi w) •
        M.presheaf.map (homOfLE hV).op
          (tensorPowSection (ProjSpace.twistingCoordinateSection R n i) d))
    rw [AlgebraicGeometry.Scheme.Modules.Hom.app_smul]
    change (show Γ(Z, chart ι s) from quotSecEquiv ι s ⟨i, hi⟩
        (coordinateShiftEquiv (Dι ι) d i hi (((mkQHom ι).shift d).secMap s w))) •
        (restrictedTwist ι d).presheaf.map (homOfLE (le_top : chart ι s ≤ ⊤)).op
          (coordinateFrame ι d i) = _
    rw [quotientCoefficient_on_free d hi w]
    exact congrArg ((ι.app V).hom (ProjSpace.twistingFractionCoefficientEquiv R n d i hi w) • ·)
      (AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_bijective_smul_unit_app_of_bijective_smul.AlgebraicGeometry.Scheme.Modules.FramePullback.res_eta
        ι M hV (tensorPowSection (ProjSpace.twistingCoordinateSection R n i) d))
  rw [hcompare j hj, hcompare k hk]
  exact congrArg (η.app V)
    (ProjSpace.twistingFractionSectionEquivAt_independent R n d j hj k hk w)

theorem chartEquivAt_face_aux (ι : Z ⟶ P) [IsClosedImmersion ι] (d : ℕ)
    {s t : Finset (Fin (n + 1))} (hst : s ⊆ t) {j : Fin (n + 1)} (hj : j ∈ s)
    (z : ProjSpaceCech.GradedModule.sec ((Dι ι).shift (d : ℤ)) s) :
    chartEquivAt ι d (hst hj) (ProjSpaceCech.GradedModule.secIncl _ hst z) =
      sectionRestrictionOverBase (ι ≫ ProjSpace.π R n) (restrictedTwist ι d)
        (chart_le ι hst) (chartEquivAt ι d hj z) := by
  let f := ι ≫ ProjSpace.π R n
  letI : ∀ U : Z.Opens, Module R Γ(Z, U) := moduleΓ f
  let x := ProjSpaceCech.GradedModule.coordinateShiftEquiv (Dι ι) d j hj z
  let hs := coordinateFrame_isFrameOn ι d j
  change hs.sectionEquivOverBase f le_top (chart_le_coordinate ι (hst hj))
      (quotSecEquiv ι t ⟨j, hst hj⟩
        (ProjSpaceCech.GradedModule.coordinateShiftEquiv (Dι ι) d j (hst hj)
          (ProjSpaceCech.GradedModule.secIncl _ hst z))) =
    sectionRestrictionOverBase f (restrictedTwist ι d) (chart_le ι hst)
      (hs.sectionEquivOverBase f le_top (chart_le_coordinate ι hj)
        (quotSecEquiv ι s ⟨j, hj⟩ x))
  rw [ProjSpaceCech.GradedModule.coordinateShiftEquiv_restrict]
  refine Eq.trans ?_ (hs.sectionEquivOverBase_restrict f le_top (chart_le_coordinate ι hj)
    (chart_le ι hst) (quotSecEquiv ι s ⟨j, hj⟩ x)).symm
  exact congrArg (hs.sectionEquivOverBase f le_top (chart_le_coordinate ι (hst hj)))
    (LinearMap.congr_fun (quotSecEquiv_face ι hst ⟨j, hj⟩) x)

theorem chartComparison_aux
    {ι : Z ⟶ P} [IsClosedImmersion ι] (d : ℕ) :
    Nonempty (ChartComparison ι d) := by
  refine ⟨{ equiv := fun s hs => chartEquivAt ι d (Finset.min'_mem s hs), face := ?_ }⟩
  intro s t hst hs
  refine LinearMap.ext fun z => ?_
  let hj := Finset.min'_mem s hs
  let hk := Finset.min'_mem t (hs.mono hst)
  change chartEquivAt ι d hk (ProjSpaceCech.GradedModule.secIncl _ hst z) =
    sectionRestrictionOverBase (ι ≫ ProjSpace.π R n) (restrictedTwist ι d)
      (chart_le ι hst) (chartEquivAt ι d hj z)
  exact (chartEquivAt_independent_aux d hk (hst hj) _).trans (chartEquivAt_face_aux ι d hst hj z)

section OrderedComparison

open ProjSpaceCech

variable {ι : Z ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) R)}
  [IsClosedImmersion ι] {d : ℕ} (e : ChartComparison ι d)

local notation "D" => GradedModule.shift (Dι ι) (d : ℤ)
local notation "F" => toOModulePresheaf (ι ≫ ProjSpace.π R n) (restrictedTwist ι d)
local notation "K" => ProjSpace.stdCoverPullback ι

private def cochainEquiv (q : ℕ) :
    GradedModule.cochain D q ≃ₗ[R] (F).cochain K q :=
  (LinearEquiv.piCongrLeft' R
    (fun s : Idx n q => GradedModule.sec D (Idx.img n s))
    (idxEquiv ι q).symm).trans
      (LinearEquiv.piCongrRight fun s =>
        (e.equiv (Idx.img n (idxEquiv ι q s)) (altImg_nonempty _)).trans
          ((F).resEq (altOpen_eq ι q s).symm))

private theorem cochainEquiv_apply (q : ℕ)
    (c : GradedModule.cochain D q) (s : (K).Idx q) :
    cochainEquiv e q c s =
      (F).res (altOpen_eq ι q s).le
        (e.equiv (Idx.img n (idxEquiv ι q s)) (altImg_nonempty _)
          (c (idxEquiv ι q s))) := rfl

private theorem cochainEquiv_face (q : ℕ) (s : (K).Idx (q + 1))
    (j : Fin (q + 2))
    (z : GradedModule.sec D (Idx.img n (Idx.face n (idxEquiv ι (q + 1) s) j))) :
    (F).res (altOpen_eq ι (q + 1) s).le
        (e.equiv (Idx.img n (idxEquiv ι (q + 1) s)) (altImg_nonempty _)
          (GradedModule.secIncl D (Idx.img_face_subset n _ j) z)) =
      (F).res ((K).inter_le_inter_face s j)
        ((F).res (altOpen_eq ι q ((K).face s j)).le
          (e.equiv (Idx.img n (Idx.face n (idxEquiv ι (q + 1) s) j))
            (altImg_nonempty _) z)) := by
  let a := idxEquiv ι (q + 1) s
  let h := Idx.img_face_subset n a j
  let v := e.equiv (Idx.img n (Idx.face n a j)) (altImg_nonempty _) z
  have hv : e.equiv (Idx.img n a) (altImg_nonempty _) (GradedModule.secIncl D h z) =
      (F).res (chart_le ι h) v :=
    LinearMap.congr_fun (e.face h (altImg_nonempty _)) z
  calc
    _ = (F).res (altOpen_eq ι (q + 1) s).le ((F).res (chart_le ι h) v) :=
      congrArg ((F).res (altOpen_eq ι (q + 1) s).le) hv
    _ = (F).res ((altOpen_eq ι (q + 1) s).le.trans (chart_le ι h)) v := (F).res_res _ _ v
    _ = _ := ((F).res_res ((K).inter_le_inter_face s j)
      (altOpen_eq ι q ((K).face s j)).le v).symm

private theorem cochainEquiv_comm (q : ℕ) :
    (cochainEquiv e (q + 1)).toLinearMap ∘ₗ GradedModule.d D q =
      (F).d K q ∘ₗ (cochainEquiv e q).toLinearMap := by
  refine LinearMap.ext fun c => funext fun s => ?_
  let a := idxEquiv ι (q + 1) s
  let eval : GradedModule.sec D (Idx.img n a) →ₗ[R] (F).obj ((K).inter s) :=
    ((F).res (altOpen_eq ι (q + 1) s).le).comp
      (e.equiv (Idx.img n a) (altImg_nonempty _)).toLinearMap
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    cochainEquiv_apply, OModulePresheaf.d_apply]
  change eval (GradedModule.d D q c a) = _
  rw [GradedModule.d_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval.map_smul, show (-1 : R) ^ (j : ℕ) = (((-1 : ℤ) ^ (j : ℕ) : ℤ) : R) by
    simp only [Int.cast_pow, Int.cast_neg, Int.cast_one], Int.cast_smul_eq_zsmul]
  exact congrArg (fun v => ((-1 : ℤ) ^ (j : ℕ)) • v)
    (cochainEquiv_face e q s j (c (Idx.face n a j)))

end OrderedComparison

theorem orderedH0_aux
    {ι : Z ⟶ P} [IsClosedImmersion ι] {d : ℕ} (e : ChartComparison ι d) :
    Nonempty (ProjSpaceCech.GradedModule.H ((Dι ι).shift (d : ℤ)) 0 ≃ₗ[R]
      (toOModulePresheaf (ι ≫ ProjSpace.π R n) (restrictedTwist ι d)).H0 (ProjSpace.stdCoverPullback ι)) := by
  change Nonempty (↥(LinearMap.ker (ProjSpaceCech.GradedModule.d ((Dι ι).shift (d : ℤ)) 0)) ≃ₗ[R] _)
  refine ⟨LinearEquiv.ofSubmodules (cochainEquiv e 0) _ _ ?_⟩
  rw [← LinearMap.ker_comp_of_ker_eq_bot _ (LinearEquiv.ker (cochainEquiv e 1)),
    cochainEquiv_comm, LinearMap.ker_comp, Submodule.map_comap_eq_self
      (LinearMap.range_eq_top.mpr (cochainEquiv e 0).surjective ▸ le_top)]

#print axioms chartEquivAt_independent_aux
#print axioms chartEquivAt_face_aux
#print axioms chartComparison_aux
#print axioms orderedH0_aux

end HodgeLean.Foundations.Library.Hilbert.QuotientTwistComparison
