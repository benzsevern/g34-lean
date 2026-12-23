module

public import HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationDefs
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import HodgeLean.Foundations.Library.Families.AbelianDeformTangentPointZero
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_exists_iso_glueOfCocycle_app_eq_glueFrame
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_exists_pullback_glueOfCocycle_iso
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Descent.GlueOfCocycleTwistIso

/-! Open forms of the Unit 8.4 statements: the infinitesimal translation stabilizer of a
vanishing class, and rigidity of dual-number points through formally unramified schemes. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian

namespace HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationStabilizerProofs

open Scheme.Modules.GlueOfCocycle (rO rO_rO rO_bijective_of_le_le)

universe u

/-- A degree-one cycle of a cochain complex of modules with zero class is a coboundary.
Source: Mathlib, `HomologicalComplex.homologyIsCokernel` and
`ShortComplex.moduleCat_exact_iff`. -/
theorem exists_d_eq_of_homologyπ_eq_zero {R : Type u} [Ring R]
    (K : CochainComplex (ModuleCat.{u} R) ℕ) (z : K.cycles 1)
    (hz : (K.homologyπ 1).hom z = 0) :
    ∃ b : K.X 0, (K.d 0 1).hom b = (K.iCycles 1).hom z := by
  have hex : (ShortComplex.mk (K.toCycles 0 1) (K.homologyπ 1)
      (K.toCycles_comp_homologyπ 0 1)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _
      (K.homologyIsCokernel 0 1 (CochainComplex.prev_nat_succ 0))
  obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex z hz
  refine ⟨b, ?_⟩
  rw [← hb, ← K.toCycles_i 0 1]
  rfl

/-- Restriction of module sections composes. -/
theorem modules_map_map {X : Scheme.{u}} (M : X.Modules) {A B C : X.Opens} (hBA : B ≤ A)
    (hCB : C ≤ B) (s : Γ(M, A)) :
    M.presheaf.map (homOfLE hCB).op (M.presheaf.map (homOfLE hBA).op s) =
      M.presheaf.map (homOfLE (hCB.trans hBA)).op s := by
  rw [← CategoryTheory.comp_apply, ← M.presheaf.map_comp]
  rfl

/-- Restriction commutes with pulling back sections along a morphism of schemes. -/
theorem rO_app {P X : Scheme.{u}} (f : P ⟶ X) {A A' : X.Opens} (hA : A' ≤ A)
    (h : f ⁻¹ᵁ A' ≤ f ⁻¹ᵁ A) (s : Γ(X, A)) :
    rO h ((f.app A).hom s) = (f.app A').hom (rO hA s) := by
  have e := CategoryTheory.ConcreteCategory.congr_hom (f.naturality (homOfLE hA).op) s
  rw [CategoryTheory.ConcreteCategory.comp_apply, CategoryTheory.ConcreteCategory.comp_apply] at e
  exact e.symm

/-- Restricting a pulled-back section to a smaller open is `appLE` of the restricted section. -/
theorem rO_app_eq_appLE {P X : Scheme.{u}} (f : P ⟶ X) {A A' : X.Opens} {W : P.Opens}
    (hA : A' ≤ A) (hW : W ≤ f ⁻¹ᵁ A') (h : W ≤ f ⁻¹ᵁ A) (s : Γ(X, A)) :
    rO h ((f.app A).hom s) = (f.appLE A' W hW).hom (rO hA s) := by
  change _ = rO hW ((f.app A').hom (rO hA s))
  rw [← rO_app f hA (f.preimage_mono hA) s, rO_rO]

/-- The ring identity behind a first-order coboundary twist. -/
theorem dual_twist_identity {R : Type*} [CommRing R] (E pj pi gp : R) (hE : E * E = 0) :
    (1 - E * pj) * ((1 + E * (pj - pi)) * gp) = gp * (1 - E * pi) := by
  linear_combination (-(pj * (pj - pi) * gp)) * hE

/-- On one overlap, the first-order twist of the pulled-back transition function is the
coboundary of the units `1 - ε β`. -/
theorem twist_relation {P X : Scheme.{u}} (proj tr : P ⟶ X) {ι : Type u} {U : ι → X.Opens}
    (g : Scheme.Modules.UnitCocycle U)
    (hT : ∀ i j, proj ⁻¹ᵁ (U i ⊓ U j) ≤ tr ⁻¹ᵁ (U i ⊓ U j))
    (ε : ∀ W : P.Opens, Γ(P, W)) (hε : ∀ {A B : P.Opens} (h : B ≤ A), rO h (ε A) = ε B)
    (hε2 : ∀ W, ε W * ε W = 0) (β : ∀ i, Γ(X, U i)) (i j : ι) (I : X.Opens)
    (hI : I ≤ U i ⊓ U j) (hI' : U i ⊓ U j ≤ I) (htrI : proj ⁻¹ᵁ I ≤ tr ⁻¹ᵁ I)
    (hov : (tr.appLE I (proj ⁻¹ᵁ I) htrI).hom (rO hI (g.u i j)) =
      (1 + ε (proj ⁻¹ᵁ I) * ((proj.app I).hom (rO (hI.trans inf_le_right) (β j)) -
        (proj.app I).hom (rO (hI.trans inf_le_left) (β i)))) *
        (proj.app I).hom (rO hI (g.u i j))) :
    rO (proj.preimage_mono inf_le_right : proj ⁻¹ᵁ (U i ⊓ U j) ≤ proj ⁻¹ᵁ U j)
        (1 - ε (proj ⁻¹ᵁ U j) * (proj.app (U j)).hom (β j)) *
      rO (hT i j)
        ((tr.app (U i ⊓ U j)).hom (g.u i j)) =
    (proj.app (U i ⊓ U j)).hom (g.u i j) *
      rO (proj.preimage_mono inf_le_left : proj ⁻¹ᵁ (U i ⊓ U j) ≤ proj ⁻¹ᵁ U i)
        (1 - ε (proj ⁻¹ᵁ U i) * (proj.app (U i)).hom (β i)) := by
  have hWV : proj ⁻¹ᵁ I ≤ proj ⁻¹ᵁ (U i ⊓ U j) := proj.preimage_mono hI
  have hVW : proj ⁻¹ᵁ (U i ⊓ U j) ≤ proj ⁻¹ᵁ I := proj.preimage_mono hI'
  apply (rO_bijective_of_le_le hWV hVW).1
  simp only [map_mul, map_sub, map_one, rO_rO, hε]
  rw [rO_app proj (hI.trans inf_le_right), rO_app proj (hI.trans inf_le_left), rO_app proj hI,
    rO_app_eq_appLE tr hI htrI, hov]
  exact dual_twist_identity _ _ _ _ (hε2 _)

/-- Pulling a glued line back along two morphisms gives isomorphic modules when the two
pulled-back cocycles differ by the coboundary of units `a`.
Source: FLT port at 6e837e75, `Scheme.Modules.exists_pullback_glueOfCocycle_iso` and
`Scheme.Modules.exists_iso_glueOfCocycle_app_eq_glueFrame` (frames rescaled by `a`). -/
theorem nonempty_pullback_glueOfCocycle_iso_of_twist {P X : Scheme.{u}} (proj tr : P ⟶ X)
    {ι : Type u} {U : ι → X.Opens} (hU : ⨆ i, U i = ⊤) (g : Scheme.Modules.UnitCocycle U)
    (hle : ∀ i, proj ⁻¹ᵁ U i ≤ tr ⁻¹ᵁ U i)
    (hT : ∀ i j, proj ⁻¹ᵁ (U i ⊓ U j) ≤ tr ⁻¹ᵁ (U i ⊓ U j)) (a : ∀ i, Γ(P, proj ⁻¹ᵁ U i))
    (ha : ∀ i, IsUnit (a i))
    (htw : ∀ i j,
      rO (proj.preimage_mono inf_le_right : proj ⁻¹ᵁ (U i ⊓ U j) ≤ proj ⁻¹ᵁ U j) (a j) *
        rO (hT i j)
          ((tr.app (U i ⊓ U j)).hom (g.u i j)) =
      (proj.app (U i ⊓ U j)).hom (g.u i j) *
        rO (proj.preimage_mono inf_le_left : proj ⁻¹ᵁ (U i ⊓ U j) ≤ proj ⁻¹ᵁ U i) (a i)) :
    Nonempty ((Scheme.Modules.pullback tr).obj (Scheme.Modules.glueOfCocycle g) ≅
      (Scheme.Modules.pullback proj).obj (Scheme.Modules.glueOfCocycle g)) := by
  obtain ⟨φt, -⟩ := Scheme.Modules.exists_pullback_glueOfCocycle_iso tr hU g
  obtain ⟨φp, -⟩ := Scheme.Modules.exists_pullback_glueOfCocycle_iso proj hU g
  have hV : ⨆ i, proj ⁻¹ᵁ U i = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, hU]
    rfl
  have he : ∀ i, Scheme.Modules.IsFrameOn (a i • (Scheme.Modules.glueOfCocycle
      (g.comap tr)).presheaf.map (homOfLE (hle i)).op
        (Scheme.Modules.glueFrame (g.comap tr) i)) (proj ⁻¹ᵁ U i) := fun i =>
    Scheme.Modules.GlueT2.isFrameOn_unit_smul
      (((Scheme.Modules.isFrameOn_glueFrame (g.comap tr) i).map (homOfLE (hle i))).mono (hle i))
      _ (ha i)
  have htrans : ∀ i j,
      (Scheme.Modules.glueOfCocycle (g.comap tr)).presheaf.map
          (homOfLE (inf_le_right : proj ⁻¹ᵁ U i ⊓ proj ⁻¹ᵁ U j ≤ proj ⁻¹ᵁ U j)).op
          (a j • (Scheme.Modules.glueOfCocycle (g.comap tr)).presheaf.map (homOfLE (hle j)).op
            (Scheme.Modules.glueFrame (g.comap tr) j)) =
        (g.comap proj).u i j • (Scheme.Modules.glueOfCocycle (g.comap tr)).presheaf.map
          (homOfLE (inf_le_left : proj ⁻¹ᵁ U i ⊓ proj ⁻¹ᵁ U j ≤ proj ⁻¹ᵁ U i)).op
          (a i • (Scheme.Modules.glueOfCocycle (g.comap tr)).presheaf.map (homOfLE (hle i)).op
            (Scheme.Modules.glueFrame (g.comap tr) i)) := by
    intro i j
    have hf := Scheme.Modules.map_glueFrame_eq_smul (g.comap tr) i j
    have h2 : proj ⁻¹ᵁ U i ⊓ proj ⁻¹ᵁ U j ≤ tr ⁻¹ᵁ U i ⊓ tr ⁻¹ᵁ U j :=
      inf_le_inf (hle i) (hle j)
    rw [Scheme.Modules.GlueT2.map_smul', Scheme.Modules.GlueT2.map_smul', modules_map_map,
      modules_map_map, ← modules_map_map _ inf_le_right h2, hf, Scheme.Modules.GlueT2.map_smul',
      modules_map_map, smul_smul, smul_smul]
    congr 1
    exact htw i j
  obtain ⟨φ, -⟩ :=
    HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.exists_iso_glueOfCocycle_app_eq_glueFrame
      hV (g.comap proj) _ he htrans
  exact ⟨φt ≪≫ φ ≪≫ φp.symm⟩

/-- Pullbacks of a glued line along two morphisms are isomorphic when, on every overlap,
the pulled-back transition functions differ by `1 + ε (β j - β i)` with `ε² = 0`.
Source: Edixhoven–van der Geer–Moonen, *Abelian Varieties* (2011 draft), §2, Lemma (2.17)(i)
(the first-order Čech unit calculus behind it). -/
theorem nonempty_pullback_glueOfCocycle_iso_of_dual_coboundary {P X : Scheme.{u}}
    (proj tr : P ⟶ X) {ι : Type u} {U : ι → X.Opens} (hU : ⨆ i, U i = ⊤)
    (g : Scheme.Modules.UnitCocycle U) (hle : ∀ i, proj ⁻¹ᵁ U i ≤ tr ⁻¹ᵁ U i)
    (hT : ∀ i j, proj ⁻¹ᵁ (U i ⊓ U j) ≤ tr ⁻¹ᵁ (U i ⊓ U j))
    (ε : ∀ W : P.Opens, Γ(P, W)) (hε : ∀ {A B : P.Opens} (h : B ≤ A), rO h (ε A) = ε B)
    (hε2 : ∀ W, ε W * ε W = 0) (β : ∀ i, Γ(X, U i)) (I : ι → ι → X.Opens)
    (hI : ∀ i j, I i j ≤ U i ⊓ U j) (hI' : ∀ i j, U i ⊓ U j ≤ I i j)
    (htrI : ∀ i j, proj ⁻¹ᵁ I i j ≤ tr ⁻¹ᵁ I i j)
    (hov : ∀ i j, (tr.appLE (I i j) (proj ⁻¹ᵁ I i j) (htrI i j)).hom (rO (hI i j) (g.u i j)) =
      (1 + ε (proj ⁻¹ᵁ I i j) * ((proj.app (I i j)).hom (rO ((hI i j).trans inf_le_right) (β j)) -
        (proj.app (I i j)).hom (rO ((hI i j).trans inf_le_left) (β i)))) *
        (proj.app (I i j)).hom (rO (hI i j) (g.u i j))) :
    Nonempty ((Scheme.Modules.pullback tr).obj (Scheme.Modules.glueOfCocycle g) ≅
      (Scheme.Modules.pullback proj).obj (Scheme.Modules.glueOfCocycle g)) :=
  nonempty_pullback_glueOfCocycle_iso_of_twist proj tr hU g hle hT
    (fun i => 1 - ε (proj ⁻¹ᵁ U i) * (proj.app (U i)).hom (β i))
    (fun i => IsUnit.of_mul_eq_one (1 + ε (proj ⁻¹ᵁ U i) * (proj.app (U i)).hom (β i)) (by
      linear_combination (-((proj.app (U i)).hom (β i) * (proj.app (U i)).hom (β i))) *
        hε2 (proj ⁻¹ᵁ U i)))
    (fun i j => twist_relation proj tr g hT ε hε hε2 β i j (I i j) (hI i j) (hI' i j) (htrI i j)
      (hov i j))

end HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationStabilizerProofs

namespace HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation

open Scheme.Modules.GlueOfCocycle (rO rO_rO)
open AbelianDeformCohomology (structureCech structureSections)
open Stacks.CategoryTheory.CechComplex (inter interπ)

universe u

theorem isInStabilizer_tangentPoint_of_onH_eq_zero_aux
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (L : X.left.Modules) {K : X.left.OrderedAffineCover} (g : Scheme.Modules.UnitCocycle K.U)
    (hL : Nonempty (Scheme.Modules.glueOfCocycle g ≅ L)) (C : TranslationCocycle X G g)
    (v : Lie X G) (hv : C.onH v = 0) :
    G.IsInStabilizer L (SquareZero.toBase k k)
      ⟨(tangentPoint X G v).val, (tangentPoint X G v).property.1⟩ := by
  obtain ⟨b, hb⟩ := AbelianDeformPolarisationStabilizerProofs.exists_d_eq_of_homologyπ_eq_zero
    (structureCech X K) (C.cycles v) hv
  obtain ⟨eL⟩ := hL
  have hle : ∀ U : X.left.Opens, pullback.fst X.hom (SquareZero.toBase k k) ⁻¹ᵁ U ≤
      G.mulRight (SquareZero.toBase k k)
        ⟨(tangentPoint X G v).val, (tangentPoint X G v).property.1⟩ ⁻¹ᵁ U :=
    fun U => (C.opens_eq v U).le
  have hI : ∀ i j : K.ι, inter K.U ![i, j] ≤ K.U i ⊓ K.U j := fun i j =>
    le_inf (leOfHom (interπ K.U ![i, j] 0)) (leOfHom (interπ K.U ![i, j] 1))
  have hI' : ∀ i j : K.ι, K.U i ⊓ K.U j ≤ inter K.U ![i, j] := fun i j =>
    (Stacks.CategoryTheory.CechComplex.inter_eq_inf K.U ![i, j]).ge
  let β : ∀ i, Γ(X.left, K.U i) := fun i =>
    rO (Stacks.CategoryTheory.CechComplex.inter_eq_single K.U (fun _ : Fin 1 => i)).ge
      ((Stacks.CategoryTheory.CechComplex.π K.U (structureSections X) 0 (fun _ => i)).hom b)
  have hc : ∀ i j, (Stacks.CategoryTheory.CechComplex.π K.U (structureSections X) 1 ![i, j]).hom
      (((structureCech X K).iCycles 1).hom (C.cycles v)) =
      rO ((hI i j).trans inf_le_right) (β j) - rO ((hI i j).trans inf_le_left) (β i) := by
    intro i j
    rw [← hb]
    have h := congrArg (fun φ => φ.hom b)
      (Stacks.CategoryTheory.CechComplex.d_zero_comp_π K.U (structureSections X) ![i, j])
    simp only [ModuleCat.hom_comp, ModuleCat.hom_sub, LinearMap.comp_apply,
      LinearMap.sub_apply] at h
    rw [h]
    simp only [β]
    erw [rO_rO, rO_rO]
    rfl
  have hε : ∀ {A B : (pullback X.hom (SquareZero.toBase k k)).Opens} (h : B ≤ A),
      rO h (epsilonSection X A) = epsilonSection X B := by
    intro A B h
    unfold epsilonSection
    rw [rO_rO]
  have hε2 : ∀ W, epsilonSection X W * epsilonSection X W = 0 := by
    intro W
    have h0 : (TrivSqZeroExt.inr (1 : k) : TrivSqZeroExt k k) * TrivSqZeroExt.inr 1 = 0 := by
      ext <;> simp
    unfold epsilonSection
    rw [← map_mul, ← map_mul, ← map_mul, h0, map_zero, map_zero, map_zero]
  have hov : ∀ i j, ((G.mulRight (SquareZero.toBase k k)
        ⟨(tangentPoint X G v).val, (tangentPoint X G v).property.1⟩).appLE (inter K.U ![i, j])
        (pullback.fst X.hom (SquareZero.toBase k k) ⁻¹ᵁ inter K.U ![i, j])
        (hle (inter K.U ![i, j]))).hom (rO (hI i j) (g.u i j)) =
      (1 + epsilonSection X (pullback.fst X.hom (SquareZero.toBase k k) ⁻¹ᵁ inter K.U ![i, j]) *
        (((pullback.fst X.hom (SquareZero.toBase k k)).app (inter K.U ![i, j])).hom
          (rO ((hI i j).trans inf_le_right) (β j)) -
          ((pullback.fst X.hom (SquareZero.toBase k k)).app (inter K.U ![i, j])).hom
            (rO ((hI i j).trans inf_le_left) (β i)))) *
        ((pullback.fst X.hom (SquareZero.toBase k k)).app (inter K.U ![i, j])).hom
          (rO (hI i j) (g.u i j)) := by
    intro i j
    have h := C.on_overlap v ![i, j]
    dsimp only at h
    rw [hc i j, map_sub] at h
    exact h
  obtain ⟨φ⟩ :=
    AbelianDeformPolarisationStabilizerProofs.nonempty_pullback_glueOfCocycle_iso_of_dual_coboundary
      (pullback.fst X.hom (SquareZero.toBase k k))
      (G.mulRight (SquareZero.toBase k k)
        ⟨(tangentPoint X G v).val, (tangentPoint X G v).property.1⟩)
      K.iSup_eq_top g (fun i => hle (K.U i)) (fun i j => hle (K.U i ⊓ K.U j)) (epsilonSection X) hε hε2 β
      (fun i j => inter K.U ![i, j]) hI hI' (fun i j => hle (inter K.U ![i, j])) hov
  exact Scheme.Modules.LocallyIsoOver.of_iso _
    ((Scheme.Modules.pullback _).mapIso eL.symm ≪≫ φ ≪≫ (Scheme.Modules.pullback _).mapIso eL)

theorem eq_zero_of_tangentPoint_factors_formallyUnramified_aux
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    {S : Scheme.{u}} (i : S ⟶ X.left) [FormallyUnramified (i ≫ X.hom)]
    (v : Lie X G) (lift : SquareZero.spec k k ⟶ S)
    (hlift : lift ≫ i = (tangentPoint X G v).val) :
    v = 0 := by
  have := AbelianDeformTangentPointZero.isClosedImmersion_basePoint (k := k)
  have hval : lift ≫ i ≫ X.hom = SquareZero.toBase k k := by
    rw [← Category.assoc, hlift, (tangentPoint X G v).property.1]
  have hconst : lift = SquareZero.toBase k k ≫ SquareZero.basePoint k k ≫ lift :=
    FormallyUnramified.hom_ext (SquareZero.basePoint k k)
      AbelianDeformTangentPointZero.isNilpotent_ker_basePoint (i ≫ X.hom)
      (by rw [SquareZero.basePoint_toBase_assoc])
      (by simp only [Category.assoc, hval, SquareZero.basePoint_toBase, Category.comp_id])
  have hv : (tangentPoint X G v).val = (tangentPoint X G 0).val := by
    rw [AbelianDeformTangentPointZero.tangentPoint_zero_val, ← hlift, hconst, Category.assoc,
      Category.assoc, hlift, (tangentPoint X G v).property.2]
  exact (tangentPoint X G).injective (Subtype.ext hv)

end HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation
