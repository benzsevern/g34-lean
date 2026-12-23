module

public import HodgeLean.Foundations.Algebraic.ConstantRankDefs
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.Topology.JacobsonSpace
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.Equiv
import Mathlib.Algebra.Category.Ring.Instances
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Lean.Util.CollectAxioms

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HodgeLean.Foundations.Algebraic

namespace HodgeLean.Foundations.Algebraic.ConstantRank

private theorem le_matrixRank_iff_exists_minor {K : Type} [Field K] {m n d : ℕ}
    (A : Matrix (Fin m) (Fin n) K) :
    d ≤ A.rank ↔ ∃ (rows : Fin d ↪ Fin m) (cols : Fin d ↪ Fin n),
      IsUnit (A.submatrix rows cols).det := by
  classical
  constructor
  · intro hd
    obtain ⟨ι, a, ha, hspan, hind⟩ := exists_linearIndependent' K A.col
    letI : Finite ι := Finite.of_injective a ha
    letI : Fintype ι := Fintype.ofFinite ι
    have hcard : Fintype.card ι = A.rank := by
      rw [A.rank_eq_finrank_span_cols, ← hspan]
      exact (Module.finrank_eq_card_basis (Module.Basis.span hind)).symm
    let idx : Fin d ↪ ι :=
      (Fin.castLEEmb (hcard.symm ▸ hd)).trans (Fintype.equivFin ι).symm.toEmbedding
    let cols : Fin d ↪ Fin n := idx.trans ⟨a, ha⟩
    have hind' : LinearIndependent K (A.col ∘ cols) := hind.comp idx idx.injective
    let B : Matrix (Fin d) (Fin m) K := Matrix.of fun i j => A j (cols i)
    have hB : ∀ v : Fin d → K, Matrix.vecMul v B = 0 → v = 0 := by
      intro v hv
      refine funext (Fintype.linearIndependent_iff.mp hind' v ?_)
      funext j
      have hj := congrFun hv j
      simpa only [Matrix.vecMul, dotProduct, B, Matrix.of_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Function.comp_apply, Matrix.col_apply, Pi.zero_apply] using hj
    obtain ⟨I, hI⟩ := f5sheaf_exists_isUnit_minor B hB
    let rows := (I.1.orderEmbOfFin I.2).toEmbedding
    refine ⟨rows, cols, ?_⟩
    rw [← Matrix.det_transpose]
    exact hI
  · rintro ⟨rows, cols, h⟩
    have hminor := Matrix.rank_of_det_ne_zero h.ne_zero
    rw [Fintype.card_fin] at hminor
    exact hminor ▸ A.rank_submatrix_le rows cols

private def residueSectionsField {X : Scheme.{0}} (x : X) :
    Field Γ(Spec (X.residueField x), ⊤) :=
  (MulEquiv.isField (Field.toIsField (X.residueField x))
    (Scheme.ΓSpecIso (X.residueField x)).commRingCatIsoToRingEquiv.toMulEquiv).toField

private def restrictAlongIso {X : Scheme.{0}} {U V : X.Opens} (h : U ≤ V) :
    Scheme.Modules.restrictFunctor U.ι ≅
      Scheme.Modules.restrictFunctor V.ι ⋙ Scheme.Modules.restrictFunctor (X.homOfLE h) :=
  Scheme.Modules.restrictFunctorCongr (X.homOfLE_ι h).symm ≪≫
    Scheme.Modules.restrictFunctorComp (X.homOfLE h) V.ι

private def restrictAlong {X : Scheme.{0}} {U V : X.Opens} (h : U ≤ V)
    (M : X.Modules) :
    M.restrict U.ι ≅ (M.restrict V.ι).restrict (X.homOfLE h) :=
  (restrictAlongIso h).app M

private def restrictTrivialization {X : Scheme.{0}} {U V : X.Opens} (h : U ≤ V)
    {M : X.Modules} {n : ℕ} (e : M.restrict V.ι ≅ f5sheaf_free V (Fin n)) :
    M.restrict U.ι ≅ f5sheaf_free U (Fin n) :=
  restrictAlong h M ≪≫ (Scheme.Modules.restrictFunctor (X.homOfLE h)).mapIso e ≪≫
    (f5sheaf_restrictFreeIso (X.homOfLE h) (Fin n)).symm

private abbrev topSections (X : Scheme.{0}) :=
  SheafOfModules.evaluation X.ringCatSheaf (Opposite.op ⊤)

private def freeTopEquiv (X : Scheme.{0}) (n : ℕ) :
    (topSections X).obj (f5sheaf_free X (Fin n)) ≃ₗ[Γ(X, ⊤)] (Fin n → Γ(X, ⊤)) := by
  classical
  let G := topSections X
  letI : G.Additive := by
    dsimp only [G, topSections, SheafOfModules.evaluation]
    infer_instance
  let p (i : Fin n) := (G.map (f5sheaf_freeProj (X := X) i)).hom
  let j (i : Fin n) := (G.map (f5sheaf_ιFree (X := X) i)).hom
  refine LinearEquiv.ofLinearMap (LinearMap.pi p) (∑ i, (j i).comp (LinearMap.proj i)) ?_ ?_
  · apply LinearMap.ext
    intro v
    funext l
    change p l ((∑ i, (j i).comp (LinearMap.proj i)) v) = v l
    have hs : (∑ i, (j i).comp (LinearMap.proj i)) v = ∑ i, j i (v i) :=
      LinearMap.sum_apply _ _ _
    rw [hs, map_sum, Finset.sum_eq_single l]
    · have h : G.map (f5sheaf_ιFree (X := X) l) ≫ G.map (f5sheaf_freeProj l) = 𝟙 _ :=
        (G.map_comp _ _).symm.trans
          ((congrArg G.map ((f5sheaf_ιFree_freeProj l l).trans (if_pos rfl))).trans (G.map_id _))
      exact congrArg (fun g => g.hom (v l)) h
    · intro i _ hi
      have h : G.map (f5sheaf_ιFree (X := X) i) ≫ G.map (f5sheaf_freeProj l) = 0 :=
        (G.map_comp _ _).symm.trans
          ((congrArg G.map ((f5sheaf_ιFree_freeProj i l).trans (if_neg hi))).trans (G.map_zero _ _))
      have hh : (p l).comp (j i) = 0 := congrArg (fun g => g.hom) h
      exact LinearMap.congr_fun hh (v i)
    · exact fun h => (h (Finset.mem_univ l)).elim
  · apply LinearMap.ext
    intro v
    have h : ∑ i : Fin n, G.map (f5sheaf_freeProj (X := X) i ≫ f5sheaf_ιFree i) = 𝟙 _ :=
      (G.map_sum _ _).symm.trans ((congrArg G.map f5sheaf_sum_freeProj).trans (G.map_id _))
    have hh : ∑ i : Fin n, G.map (f5sheaf_freeProj (X := X) i) ≫ G.map (f5sheaf_ιFree i) =
        𝟙 _ := (Finset.sum_congr rfl fun _ _ => (G.map_comp _ _).symm).trans h
    have hlin : ∑ i, (j i).comp (p i) = LinearMap.id := by
      have hv := congrArg (fun g => g.hom) hh
      rw [ModuleCat.hom_sum, ModuleCat.hom_id] at hv
      exact hv
    change (∑ i, (j i).comp (LinearMap.proj i)) (fun i => p i v) = v
    have hv := LinearMap.congr_fun hlin v
    simpa only [LinearMap.comp_apply, LinearMap.sum_apply,
      LinearMap.proj_apply, LinearMap.id_apply] using hv

private theorem freeTopEquiv_matHom {X : Scheme.{0}} {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) Γ(X, ⊤)) :
    Matrix.mulVecLin A =
      (freeTopEquiv X m).toLinearMap.comp
        (((topSections X).map (f5sheaf_matHom A)).hom.comp
          (freeTopEquiv X n).symm.toLinearMap) := by
  classical
  apply LinearMap.pi_ext
  intro j a
  ext l
  have h (i : Fin m) :
      f5sheaf_ιFree j ≫ f5sheaf_matHom A ≫ f5sheaf_freeProj i =
        f5sheaf_scal (A i j) := by
    rw [f5sheaf_ιFree_matHom_assoc, Preadditive.sum_comp]
    simp_rw [Category.assoc, f5sheaf_ιFree_freeProj]
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl, Category.comp_id]
    · intro b _ hb
      rw [if_neg hb, comp_zero]
    · exact fun hm => (hm (Finset.mem_univ i)).elim
  let G := topSections X
  have h' : G.map (f5sheaf_ιFree j) ≫ G.map (f5sheaf_matHom A) ≫
      G.map (f5sheaf_freeProj l) = G.map (f5sheaf_scal (A l j)) :=
    (congrArg (G.map (f5sheaf_ιFree j) ≫ ·) (G.map_comp _ _).symm).trans
      ((G.map_comp _ _).symm.trans (congrArg G.map (h l)))
  let z : Fin n → Γ(X, ⊤) := Pi.single j a
  have he : (freeTopEquiv X n).symm z =
      (G.map (f5sheaf_ιFree (X := X) j)).hom a := by
    let inc (i : Fin n) := (G.map (f5sheaf_ιFree (X := X) i)).hom
    change (∑ i, (inc i).comp (LinearMap.proj i)) z = inc j a
    have hs : (∑ i, (inc i).comp (LinearMap.proj i)) z = ∑ i, inc i (z i) :=
      LinearMap.sum_apply _ _ _
    rw [hs, Finset.sum_eq_single j]
    · have hz : z j = a := Pi.single_eq_same (M := fun _ : Fin n => Γ(X, ⊤)) j a
      exact congrArg (fun b : Γ(X, ⊤) => inc j b) hz
    · intro b _ hb
      have hz : z b = 0 := Pi.single_eq_of_ne (M := fun _ : Fin n => Γ(X, ⊤)) hb a
      exact (congrArg (fun c : Γ(X, ⊤) => inc b c) hz).trans (map_zero _)
    · exact fun hm => (hm (Finset.mem_univ j)).elim
  change (A.mulVec (Pi.single j a)) l =
    ((topSections X).map (f5sheaf_freeProj l)).hom
      (((topSections X).map (f5sheaf_matHom A)).hom ((freeTopEquiv X n).symm (Pi.single j a)))
  rw [he]
  have hscalar := congrArg (fun g => g.hom a) h'
  change _ = (f5sheaf_scal (A l j)).val.app (Opposite.op ⊤) a at hscalar
  rw [f5sheaf_scal_app] at hscalar
  have hmap : X.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op = 𝟙 _ :=
    X.presheaf.map_id _
  rw [hmap, CommRingCat.id_apply] at hscalar
  change ((topSections X).map (f5sheaf_freeProj l)).hom
    (((topSections X).map (f5sheaf_matHom A)).hom (((topSections X).map (f5sheaf_ιFree j)).hom a)) =
      a * A l j at hscalar
  rw [hscalar, Matrix.mulVec_single]
  exact mul_comm _ _

private theorem finrank_range_eq_of_square {R : Type} [CommRing R]
    {A B C D : ModuleCat R} (f : A ⟶ B) (g : C ⟶ D)
    (e : A ≅ C) (e' : B ≅ D) (h : f ≫ e'.hom = e.hom ≫ g) :
    Module.finrank R (LinearMap.range f.hom) =
      Module.finrank R (LinearMap.range g.hom) := by
  have h' : e'.toLinearEquiv.toLinearMap.comp f.hom =
      g.hom.comp e.toLinearEquiv.toLinearMap := congrArg (fun a => a.hom) h
  have hr := congrArg LinearMap.range h'
  rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top g.hom
    (LinearMap.range_eq_top.mpr e.toLinearEquiv.surjective)] at hr
  rw [← hr]
  exact (e'.toLinearEquiv.finrank_map_eq _).symm

private def residueChartMap {X U : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (x : U) :
    Spec (X.residueField (j x)) ⟶ U :=
  Spec.map (inv (j.residueFieldMap x)) ≫ U.fromSpecResidueField x

private theorem residueChartMap_comp {X U : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (x : U) :
    residueChartMap j x ≫ j = X.fromSpecResidueField (j x) := by
  rw [residueChartMap, Category.assoc, ← j.SpecMap_residueFieldMap_fromSpecResidueField,
    ← Category.assoc, ← Spec.map_comp, IsIso.hom_inv_id, Spec.map_id, Category.id_comp]

private def residueChartIso {X U : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (x : U) :
    Scheme.Modules.pullback (X.fromSpecResidueField (j x)) ≅
      Scheme.Modules.restrictFunctor j ⋙ Scheme.Modules.pullback (residueChartMap j x) :=
  eqToIso (congrArg Scheme.Modules.pullback (residueChartMap_comp j x).symm) ≪≫
    (Scheme.Modules.pullbackComp (residueChartMap j x) j).symm ≪≫
    Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback j).symm _

private theorem fibreImageRank_chart {X U : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    {E F : X.Modules} (f : E ⟶ F) {m n : ℕ}
    (e : E.restrict j ≅ f5sheaf_free U (Fin n)) (e' : F.restrict j ≅ f5sheaf_free U (Fin m))
    (x : U) :
    fibreImageRank f (j x) =
      (f5sheaf_matPullback (residueChartMap j x)
        (f5sheaf_matOf (e.inv ≫ (Scheme.Modules.restrictFunctor j).map f ≫ e'.hom))).rank := by
  let p := residueChartMap j x
  let P := Scheme.Modules.pullback p
  let G := topSections (Spec (X.residueField (j x)))
  let a := (Scheme.Modules.restrictFunctor j).map f
  let g := e.inv ≫ a ≫ e'.hom
  let A := f5sheaf_matOf g
  have ha : a ≫ e'.hom = e.hom ≫ g := by
    simp only [g, Iso.hom_inv_id_assoc]
  let b := f5sheaf_pullbackFreeIso p (Fin m)
  have hb' : P.map g ≫ b.hom =
      (f5sheaf_pullbackFreeIso p (Fin n)).hom ≫ f5sheaf_matHom (f5sheaf_matPullback p A) := by
    have hb := f5sheaf_pullback_matHom p A
    rw [show f5sheaf_matHom A = g from f5sheaf_matHom_matOf g] at hb
    exact hb
  let i := residueChartIso j x
  have hi := i.hom.naturality f
  change (Scheme.Modules.pullback _).map f ≫ i.hom.app F = i.hom.app E ≫ P.map a at hi
  have hmap {M N M' N' : (Spec (X.residueField (j x))).Modules}
      {u : M ⟶ N} {v : M' ⟶ N'} (c : M ≅ M') (c' : N ≅ N')
      (h : u ≫ c'.hom = c.hom ≫ v) :
      (G.map u) ≫ (G.mapIso c').hom = (G.mapIso c).hom ≫ G.map v := by
    exact (G.map_comp _ _).symm.trans ((congrArg G.map h).trans (G.map_comp _ _))
  have h₁ := finrank_range_eq_of_square (R := Γ(Spec (X.residueField (j x)), ⊤)) _ _ (G.mapIso (i.app E)) (G.mapIso (i.app F))
    (hmap (i.app E) (i.app F) hi)
  have ha' : P.map a ≫ (P.mapIso e').hom = (P.mapIso e).hom ≫ P.map g :=
    (P.map_comp _ _).symm.trans ((congrArg P.map ha).trans (P.map_comp _ _))
  have h₂ := finrank_range_eq_of_square (R := Γ(Spec (X.residueField (j x)), ⊤)) _ _ (G.mapIso (P.mapIso e)) (G.mapIso (P.mapIso e'))
    (hmap (P.mapIso e) (P.mapIso e') ha')
  have h₃ := finrank_range_eq_of_square (R := Γ(Spec (X.residueField (j x)), ⊤)) _ _ (G.mapIso (f5sheaf_pullbackFreeIso p (Fin n)))
    (G.mapIso b) (hmap (f5sheaf_pullbackFreeIso p (Fin n)) b hb')
  change Module.finrank _ (LinearMap.range (G.map ((Scheme.Modules.pullback _).map f)).hom) = _
  refine h₁.trans (h₂.trans (h₃.trans ?_))
  let Y := Spec (X.residueField (j x))
  let M := f5sheaf_matPullback p A
  let v := ((topSections Y).map (f5sheaf_matHom M)).hom
  let b₁ := freeTopEquiv Y n
  let b₂ := freeTopEquiv Y m
  change Module.finrank _ (LinearMap.range v) = M.rank
  have hv : M.mulVecLin = b₂.toLinearMap.comp (v.comp b₁.symm.toLinearMap) :=
    freeTopEquiv_matHom M
  have heq : LinearMap.range M.mulVecLin = (LinearMap.range v).map b₂.toLinearMap := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      exact ⟨v (b₁.symm z), LinearMap.mem_range_self _ _, LinearMap.congr_fun hv z |>.symm⟩
    · rintro _ ⟨w, ⟨z, rfl⟩, rfl⟩
      refine ⟨b₁ z, ?_⟩
      rw [LinearMap.congr_fun hv (b₁ z)]
      change b₂ (v (b₁.symm (b₁ z))) = b₂ (v z)
      rw [b₁.symm_apply_apply]
  rw [Matrix.rank, heq]
  exact (b₂.finrank_map_eq _).symm

private theorem mem_basicOpen_iff_isUnit_residueChartMap {X U : Scheme.{0}}
    (j : U ⟶ X) [IsOpenImmersion j] (x : U) (a : Γ(U, ⊤)) :
    x ∈ U.basicOpen a ↔ IsUnit ((residueChartMap j x).appTop a) := by
  let r := inv (j.residueFieldMap x)
  let e := Scheme.ΓSpecIso (X.residueField (j x))
  letI : IsLocalHom e.hom.hom := isLocalHom_of_isIso e.hom
  letI : IsLocalHom r.hom := isLocalHom_of_isIso r
  rw [← isUnit_map_iff e.hom.hom, ← CommRingCat.comp_apply]
  have h : (residueChartMap j x).appTop ≫ e.hom =
      (U.fromSpecResidueField x).appTop ≫ (Scheme.ΓSpecIso (U.residueField x)).hom ≫ r := by
    rw [residueChartMap, Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality]
  rw [h, ← Category.assoc, f5sheaf_residue_appTop, CommRingCat.comp_apply,
    isUnit_map_iff r.hom, CommRingCat.comp_apply, Scheme.mem_basicOpen U a x trivial]
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).symm.trans isUnit_iff_ne_zero.symm

private theorem fibreImageRank_open {X : Scheme.{0}} {E F : X.Modules} (f : E ⟶ F)
    (hE : FiniteLocallyFree E) (hF : FiniteLocallyFree F) (d : ℕ) :
    IsOpen (Set.ofPred fun x => d ≤ fibreImageRank f x) := by
  classical
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨V, n, hxV, ⟨e⟩⟩ := hE x
  obtain ⟨W, m, hxW, ⟨e'⟩⟩ := hF x
  let U := V ⊓ W
  let u := restrictTrivialization (U := U) inf_le_left e
  let v := restrictTrivialization (U := U) inf_le_right e'
  let A := f5sheaf_matOf (u.inv ≫ (Scheme.Modules.restrictFunctor U.ι).map f ≫ v.hom)
  let xU : U.toScheme := ⟨x, Set.mem_inter hxV hxW⟩
  have chart (y : U.toScheme) :
      d ≤ fibreImageRank f (U.ι y) ↔
        ∃ (rows : Fin d ↪ Fin m) (cols : Fin d ↪ Fin n),
          y ∈ U.toScheme.basicOpen (A.submatrix rows cols).det := by
    rw [fibreImageRank_chart U.ι f u v y]
    let Y := Spec (X.residueField (U.ι y))
    letI : Field Γ(Y, ⊤) :=
      residueSectionsField (U.ι y)
    have h := le_matrixRank_iff_exists_minor (d := d)
      (f5sheaf_matPullback (residueChartMap U.ι y) A)
    refine h.trans ?_
    refine exists_congr fun rows => exists_congr fun cols => ?_
    rw [mem_basicOpen_iff_isUnit_residueChartMap U.ι]
    have hdet :
        ((residueChartMap U.ι y).appTop (A.submatrix rows cols).det) =
          ((f5sheaf_matPullback (residueChartMap U.ι y) A).submatrix rows cols).det :=
      RingHom.map_det ((residueChartMap U.ι y).appTop.hom) (A.submatrix rows cols)
    exact (congrArg IsUnit hdet).symm.to_iff
  obtain ⟨rows, cols, hxminor⟩ := (chart xU).mp hx
  refine ⟨U.ι '' (U.toScheme.basicOpen (A.submatrix rows cols).det : Set U.toScheme),
    ?_, U.ι.isOpenEmbedding.isOpenMap _ (U.toScheme.basicOpen _).isOpen, ⟨xU, hxminor, rfl⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (chart y).mpr ⟨rows, cols, hy⟩

private theorem matrix_eq_mul_of_rank {K : Type} [Field K] {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (C : Matrix (Fin m) (Fin k) K)
    (L : Matrix (Fin n) (Fin k) K) (R : Matrix (Fin k) (Fin m) K)
    (hC : A * L = C) (hR : R * C = 1) (hrank : A.rank = k) :
    C * (R * A) = A := by
  have hc : Function.Injective C.mulVecLin := by
    have h : R.mulVecLin.comp C.mulVecLin = LinearMap.id := by
      rw [← Matrix.mulVecLin_mul, hR, Matrix.mulVecLin_one]
    exact (show Function.LeftInverse R.mulVecLin C.mulVecLin from LinearMap.congr_fun h).injective
  have hle : LinearMap.range C.mulVecLin ≤ LinearMap.range A.mulVecLin := by
    rintro _ ⟨z, rfl⟩
    exact ⟨L.mulVecLin z, LinearMap.congr_fun (Matrix.mulVecLin_mul A L) z |>.symm.trans
      (congrArg (fun B => B.mulVecLin z) hC)⟩
  have heq := Submodule.eq_of_le_of_finrank_le hle (by
    rw [← Matrix.rank, hrank, LinearMap.finrank_range_of_inj hc, Module.finrank_fin_fun])
  have h : (C * (R * A)).mulVecLin = A.mulVecLin := by
    apply LinearMap.ext
    intro v
    obtain ⟨w, hw⟩ : A.mulVecLin v ∈ LinearMap.range C.mulVecLin :=
      heq.symm ▸ LinearMap.mem_range_self _ _
    have hi : R.mulVecLin.comp C.mulVecLin = LinearMap.id := by
      rw [← Matrix.mulVecLin_mul, hR, Matrix.mulVecLin_one]
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul]
    change C.mulVecLin (R.mulVecLin (A.mulVecLin v)) = A.mulVecLin v
    rw [← hw]
    exact congrArg C.mulVecLin (LinearMap.congr_fun hi w)
  apply Matrix.ext
  intro i j
  have h' := congrArg (fun g : (Fin n → K) →ₗ[K] (Fin m → K) =>
    g (Pi.single j 1) i) h
  simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply] using h'

private theorem matrix_submatrix_factor {X U : Scheme.{0}} [IsReduced U]
    (jU : U ⟶ X) [IsOpenImmersion jU] {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) Γ(U, ⊤)) (rows : Fin k ↪ Fin m) (cols : Fin k ↪ Fin n)
    (hu : IsUnit (A.submatrix rows cols).det)
    (hrank : ∀ y : U, (f5sheaf_matPullback (residueChartMap jU y) A).rank = k) :
    ∃ (C : Matrix (Fin m) (Fin k) Γ(U, ⊤)) (D : Matrix (Fin k) (Fin n) Γ(U, ⊤))
      (L : Matrix (Fin n) (Fin k) Γ(U, ⊤)) (R : Matrix (Fin k) (Fin m) Γ(U, ⊤)),
      D * L = 1 ∧ R * C = 1 ∧ C * D = A := by
  classical
  let B := A.submatrix rows cols
  let C := A.submatrix id cols
  let L := (1 : Matrix (Fin n) (Fin n) Γ(U, ⊤)).submatrix id cols
  let P := (1 : Matrix (Fin m) (Fin m) Γ(U, ⊤)).submatrix rows id
  let R := B⁻¹ * P
  let D := R * A
  have hC : A * L = C := Matrix.mul_submatrix_one (Equiv.refl _) _ _
  have hB : P * C = B := Matrix.one_submatrix_mul _ (Equiv.refl _) _
  have hR : R * C = 1 := by
    change (B⁻¹ * P) * C = 1
    rw [Matrix.mul_assoc, hB, Matrix.nonsing_inv_mul B hu]
  have hD : D * L = 1 := by
    change (R * A) * L = 1
    rw [Matrix.mul_assoc, hC, hR]
  refine ⟨C, D, L, R, hD, hR, ?_⟩
  apply sub_eq_zero.mp
  ext i j
  apply eq_zero_of_basicOpen_eq_bot
  apply bot_unique
  intro y hy
  let Y := Spec (X.residueField (jU y))
  let φ := (residueChartMap jU y).appTop.hom
  letI : Field Γ(Y, ⊤) := residueSectionsField (jU y)
  have hCy : A.map φ * L.map φ = C.map φ := by
    exact Matrix.map_mul.symm.trans (congrArg (fun B => B.map φ) hC)
  have hRy : R.map φ * C.map φ = 1 := by
    have hOne : (1 : Matrix (Fin k) (Fin k) Γ(U, ⊤)).map φ = 1 :=
      Matrix.map_one (fun z : Γ(U, ⊤) => φ z) φ.map_zero φ.map_one
    exact Matrix.map_mul.symm.trans ((congrArg (fun M => M.map φ) hR).trans hOne)
  have hy' := matrix_eq_mul_of_rank (A.map φ) (C.map φ) (L.map φ) (R.map φ)
    hCy hRy (hrank y)
  have hCD : (C * D).map φ = A.map φ := by
    change (C * (R * A)).map φ = _
    rw [Matrix.map_mul, Matrix.map_mul]
    exact hy'
  have hzero : φ ((C * D - A) i j) = 0 := by
    rw [Matrix.sub_apply, map_sub, sub_eq_zero]
    exact congrFun (congrFun hCD i) j
  have hunit := (mem_basicOpen_iff_isUnit_residueChartMap jU y _).mp hy
  rw [show (residueChartMap jU y).appTop ((C * D - A) i j) = 0 from hzero] at hunit
  exact not_isUnit_zero hunit

private theorem split_image_on_chart {X U : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    {E F : X.Modules} (f : E ⟶ F) {k : ℕ}
    (q : E.restrict j ⟶ f5sheaf_free U (Fin k))
    (i : f5sheaf_free U (Fin k) ⟶ F.restrict j)
    (l : f5sheaf_free U (Fin k) ⟶ E.restrict j)
    (r : F.restrict j ⟶ f5sheaf_free U (Fin k))
    (hl : l ≫ q = 𝟙 _) (hr : i ≫ r = 𝟙 _)
    (hf : q ≫ i = (Scheme.Modules.restrictFunctor j).map f) :
    ∃ e : (image f).restrict j ≅ f5sheaf_free U (Fin k),
      (Scheme.Modules.restrictFunctor j).map (image.ι f) ≫ r ≫ e.inv = 𝟙 _ := by
  let J := Scheme.Modules.restrictFunctor j
  letI : IsSplitEpi q := ⟨⟨l, hl⟩⟩
  letI : IsSplitMono i := ⟨⟨r, hr⟩⟩
  let g := J.map f
  let I₁ : StrongEpiMonoFactorisation g :=
    { I := (image f).restrict j
      m := J.map (image.ι f)
      e := J.map (factorThruImage f)
      fac := (J.map_comp _ _).symm.trans (congrArg J.map (image.fac f))
      e_strong_epi := strongEpi_of_epi _ }
  let I₂ : StrongEpiMonoFactorisation g :=
    { I := f5sheaf_free U (Fin k)
      m := i
      e := q
      fac := hf
      e_strong_epi := strongEpi_of_epi _ }
  let e := IsImage.isoExt I₁.toMonoIsImage I₂.toMonoIsImage
  have he : e.hom ≫ i = J.map (image.ι f) := IsImage.isoExt_hom_m _ _
  refine ⟨e, ?_⟩
  rw [← he, Category.assoc, ← Category.assoc i, hr, Category.id_comp, Iso.hom_inv_id]

private theorem fibreKernel_of_split_chart {X U : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    {E Q F : X.Modules} (q : E ⟶ Q) (i : Q ⟶ F)
    (r : F.restrict j ⟶ Q.restrict j)
    (hr : (Scheme.Modules.restrictFunctor j).map i ≫ r = 𝟙 _) (x : U) :
    LinearMap.ker (fibreLinearMap q (j x)) =
      LinearMap.ker (fibreLinearMap (q ≫ i) (j x)) := by
  let P := Scheme.Modules.pullback (X.fromSpecResidueField (j x))
  let B := Scheme.Modules.restrictFunctor j ⋙ Scheme.Modules.pullback (residueChartMap j x)
  let G := topSections (Spec (X.residueField (j x)))
  let t := residueChartIso j x
  let K := Scheme.Modules.pullback (residueChartMap j x)
  have hr' : B.map i ≫ K.map r = 𝟙 _ :=
    (K.map_comp _ _).symm.trans ((congrArg K.map hr).trans (K.map_id _))
  have hs : P.map i ≫ (t.hom.app F ≫ K.map r ≫ t.inv.app Q) = 𝟙 _ := by
    rw [← Category.assoc, t.hom.naturality, Category.assoc, ← Category.assoc (B.map i),
      hr', Category.id_comp, t.hom_inv_id_app]
  have ht : G.map (P.map i) ≫ G.map (t.hom.app F ≫ K.map r ≫ t.inv.app Q) = 𝟙 _ :=
    (G.map_comp _ _).symm.trans ((congrArg G.map hs).trans (G.map_id _))
  have hi : LinearMap.ker (fibreLinearMap i (j x)) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (fun a b hab => by
      have ha := congrArg (fun g => g.hom a) ht
      have hb := congrArg (fun g => g.hom b) ht
      let r' := (G.map (t.hom.app F ≫ K.map r ≫ t.inv.app Q)).hom
      change r' ((fibreLinearMap i (j x)) a) = a at ha
      change r' ((fibreLinearMap i (j x)) b) = b at hb
      rw [hab] at ha
      exact ha.symm.trans hb)
  have hf := (P ⋙ G).map_comp q i
  change _ = ((P ⋙ G).map q) ≫ ((P ⋙ G).map i) at hf
  have hcomp : fibreLinearMap (q ≫ i) (j x) =
      (fibreLinearMap i (j x)).comp (fibreLinearMap q (j x)) :=
    congrArg (fun v => v.hom) hf
  exact ((congrArg LinearMap.ker hcomp).trans (LinearMap.ker_comp_of_ker_eq_bot _ hi)).symm


private theorem split_image_near {X : Scheme.{0}} [IsReduced X] {E F : X.Modules}
    (f : E ⟶ F) (k : ℕ) (hE : FiniteLocallyFree E) (hF : FiniteLocallyFree F)
    (hrank : ∀ x : X, fibreImageRank f x = k) (x : X) :
    ∃ (U : X.Opens), x ∈ U ∧
      Nonempty ((image f).restrict U.ι ≅ f5sheaf_free U (Fin k)) ∧
      ∃ r : F.restrict U.ι ⟶ (image f).restrict U.ι,
        (Scheme.Modules.restrictFunctor U.ι).map (image.ι f) ≫ r = 𝟙 _ := by
  classical
  obtain ⟨V, n, hxV, ⟨e⟩⟩ := hE x
  obtain ⟨W, m, hxW, ⟨e'⟩⟩ := hF x
  let U := V ⊓ W
  let u := restrictTrivialization (U := U) inf_le_left e
  let v := restrictTrivialization (U := U) inf_le_right e'
  let F₀ := Scheme.Modules.restrictFunctor U.ι
  let g := u.inv ≫ F₀.map f ≫ v.hom
  let A := f5sheaf_matOf g
  let xU : U.toScheme := ⟨x, Set.mem_inter hxV hxW⟩
  letI := residueSectionsField (U.ι xU)
  have h := (hrank (U.ι xU)).symm.trans (fibreImageRank_chart U.ι f u v xU)
  obtain ⟨rows, cols, hminor⟩ :=
    (le_matrixRank_iff_exists_minor (d := k) _).mp h.le
  let a := (A.submatrix rows cols).det
  have hxminor : xU ∈ U.toScheme.basicOpen a := by
    apply (mem_basicOpen_iff_isUnit_residueChartMap U.ι xU a).mpr
    rw [show (residueChartMap U.ι xU).appTop a =
      ((residueChartMap U.ι xU).appTop.hom.mapMatrix (A.submatrix rows cols)).det
      from RingHom.map_det _ _]
    exact hminor
  let T := U.ι ''ᵁ U.toScheme.basicOpen a
  have hxT : x ∈ T := U.mem_ι_image_iff.mpr hxminor
  let hTU : T ≤ U := U.ι_image_le _
  let j := X.homOfLE hTU
  let J := Scheme.Modules.restrictFunctor j
  let F₁ := Scheme.Modules.restrictFunctor T.ι
  let u₁ := restrictTrivialization hTU u
  let v₁ := restrictTrivialization hTU v
  let A₁ := f5sheaf_matPullback j A
  have hunit : IsUnit (A₁.submatrix rows cols).det := by
    have hd : j.appTop a = (A₁.submatrix rows cols).det :=
      RingHom.map_det j.appTop.hom (A.submatrix rows cols)
    rw [← hd]
    apply T.toScheme.toRingedSpace.isUnit_of_isUnit_germ ⊤
    intro y hy
    apply (T.toScheme.mem_basicOpen (j.appTop a) y hy).mp
    rw [← Scheme.preimage_basicOpen_top]
    change j y ∈ U.toScheme.basicOpen a
    have hyT : (T.ι y) ∈ T := y.property
    rw [← X.homOfLE_ι hTU] at hyT
    exact U.mem_ι_image_iff.mp hyT
  have hMat : f5sheaf_matHom A₁ = u₁.inv ≫ F₁.map f ≫ v₁.hom := by
    have ha := f5sheaf_restrict_matHom j A
    rw [show f5sheaf_matHom A = g from f5sheaf_matHom_matOf g] at ha
    have hnat : F₁.map f ≫ (restrictAlong hTU F).hom =
        (restrictAlong hTU E).hom ≫ J.map (F₀.map f) :=
      (restrictAlongIso hTU).hom.naturality f
    have hg : J.map g = J.map u.inv ≫ J.map (F₀.map f) ≫ J.map v.hom :=
      (J.map_comp _ _).trans (congrArg (J.map u.inv ≫ ·) (J.map_comp _ _))
    symm
    simp only [u₁, v₁, restrictTrivialization, Iso.trans_inv, Iso.trans_hom, Functor.mapIso_inv,
      Functor.mapIso_hom, Category.assoc]
    rw [reassoc_of% hnat, Iso.inv_hom_id_assoc, ← reassoc_of% hg]
    change (f5sheaf_restrictFreeIso j (Fin n)).hom ≫ J.map g ≫
      (f5sheaf_restrictFreeIso j (Fin m)).inv = f5sheaf_matHom A₁
    have hb := congrArg (fun a => a ≫ (f5sheaf_restrictFreeIso j (Fin m)).inv) ha
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using hb
  have hr : ∀ y : T.toScheme, (f5sheaf_matPullback (residueChartMap T.ι y) A₁).rank = k := by
    intro y
    have hy := fibreImageRank_chart T.ι f u₁ v₁ y
    have hm := congrArg f5sheaf_matOf hMat
    rw [f5sheaf_matOf_matHom] at hm
    rw [hm, ← hy, hrank]
  obtain ⟨C, D, L, R, hD, hR, hCD⟩ := matrix_submatrix_factor T.ι A₁ rows cols hunit hr
  let q := u₁.hom ≫ f5sheaf_matHom D
  let i := f5sheaf_matHom C ≫ v₁.inv
  let l := f5sheaf_matHom L ≫ u₁.inv
  let r := v₁.hom ≫ f5sheaf_matHom R
  have hl : l ≫ q = 𝟙 _ := by
    simp only [l, q, Category.assoc, Iso.inv_hom_id_assoc,
      f5sheaf_matHom_comp, hD, f5sheaf_matHom_one]
  have hi : i ≫ r = 𝟙 _ := by
    simp only [i, r, Category.assoc, Iso.inv_hom_id_assoc,
      f5sheaf_matHom_comp, hR, f5sheaf_matHom_one]
  have hf : q ≫ i = F₁.map f := by
    calc
      q ≫ i = u₁.hom ≫ (f5sheaf_matHom D ≫ f5sheaf_matHom C) ≫ v₁.inv := by
        simp only [q, i, Category.assoc]
      _ = u₁.hom ≫ f5sheaf_matHom A₁ ≫ v₁.inv := by
        rw [f5sheaf_matHom_comp, hCD]
      _ = F₁.map f := by
        rw [hMat]
        simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  obtain ⟨eT, heT⟩ := split_image_on_chart T.ι f q i l r hl hi hf
  exact ⟨T, hxT, ⟨eT⟩, r ≫ eT.inv, heT⟩

private theorem nat_eq_of_open_rank_loci {T : Type} [TopologicalSpace T] [JacobsonSpace T]
    (rank : T → ℕ) (k : ℕ)
    (hopen : ∀ d : ℕ, IsOpen (Set.ofPred fun x => d ≤ rank x))
    (hclosed : ∀ x : T, IsClosed ({x} : Set T) → rank x = k) (x : T) : rank x = k := by
  apply le_antisymm
  · by_contra! hx
    have hne : (Set.ofPred fun y : T => k + 1 ≤ rank y).Nonempty := ⟨x, hx⟩
    obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints hne (hopen (k + 1)).isLocallyClosed
    have hy' : k + 1 ≤ rank y := hy
    rw [hclosed y hyc] at hy'
    exact Nat.not_succ_le_self k hy'
  · by_contra! hx
    have hne : (Set.ofPred fun y : T => k ≤ rank y)ᶜ.Nonempty := ⟨x, Nat.not_le.mpr hx⟩
    obtain ⟨y, hy, hyc⟩ :=
      nonempty_inter_closedPoints hne (hopen k).isClosed_compl.isLocallyClosed
    have hy' : ¬ k ≤ rank y := hy
    exact hy' (hclosed y hyc).ge

theorem fibreImageRank_eq_of_closedPoints_aux
    {X : Scheme.{0}} [JacobsonSpace X] {E F : X.Modules} (f : E ⟶ F) (k : ℕ)
    (hE : FiniteLocallyFree E) (hF : FiniteLocallyFree F)
    (hclosed : ∀ x : X, IsClosed ({x} : Set X) → fibreImageRank f x = k) :
    ∀ x : X, fibreImageRank f x = k := by
  exact nat_eq_of_open_rank_loci (fibreImageRank f) k (fibreImageRank_open f hE hF) hclosed

theorem exists_imageQuotient_of_fibreImageRank_aux
    {X : Scheme.{0}} [IsReduced X] {E F : X.Modules} (f : E ⟶ F) (k : ℕ)
    (hE : FiniteLocallyFree E) (hF : FiniteLocallyFree F)
    (hrank : ∀ x : X, fibreImageRank f x = k) :
    ∃ (Q : X.Modules) (q : E ⟶ Q) (i : Q ⟶ F),
      Epi q ∧ Mono i ∧ q ≫ i = f ∧ f5_IsLocallyFreeOfRank k Q ∧
        ∀ x : X, LinearMap.ker (fibreLinearMap q x) = LinearMap.ker (fibreLinearMap f x) := by
  refine ⟨image f, factorThruImage f, image.ι f, inferInstance, inferInstance, image.fac f, ?_, ?_⟩
  · intro x
    obtain ⟨U, hx, he, _⟩ := split_image_near f k hE hF hrank x
    exact ⟨U, hx, he⟩
  · intro x
    obtain ⟨U, hx, _, r, hr⟩ := split_image_near f k hE hF hrank x
    have he := fibreKernel_of_split_chart U.ι (factorThruImage f) (image.ι f) r hr ⟨x, hx⟩
    rw [image.fac] at he
    exact he

#eval show Lean.CoreM Unit from do
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  for target in [``fibreImageRank_eq_of_closedPoints_aux, ``exists_imageQuotient_of_fibreImageRank_aux] do
    let dependencies ← Lean.collectAxioms target
    for dependency in dependencies do
      unless allowed.contains dependency do
        throwError "{target}: forbidden dependency {dependency}"

end HodgeLean.Foundations.Algebraic.ConstantRank
