module

public import HodgeLean.Foundations.Library.BaseChange.KoszulContractionStepsDefs
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheaf
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorPowers
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorWithFrame
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Sections.SectionsGluing
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-! # The coordinate maps `𝒪(e) ⟶ 𝒪(e + 1)` on projective space

`twistingCoordinateMaps_holds`: the body of `TwistingCoordinateMaps`. For a global section `s` of
`L`, `tensorSectionHom F s : F ⟶ F ⊗ L` sends a section `m` over `V` to `m ⊗ s|_V`
(`Scheme.Modules.tensorSections`). Two such maps commute once `s` and `t` are, on the members of an
open cover, multiples of one common section (`tensorSectionHom_comm_of_cover`); on projective
space the coordinate sections `Xₗ` are the multiples `(Xₗ / Xᵢ) • Xᵢ` on the standard chart `D₊(Xᵢ)`.
Over an open on which `s` is a frame, `tensorSectionHom F s` is bijective on sections, so its
pullback along the inclusion is an isomorphism (`isIso_pullback_map_tensorSectionHom`).
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry

open HodgeLean.Foundations.Library.BaseChange.KoszulContractionSteps (TwistingCoordinateMaps)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.BaseChange.TwistingCoordinateTensorMaps

universe u

section General

variable {X : Scheme.{u}} {L : X.Modules}

/-- Restricting a section twice is restricting it once. -/
theorem map_homOfLE_map_homOfLE (M : X.Modules) {U V W : X.Opens} (hVU : V ≤ U) (hWV : W ≤ V)
    (s : Γ(M, U)) :
    M.presheaf.map (homOfLE hWV).op (M.presheaf.map (homOfLE hVU).op s) =
      M.presheaf.map (homOfLE (hWV.trans hVU)).op s := by
  change (M.presheaf.map (homOfLE hVU).op ≫ M.presheaf.map (homOfLE hWV).op) s = _
  rw [← Functor.map_comp]
  rfl

/-- Tensoring twice with multiples of one section does not depend on the order of the scalars. -/
theorem tensorSections_smul_smul_comm {F : X.Modules} {W : X.Opens} (m : Γ(F, W))
    (σ : Γ(L, W)) (a b : Γ(X, W)) :
    Scheme.Modules.tensorSections (Scheme.Modules.tensorSections m (a • σ)) (b • σ) =
      Scheme.Modules.tensorSections (Scheme.Modules.tensorSections m (b • σ)) (a • σ) := by
  simp only [Scheme.Modules.tensorSections_smul_right, Scheme.Modules.tensorSections_smul_left,
    smul_smul]
  rw [mul_comm]

/-- Tensoring with a global section `s` of `L`: a section `m` over `V` goes to `m ⊗ s|_V`. -/
def tensorSectionHom (F : X.Modules) (s : Γ(L, ⊤)) : F ⟶ F ⊗ L :=
  ⟨{ app := fun V => by
       change ModuleCat.of Γ(X, V.unop) Γ(F, V.unop) ⟶
         ModuleCat.of Γ(X, V.unop) Γ(F ⊗ L, V.unop)
       exact ModuleCat.ofHom
         { toFun := fun m => Scheme.Modules.tensorSections m
             (L.presheaf.map (homOfLE (le_top : V.unop ≤ ⊤)).op s)
           map_add' := fun m m' => Scheme.Modules.tensorSections_add_left m m' _
           map_smul' := fun r m => Scheme.Modules.tensorSections_smul_left r m _ }
     naturality := fun {V V'} f => by
       apply ModuleCat.hom_ext
       apply LinearMap.ext
       intro m
       let m' : Γ(F, V.unop) := m
       have hmap := Scheme.Modules.map_tensorSections f.unop m'
         (L.presheaf.map (homOfLE (le_top : V.unop ≤ ⊤)).op s)
       have hres : L.presheaf.map f.unop.op
           (L.presheaf.map (homOfLE (le_top : V.unop ≤ ⊤)).op s) =
         L.presheaf.map (homOfLE (le_top : V'.unop ≤ ⊤)).op s := by
         change (L.presheaf.map (homOfLE (le_top : V.unop ≤ ⊤)).op ≫
           L.presheaf.map f.unop.op) s = _
         rw [← Functor.map_comp]
         rfl
       exact (congrArg (Scheme.Modules.tensorSections (F.presheaf.map f.unop.op m'))
         hres).symm.trans hmap.symm }⟩

/-- On sections over `V`, `tensorSectionHom F s` is `m ↦ m ⊗ s|_V`. -/
theorem tensorSectionHom_app (F : X.Modules) (s : Γ(L, ⊤)) (V : X.Opens) (m : Γ(F, V)) :
    (tensorSectionHom F s).app V m =
      Scheme.Modules.tensorSections m (L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s) :=
  rfl

/-- Two tensor-section maps commute when, on the members of an open cover, both sections are
multiples of one common section. -/
theorem tensorSectionHom_comm_of_cover (F : X.Modules) (s t : Γ(L, ⊤)) {ι : Type u}
    (U : ι → X.Opens) (hU : ⨆ i, U i = ⊤) (σ : ∀ i, Γ(L, U i)) (a b : ∀ i, Γ(X, U i))
    (hs : ∀ i, L.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op s = a i • σ i)
    (ht : ∀ i, L.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op t = b i • σ i) :
    tensorSectionHom F s ≫ tensorSectionHom (F ⊗ L) t =
      tensorSectionHom F t ≫ tensorSectionHom (F ⊗ L) s := by
  refine Scheme.Modules.hom_ext _ _ fun V => ?_
  ext m
  change Scheme.Modules.tensorSections
      (Scheme.Modules.tensorSections m (L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s))
      (L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op t) =
    Scheme.Modules.tensorSections
      (Scheme.Modules.tensorSections m (L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op t))
      (L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s)
  have hcover : V ≤ ⨆ i, V ⊓ U i :=
    le_of_eq (by rw [← inf_iSup_eq, hU, inf_top_eq])
  refine (Scheme.Modules.eq_of_forall_map_homOfLE_eq_and_exists_of_compatible ((F ⊗ L) ⊗ L)
    (fun i => V ⊓ U i) V (fun _ => inf_le_left) hcover).1 _ _ fun i => ?_
  have hres : ∀ (u : Γ(L, ⊤)) (c : Γ(X, U i)),
      L.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op u = c • σ i →
      L.presheaf.map (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op
          (L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op u) =
        X.presheaf.map (homOfLE (inf_le_right : V ⊓ U i ≤ U i)).op c •
          L.presheaf.map (homOfLE (inf_le_right : V ⊓ U i ≤ U i)).op (σ i) := by
    intro u c hu
    rw [map_homOfLE_map_homOfLE, ← Scheme.Modules.map_smul, ← hu, map_homOfLE_map_homOfLE]
  rw [Scheme.Modules.map_homOfLE_tensorSections, Scheme.Modules.map_homOfLE_tensorSections,
    Scheme.Modules.map_homOfLE_tensorSections, Scheme.Modules.map_homOfLE_tensorSections,
    hres s (a i) (hs i), hres t (b i) (ht i)]
  exact tensorSections_smul_smul_comm _ _ _ _

/-- Over an open `U` on which the global section `s` is a frame, the pullback of
`tensorSectionHom F s` along the inclusion of `U` is an isomorphism. -/
theorem isIso_pullback_map_tensorSectionHom (F : X.Modules) {s : Γ(L, ⊤)} {U : X.Opens}
    (hs : Scheme.Modules.IsFrameOn s U) :
    IsIso ((Scheme.Modules.pullback U.ι).map (tensorSectionHom F s)) := by
  have h : IsIso ((Scheme.Modules.restrictFunctor U.ι).map (tensorSectionHom F s)) := by
    rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
    intro W
    change IsIso ((tensorSectionHom F s).app (U.ι ''ᵁ W))
    have hle : U.ι ''ᵁ W ≤ U := (U.ι.image_le_opensRange W).trans_eq U.opensRange_ι
    exact (ConcreteCategory.isIso_iff_bijective _).2
      (hs.bijective_tensorSections F le_top hle)
  exact (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback U.ι) _).1 h

end General

section Projective

variable (k : Type u) [CommRing k] (n : ℕ)

/-- The coordinate map `𝒪(e) ⟶ 𝒪(e + 1)`: tensoring with the coordinate section `Xₗ`. -/
def twistingCoordinateMap (l : Fin (n + 1)) (e : ℕ) :
    (ProjSpace.twistingSheaf k n).tensorPow e ⟶ (ProjSpace.twistingSheaf k n).tensorPow (e + 1) :=
  tensorSectionHom ((ProjSpace.twistingSheaf k n).tensorPow e)
    (ProjSpace.twistingCoordinateSection k n l)

/-- The coordinate maps commute: on `D₊(Xᵢ)` both coordinate sections are multiples of `Xᵢ`. -/
theorem twistingCoordinateMap_comm (l m : Fin (n + 1)) (e : ℕ) :
    twistingCoordinateMap k n l e ≫ twistingCoordinateMap k n m (e + 1) =
      twistingCoordinateMap k n m e ≫ twistingCoordinateMap k n l (e + 1) :=
  tensorSectionHom_comm_of_cover ((ProjSpace.twistingSheaf k n).tensorPow e)
    (ProjSpace.twistingCoordinateSection k n l) (ProjSpace.twistingCoordinateSection k n m)
    (ProjSpace.twistingCover k n) (ProjSpace.iSup_twistingCover k n)
    (fun i => (ProjSpace.twistingSheaf k n).presheaf.map
      (homOfLE (le_top : ProjSpace.standardOpen k n i.down ≤ ⊤)).op
      (ProjSpace.twistingCoordinateSection k n i.down))
    (fun i => ProjSpace.coordinateRatioSection k n i.down l)
    (fun i => ProjSpace.coordinateRatioSection k n i.down m)
    (fun i => (ProjSpace.coordinateRatioSection_smul_twistingCoordinateSection k n i.down l).symm)
    (fun i => (ProjSpace.coordinateRatioSection_smul_twistingCoordinateSection k n i.down m).symm)

/-- On the standard chart `D₊(Xₗ)` the coordinate map `Xₗ` is an isomorphism after pullback. -/
theorem isIso_pullback_map_twistingCoordinateMap (l : Fin (n + 1)) (e : ℕ) :
    IsIso ((Scheme.Modules.pullback (ProjSpace.standardOpen k n l).ι).map
      (twistingCoordinateMap k n l e)) :=
  isIso_pullback_map_tensorSectionHom _ (ProjSpace.isFrameOn_twistingCoordinateSection k n l)

/-- Every point of projective space lies in a standard chart `D₊(Xₗ)`. -/
theorem exists_mem_standardOpen
    (y : Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) :
    ∃ l : Fin (n + 1), y ∈ ProjSpace.standardOpen k n l := by
  have hy : y ∈ ⨆ i, ProjSpace.twistingCover k n i := by
    rw [ProjSpace.iSup_twistingCover k n]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  exact ⟨i.down, hi⟩

end Projective

/-- On standard projective space over a field the coordinate maps `Xₗ : 𝒪(e) ⟶ 𝒪(e + 1)` commute,
and near every point one of them is an isomorphism after pullback to an open. Source: Hartshorne,
Algebraic Geometry (GTM 52, 1977), §II.5 (the twisting sheaf `𝒪(1)` on `ℙⁿ`, generated by the global
sections `x₀, …, xₙ`, with `𝒪(1)|_{D₊(xᵢ)}` free on `xᵢ`), citation not checked against the text;
the map `Xₗ` is `m ↦ m ⊗ Xₗ`, and on `D₊(Xᵢ)` the identity `Xₗ = (Xₗ / Xᵢ) • Xᵢ` gives the
commutation. -/
theorem twistingCoordinateMaps_holds : TwistingCoordinateMaps.{u} := by
  intro k _ n
  refine ⟨twistingCoordinateMap k n, twistingCoordinateMap_comm k n, fun y => ?_⟩
  obtain ⟨l, hl⟩ := exists_mem_standardOpen k n y
  exact ⟨l, ProjSpace.standardOpen k n l, hl, isIso_pullback_map_twistingCoordinateMap k n l⟩

#print axioms twistingCoordinateMaps_holds

end HodgeLean.Foundations.Library.BaseChange.TwistingCoordinateTensorMaps
