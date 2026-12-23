module

public import HodgeLean.Foundations.Library.HigherDirectImage.IsotypicHomDefs
public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Limits.Types.Filtered

@[expose] public section

/-!
# `Hom_R(V, –)` commutes with stalks for a finitely presented `V` (unit C17, σ-projection step)

PAPER: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.472 (the σ-multiplicity of `R¹a_*K`, taken stalkwise).
Paper silent; standard source: Stacks Project, Tag 00HA (`Hom_R(V, –)` commutes with
filtered colimits for a finitely presented `V`), here for the filtered colimit defining a stalk.

For a presheaf `P` of `R`-modules on `X` and a finitely presented `R`-module `V`, the image under
`Hom_R(V, –)` of the colimit cocone defining the stalk `P_x` is again a colimit cocone
(`IsotypicStalk.isColimit_mapCocone`), so the stalk of `U ↦ Hom_R(V, P(U))` is `Hom_R(V, P_x)`
(`IsotypicStalk.stalk_iso`). The proof is elementwise:

* surjectivity (`exists_lift`): a presentation `R^m → R^n → V → 0` lifts the images of the basis
  vectors to sections over one neighbourhood (`exists_sections_of_germs`), and the finitely many
  relations vanish on a smaller one (`exists_res_eq_zero`);
* injectivity (`exists_res_comp_eq_zero`): a map whose germs vanish on a finite generating set
  vanishes on a neighbourhood.

General sheaf theory, no family or paper object.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace HodgeLean.Foundations.Library.SheafLocalSystem.IsotypicStalk

open HodgeLean.Foundations.Library.HigherDirectImage

variable {R : Type} [Ring R] {X : TopCat.{0}}

/-- Finitely many germs at `x` are germs of sections over one neighbourhood of `x`.
Source: Mathlib `TopCat.Presheaf.exists_germ_eq`, `TopCat.Presheaf.germ_res_apply`. -/
theorem exists_sections_of_germs (P : X.Presheaf (ModuleCat.{0} R)) (x : X) {ι : Type}
    [Finite ι] (t : ι → ToType (P.stalk x)) :
    ∃ (U : Opens X) (hx : x ∈ U) (s : ι → ToType (P.obj (op U))),
      ∀ i, P.germ U x hx (s i) = t i := by
  choose U hx s hs using fun i ↦ P.exists_germ_eq (t i)
  let W : Opens X := ⟨⋂ i, (U i : Set X), isOpen_iInter_of_finite fun i ↦ (U i).isOpen⟩
  have hWU : ∀ i, W ≤ U i := fun i ↦ Set.iInter_subset (fun i ↦ (U i : Set X)) i
  have hxW : x ∈ W := Set.mem_iInter.2 hx
  refine ⟨W, hxW, fun i ↦ P.map (homOfLE (hWU i)).op (s i), fun i ↦ ?_⟩
  rw [TopCat.Presheaf.germ_res_apply]
  exact hs i

/-- Finitely many sections with zero germ at `x` vanish on one neighbourhood of `x`.
Source: Mathlib `TopCat.Presheaf.germ_eq`. -/
theorem exists_res_eq_zero (P : X.Presheaf (ModuleCat.{0} R)) (x : X) {ι : Type} [Finite ι]
    {U : Opens X} (hx : x ∈ U) (s : ι → ToType (P.obj (op U)))
    (h : ∀ i, P.germ U x hx (s i) = 0) :
    ∃ (W : Opens X) (_ : x ∈ W) (hWU : W ≤ U), ∀ i, P.map (homOfLE hWU).op (s i) = 0 := by
  have h' : ∀ i, P.germ U x hx (s i) = P.germ U x hx 0 := fun i ↦ by rw [h i, map_zero]
  choose W hxW iU iV hW using fun i ↦ P.germ_eq x hx hx (s i) 0 (h' i)
  let N : Opens X := ⟨(U : Set X) ∩ ⋂ i, (W i : Set X),
    U.isOpen.inter (isOpen_iInter_of_finite fun i ↦ (W i).isOpen)⟩
  have hNU : N ≤ U := fun y hy ↦ hy.1
  have hNW : ∀ i, N ≤ W i := fun i y hy ↦ Set.mem_iInter.1 hy.2 i
  have hxN : x ∈ N := ⟨hx, Set.mem_iInter.2 hxW⟩
  refine ⟨N, hxN, hNU, fun i ↦ ?_⟩
  have e : (homOfLE hNU).op = (iU i).op ≫ (homOfLE (hNW i)).op := Subsingleton.elim _ _
  rw [e, Functor.map_comp, ConcreteCategory.comp_apply, hW i, map_zero, map_zero]

/-- A linear map out of a finite module into sections whose germs at `x` vanish, vanishes on a
neighbourhood of `x`.
Source: `exists_res_eq_zero`; Mathlib `LinearMap.ext_on_range`. -/
theorem exists_res_comp_eq_zero (P : X.Presheaf (ModuleCat.{0} R)) (x : X) (V : Type)
    [AddCommGroup V] [Module R V] [Module.Finite R V] {U : Opens X} (hx : x ∈ U)
    (g : V →ₗ[R] ToType (P.obj (op U))) (h : (P.germ U x hx).hom ∘ₗ g = 0) :
    ∃ (W : Opens X) (_ : x ∈ W) (hWU : W ≤ U), (P.map (homOfLE hWU).op).hom ∘ₗ g = 0 := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := V)
  obtain ⟨W, hxW, hWU, hW⟩ := exists_res_eq_zero P x hx (fun i : Fin n ↦ g (s i))
    (fun i ↦ LinearMap.congr_fun h (s i))
  exact ⟨W, hxW, hWU, LinearMap.ext_on_range hs fun i ↦ hW i⟩

/-- A linear map from a finitely presented module to a stalk lifts to sections over a neighbourhood.
Source: Stacks Project, Tag 00HA (citation not checked against the text); Mathlib
`Module.FinitePresentation.exists_fin'`. -/
theorem exists_lift (P : X.Presheaf (ModuleCat.{0} R)) (x : X) (V : Type) [AddCommGroup V]
    [Module R V] [Module.FinitePresentation R V] (f : V →ₗ[R] ToType (P.stalk x)) :
    ∃ (U : Opens X) (hx : x ∈ U) (g : V →ₗ[R] ToType (P.obj (op U))),
      (P.germ U x hx).hom ∘ₗ g = f := by
  classical
  obtain ⟨n, m, π, ρ, hπ, hex⟩ := Module.FinitePresentation.exists_fin' R V
  obtain ⟨U, hx, s, hs⟩ := exists_sections_of_germs P x (fun i : Fin n ↦ f (π (Pi.single i 1)))
  let φ : (Fin n → R) →ₗ[R] ToType (P.obj (op U)) := Fintype.linearCombination R s
  have hφ : (P.germ U x hx).hom ∘ₗ φ = f ∘ₗ π := by
    refine LinearMap.pi_ext' fun i ↦ LinearMap.ext_ring ?_
    show P.germ U x hx (φ (Pi.single i 1)) = f (π (Pi.single i 1))
    have hφi : φ (Pi.single i 1) = s i := by
      simp only [φ, Fintype.linearCombination_apply_single, one_smul]
    rw [hφi]
    exact hs i
  have hrel : ∀ j : Fin m, P.germ U x hx (φ (ρ (Pi.single j 1))) = 0 := fun j ↦ by
    have h1 := LinearMap.congr_fun hφ (ρ (Pi.single j 1))
    simp only [LinearMap.comp_apply] at h1
    rw [(hex _).2 ⟨_, rfl⟩, map_zero] at h1
    exact h1
  obtain ⟨W, hxW, hWU, hW⟩ := exists_res_eq_zero P x hx (fun j ↦ φ (ρ (Pi.single j 1))) hrel
  let ψ : (Fin n → R) →ₗ[R] ToType (P.obj (op W)) := (P.map (homOfLE hWU).op).hom ∘ₗ φ
  have hψρ : ψ ∘ₗ ρ = 0 := LinearMap.pi_ext' fun j ↦ LinearMap.ext_ring (hW j)
  have hker : LinearMap.ker π ≤ LinearMap.ker ψ := by
    intro v hv
    obtain ⟨w, rfl⟩ := (hex v).1 (LinearMap.mem_ker.1 hv)
    exact LinearMap.congr_fun hψρ w
  let g : V →ₗ[R] ToType (P.obj (op W)) :=
    ((LinearMap.ker π).liftQ ψ hker) ∘ₗ (π.quotKerEquivOfSurjective hπ).symm.toLinearMap
  have hgπ : ∀ w, g (π w) = ψ w := fun w ↦ by
    have h1 : (π.quotKerEquivOfSurjective hπ).symm (π w) = Submodule.Quotient.mk w :=
      (LinearEquiv.symm_apply_eq _).2 (LinearMap.quotKerEquivOfSurjective_apply_mk π hπ w).symm
    show (LinearMap.ker π).liftQ ψ hker ((π.quotKerEquivOfSurjective hπ).symm (π w)) = ψ w
    rw [h1, Submodule.liftQ_apply]
  refine ⟨W, hxW, g, LinearMap.ext fun v ↦ ?_⟩
  obtain ⟨w, rfl⟩ := hπ v
  show P.germ W x hxW (g (π w)) = f (π w)
  rw [hgπ w]
  show P.germ W x hxW (P.map (homOfLE hWU).op (φ w)) = f (π w)
  rw [TopCat.Presheaf.germ_res_apply]
  exact LinearMap.congr_fun hφ w

/-- `Hom_R(V, –)` sends the colimit cocone defining the stalk `P_x` to a colimit cocone, for a
finitely presented `V`.
Source: Stacks Project, Tag 00HA (citation not checked against the text); Mathlib
`Types.FilteredColimit.isColimitOf'`, `reflectsColimitsOfShape_of_reflectsIsomorphisms`. -/
def isColimit_mapCocone (P : X.Presheaf (ModuleCat.{0} R)) (x : X) (V : Type) [AddCommGroup V]
    [Module R V] [Module.FinitePresentation R V] :
    IsColimit ((isotypicHom R V).mapCocone
      (colimit.cocone ((OpenNhds.inclusion x).op ⋙ P))) := by
  haveI : ReflectsColimitsOfShape (OpenNhds x)ᵒᵖ (forget AddCommGrpCat.{0}) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  haveI : IsFilteredOrEmpty (OpenNhds x)ᵒᵖ := inferInstance
  refine isColimitOfReflects (forget AddCommGrpCat.{0})
    (Types.FilteredColimit.isColimitOf' _ ((forget AddCommGrpCat.{0}).mapCocone
      ((isotypicHom R V).mapCocone (colimit.cocone ((OpenNhds.inclusion x).op ⋙ P)))) ?_ ?_)
  · intro f
    change ModuleCat.of R V ⟶ P.stalk x at f
    obtain ⟨U, hx, g, hg⟩ := exists_lift P x V f.hom
    refine ⟨op ⟨U, hx⟩, ModuleCat.ofHom g, ?_⟩
    change f = ModuleCat.ofHom g ≫ P.germ U x hx
    ext v
    exact (LinearMap.congr_fun hg v).symm
  · intro i a b hab
    rcases i with ⟨⟨U, hx⟩⟩
    change ModuleCat.of R V ⟶ P.obj (op U) at a b
    change a ≫ P.germ U x hx = b ≫ P.germ U x hx at hab
    have hd : (P.germ U x hx).hom ∘ₗ (a.hom - b.hom) = 0 := by
      rw [LinearMap.comp_sub]
      exact sub_eq_zero.2 (congrArg ModuleCat.Hom.hom hab)
    obtain ⟨W, hxW, hWU, hW⟩ := exists_res_comp_eq_zero P x V hx (a.hom - b.hom) hd
    refine ⟨op ⟨W, hxW⟩, (homOfLE hWU : (⟨W, hxW⟩ : OpenNhds x) ⟶ ⟨U, hx⟩).op, ?_⟩
    change a ≫ P.map (homOfLE hWU).op = b ≫ P.map (homOfLE hWU).op
    ext v
    have h1 := LinearMap.congr_fun hW v
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub, LinearMap.zero_apply] at h1
    exact sub_eq_zero.1 h1

/-- The stalk of `U ↦ Hom_R(V, 𝓜(U))` at `x` is `Hom_R(V, 𝓜_x)`, for a finitely presented `V`.
Source: Stacks Project, Tag 00HA (citation not checked against the text); `isColimit_mapCocone`. -/
theorem stalk_iso (V : Type) [AddCommGroup V] [Module R V] [Module.FinitePresentation R V]
    (𝓜 : TopCat.Sheaf (ModuleCat.{0} R) X) (x : X) :
    Nonempty ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).obj
        ((isotypicHomSheaf R V X).obj 𝓜).presheaf ≅
      (isotypicHom R V).obj ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} R) x).obj
        𝓜.presheaf)) :=
  ⟨IsColimit.coconePointUniqueUpToIso (colimit.isColimit _)
    (isColimit_mapCocone 𝓜.presheaf x V)⟩

end HodgeLean.Foundations.Library.SheafLocalSystem.IsotypicStalk
