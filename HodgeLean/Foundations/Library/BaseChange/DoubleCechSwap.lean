module

public import HodgeLean.Foundations.Library.BaseChange.DoubleCechBicomplex

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
namespace AlgebraicGeometry.Scheme.Modules
universe u
variable {A : Type u} [CommRing A] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of A)) (M : Y.Modules) (K L : Y.OrderedAffineCover)

/-- Exchange the original intersection factors and the two simplex indices. -/
def doubleCechSwap (a b : ℕ) :
    doubleCech g M K L a b ≃ₗ[A] doubleCech g M L K b a where
  toFun c t s := (toOModulePresheaf g M).resEq (inf_comm _ _) (c s t)
  invFun c s t := (toOModulePresheaf g M).resEq (inf_comm _ _) (c t s)
  map_add' c d := by funext t s; exact map_add _ _ _
  map_smul' r c := by funext t s; exact _root_.map_smul ((toOModulePresheaf g M).resEq (inf_comm _ _)) r (c s t)
  left_inv c := by
    funext s t
    change (toOModulePresheaf g M).res _ ((toOModulePresheaf g M).res _ _) = _
    rw [OModulePresheaf.res_res]
    exact (toOModulePresheaf g M).res_refl_apply _ _
  right_inv c := by
    funext t s
    change (toOModulePresheaf g M).res _ ((toOModulePresheaf g M).res _ _) = _
    rw [OModulePresheaf.res_res]
    exact (toOModulePresheaf g M).res_refl_apply _ _

/-- Exchanging intersections carries the horizontal differential to the vertical one. -/
theorem doubleCechSwap_horizontal (a b : ℕ) (c : doubleCech g M K L a b) :
    doubleCechSwap g M K L (a + 1) b (doubleCechHorizontal g M K L a b c) =
      doubleCechVertical g M L K b a (doubleCechSwap g M K L a b c) := by
  funext t s
  let F := toOModulePresheaf g M
  change F.res _ (∑ j : Fin (a + 2), ((-1 : ℤ) ^ (j : ℕ)) •
    F.res _ (c (K.face s j) t)) = _
  rw [map_sum]
  change _ = (F.onOpen (L.inter t)).d K a _ s
  rw [OModulePresheaf.d_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul]
  apply congrArg (fun x => ((-1 : ℤ) ^ (j : ℕ)) • x)
  change F.res _ (F.res _ _) = F.res _ (F.res _ _)
  rw [OModulePresheaf.res_res, OModulePresheaf.res_res]

/-- Exchanging intersections carries the vertical differential to the horizontal one. -/
theorem doubleCechSwap_vertical (a b : ℕ) (c : doubleCech g M K L a b) :
    doubleCechSwap g M K L a (b + 1) (doubleCechVertical g M K L a b c) =
      doubleCechHorizontal g M L K b a (doubleCechSwap g M K L a b c) := by
  funext t s
  let F := toOModulePresheaf g M
  change F.res _ ((F.onOpen (K.inter s)).d L b (c s) t) = _
  rw [OModulePresheaf.d_apply, map_sum]
  change _ = ∑ j : Fin (b + 2), ((-1 : ℤ) ^ (j : ℕ)) • F.res _ _
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul]
  apply congrArg (fun x => ((-1 : ℤ) ^ (j : ℕ)) • x)
  change F.res _ (F.res _ _) = F.res _ (F.res _ _)
  rw [OModulePresheaf.res_res, OModulePresheaf.res_res]

/-- Exchange the two directions of the natural-degree double Čech bicomplex. -/
def doubleCechSwapNatIso :
    (doubleCechBicomplexNat g M K L).flip ≅ doubleCechBicomplexNat g M L K :=
  HomologicalComplex.Hom.isoOfComponents (fun a =>
    HomologicalComplex.Hom.isoOfComponents (fun b =>
      (doubleCechSwap g M K L b a).toModuleIso) (by
      intro b c hbc
      have hc : c = b + 1 := hbc.symm
      subst c
      simp only [HomologicalComplex₂.flip_X_d, doubleCechBicomplexNat,
        doubleCechColumnMapNat, doubleCechColumnNat, CochainComplex.of_d,
        CochainComplex.ofHom]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change doubleCechVertical g M L K a b (doubleCechSwap g M K L b a x) =
        doubleCechSwap g M K L (b + 1) a (doubleCechHorizontal g M K L b a x)
      exact (doubleCechSwap_horizontal g M K L b a x).symm)) (by
    intro a c hac
    have hc : c = a + 1 := hac.symm
    subst c
    apply HomologicalComplex.Hom.ext
    funext b
    simp only [HomologicalComplex.comp_f, HomologicalComplex.Hom.isoOfComponents,
      HomologicalComplex₂.flip_d_f, doubleCechBicomplexNat,
      doubleCechColumnMapNat, doubleCechColumnNat, CochainComplex.of_d,
      CochainComplex.ofHom]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change doubleCechHorizontal g M L K a b (doubleCechSwap g M K L b a x) =
      doubleCechSwap g M K L b (a + 1) (doubleCechVertical g M K L b a x)
    exact (doubleCechSwap_vertical g M K L b a x).symm)

#print axioms doubleCechSwapNatIso
#print axioms doubleCechSwap
#print axioms doubleCechSwap_horizontal
#print axioms doubleCechSwap_vertical
end AlgebraicGeometry.Scheme.Modules
