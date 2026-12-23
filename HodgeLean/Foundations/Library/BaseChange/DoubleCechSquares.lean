module

public import HodgeLean.Foundations.Library.BaseChange.DoubleCechCommutation
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Sheaves.ModulePresheafDCompD

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
namespace AlgebraicGeometry.Scheme.Modules
universe u

/-- The vertical differential squares to zero by the native restricted
presheaf identity, without replacing the original section modules.
Source: Hartshorne, Algebraic Geometry, III.4, Čech differentials. -/
theorem doubleCech_vertical_square
    {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) (M : X.Modules)
    (K L : X.OrderedAffineCover) (a b : ℕ) :
    (doubleCechVertical f M K L a (b + 1)).comp
      (doubleCechVertical f M K L a b) = 0 := by
  apply LinearMap.ext
  intro c
  funext s t
  have h := LinearMap.congr_fun
    (((toOModulePresheaf f M).onOpen (K.inter s)).d_comp_d L b) (c s)
  exact congrFun h t

/-- The horizontal differential squares to zero after the actual section
transport exchanging the two intersection factors.
Source: Hartshorne, Algebraic Geometry, III.4, Čech differentials. -/
theorem doubleCech_horizontal_square
    {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) (M : X.Modules)
    (K L : X.OrderedAffineCover) (a b : ℕ) :
    (doubleCechHorizontal f M K L (a + 1) b).comp
      (doubleCechHorizontal f M K L a b) = 0 := by
  let F := toOModulePresheaf f M
  let T (i : ℕ) (c : doubleCech f M K L i b) (t : L.Idx b) :
      (F.onOpen (L.inter t)).cochain K i :=
    fun s => F.resEq (inf_comm _ _) (c s t)
  have hT (i : ℕ) (c : doubleCech f M K L i b) (t : L.Idx b) :
      T (i + 1) (doubleCechHorizontal f M K L i b c) t =
        (F.onOpen (L.inter t)).d K i (T i c t) := by
    funext s
    change F.res _ (∑ j : Fin (i + 2), ((-1 : ℤ) ^ (j : ℕ)) •
      F.res _ (c (K.face s j) t)) = _
    rw [map_sum, OModulePresheaf.d_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_zsmul]
    apply congrArg (fun x => ((-1 : ℤ) ^ (j : ℕ)) • x)
    change F.res _ (F.res _ _) = F.res _ (F.res _ _)
    rw [OModulePresheaf.res_res, OModulePresheaf.res_res]
  apply LinearMap.ext
  intro c
  funext s t
  apply (F.resEq (inf_comm (K.inter s) (L.inter t))).injective
  have h := LinearMap.congr_fun ((F.onOpen (L.inter t)).d_comp_d K a) (T a c t)
  have hh := hT (a + 1) (doubleCechHorizontal f M K L a b c) t
  rw [hT a c t] at hh
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, map_zero] using
    (congrFun hh s).trans (congrFun h s)

#print axioms doubleCech_horizontal_square

#print axioms doubleCech_vertical_square
end AlgebraicGeometry.Scheme.Modules
