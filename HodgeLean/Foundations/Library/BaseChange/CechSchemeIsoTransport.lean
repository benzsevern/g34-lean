module

public import HodgeLean.Foundations.Library.BaseChange.PushforwardCochains

/-! # Transport of positive Čech vanishing across isomorphisms

Helpers for `cech_HSucc_subsingleton_of_pullback_iso_aux`
(`ProjectiveFibreHSuccVanishingProofs.lean`), none of which needs a separatedness hypothesis
(main's `HSuccEquivOfIso` assumes `[IsSeparated f]`):

* `hSucc_subsingleton_of_cochainEquiv`: additive isomorphisms of cochain groups commuting with
  the Čech differentials transport `Subsingleton` of positive cohomology;
* `hSucc_subsingleton_of_iso`: along an isomorphism of sheaves of modules on one scheme;
* `hSucc_subsingleton_of_coefficient`: across a change of the structure map to `Spec`;
* `pushforwardEquivalenceOfIso`, `pullbackUnitIsoOfIso`: for an isomorphism of schemes `e`, the
  unit `N ⟶ e_* e^* N` is an isomorphism.
-/

@[expose] public section

noncomputable section
open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules.CechSchemeIsoTransport
universe u

/-- Additive isomorphisms of the cochain groups, commuting with the differentials, carry the
vanishing of positive cohomology of the target to the source.
Source: Hartshorne, Algebraic Geometry, GTM 52, Springer 1977, Ch. III §4 (Čech cohomology is
the cohomology of the alternating Čech complex), citation not checked against the text. -/
theorem hSucc_subsingleton_of_cochainEquiv
    {A B : Type u} [CommRing A] [CommRing B] {V W : Scheme.{u}}
    {π : V ⟶ Spec (.of A)} {π' : W ⟶ Spec (.of B)}
    (F : OModulePresheaf π) (G : OModulePresheaf π')
    (K : V.OrderedAffineCover) (K' : W.OrderedAffineCover) (q : ℕ)
    (e : ∀ n, F.cochain K n ≃+ G.cochain K' n)
    (he : ∀ n (c : F.cochain K n), e (n + 1) (F.d K n c) = G.d K' n (e n c))
    (h : Subsingleton (G.HSucc K' q)) : Subsingleton (F.HSucc K q) := by
  rw [Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff'] at h ⊢
  intro z
  have hz : G.d K' (q + 1) (e (q + 1) z.val) = 0 := by
    rw [← he, LinearMap.mem_ker.mp z.property, map_zero]
  obtain ⟨v, hv⟩ := h ⟨e (q + 1) z.val, hz⟩
  refine ⟨(e q).symm v, ?_⟩
  apply (e (q + 1)).injective
  rw [he, AddEquiv.apply_symm_apply]
  exact hv

variable {A : Type u} [CommRing A] {Y : Scheme.{u}}

/-- The cochain groups of two isomorphic sheaves of modules, componentwise along the
isomorphism. -/
def cochainAddEquivOfIso (g : Y ⟶ Spec (.of A)) {N N'' : Y.Modules} (ψ : N ≅ N'')
    (K : Y.OrderedAffineCover) (n : ℕ) :
    (toOModulePresheaf g N).cochain K n ≃+ (toOModulePresheaf g N'').cochain K n where
  toFun c s := (toOModulePresheafHom g ψ.hom).app _ (c s)
  invFun c s := (toOModulePresheafHom g ψ.inv).app _ (c s)
  left_inv c := by
    funext s
    exact congrArg (fun a : N ⟶ N => a.app (K.inter s) (c s)) ψ.hom_inv_id
  right_inv c := by
    funext s
    exact congrArg (fun a : N'' ⟶ N'' => a.app (K.inter s) (c s)) ψ.inv_hom_id
  map_add' a b := by
    funext s
    exact map_add _ _ _

theorem cochainAddEquivOfIso_d (g : Y ⟶ Spec (.of A)) {N N'' : Y.Modules} (ψ : N ≅ N'')
    (K : Y.OrderedAffineCover) (n : ℕ) (c : (toOModulePresheaf g N).cochain K n) :
    cochainAddEquivOfIso g ψ K (n + 1) ((toOModulePresheaf g N).d K n c) =
      (toOModulePresheaf g N'').d K n (cochainAddEquivOfIso g ψ K n c) := by
  funext s
  change (toOModulePresheafHom g ψ.hom).app _ ((toOModulePresheaf g N).d K n c s) = _
  rw [OModulePresheaf.d_apply, OModulePresheaf.d_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, OModulePresheaf.Hom.naturality_apply]
  rfl

/-- Positive Čech vanishing moves along an isomorphism of sheaves of modules. -/
theorem hSucc_subsingleton_of_iso (g : Y ⟶ Spec (.of A)) {N N'' : Y.Modules} (ψ : N ≅ N'')
    (K : Y.OrderedAffineCover) (q : ℕ)
    (h : Subsingleton ((toOModulePresheaf g N'').HSucc K q)) :
    Subsingleton ((toOModulePresheaf g N).HSucc K q) :=
  hSucc_subsingleton_of_cochainEquiv _ _ K K q (cochainAddEquivOfIso g ψ K)
    (cochainAddEquivOfIso_d g ψ K) h

/-- The cochain groups of one sheaf over two structure maps are the same groups. -/
def cochainAddEquivCoefficient {B : Type u} [CommRing B]
    (g : Y ⟶ Spec (.of A)) (g' : Y ⟶ Spec (.of B)) (N : Y.Modules)
    (K : Y.OrderedAffineCover) (n : ℕ) :
    (toOModulePresheaf g N).cochain K n ≃+ (toOModulePresheaf g' N).cochain K n where
  toFun c s := c s
  invFun c s := c s
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem cochainAddEquivCoefficient_d {B : Type u} [CommRing B]
    (g : Y ⟶ Spec (.of A)) (g' : Y ⟶ Spec (.of B)) (N : Y.Modules)
    (K : Y.OrderedAffineCover) (n : ℕ) (c : (toOModulePresheaf g N).cochain K n) :
    cochainAddEquivCoefficient g g' N K (n + 1) ((toOModulePresheaf g N).d K n c) =
      (toOModulePresheaf g' N).d K n (cochainAddEquivCoefficient g g' N K n c) := by
  funext s
  change (toOModulePresheaf g N).d K n c s = (toOModulePresheaf g' N).d K n _ s
  rw [OModulePresheaf.d_apply, OModulePresheaf.d_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rfl

/-- Positive Čech vanishing does not depend on the structure map to `Spec`. -/
theorem hSucc_subsingleton_of_coefficient {B : Type u} [CommRing B]
    (g : Y ⟶ Spec (.of A)) (g' : Y ⟶ Spec (.of B)) (N : Y.Modules)
    (K : Y.OrderedAffineCover) (q : ℕ)
    (h : Subsingleton ((toOModulePresheaf g' N).HSucc K q)) :
    Subsingleton ((toOModulePresheaf g N).HSucc K q) :=
  hSucc_subsingleton_of_cochainEquiv _ _ K K q (cochainAddEquivCoefficient g g' N K)
    (cochainAddEquivCoefficient_d g g' N K) h

/-- Pushforward along an isomorphism of schemes is an equivalence, with inverse the pushforward
along the inverse. -/
def pushforwardEquivalenceOfIso {Y' : Scheme.{u}} (e : Y' ≅ Y) : Y'.Modules ≌ Y.Modules :=
  CategoryTheory.Equivalence.mk (pushforward e.hom) (pushforward e.inv)
    ((pushforwardId Y').symm ≪≫ pushforwardCongr e.hom_inv_id.symm ≪≫
      (pushforwardComp e.hom e.inv).symm)
    (pushforwardComp e.inv e.hom ≪≫ pushforwardCongr e.inv_hom_id ≪≫ pushforwardId Y)

/-- The unit `N ⟶ e_* e^* N` of the pullback-pushforward adjunction along an isomorphism of
schemes is an isomorphism. -/
theorem isIso_pullbackUnit_of_iso {Y' : Scheme.{u}} (e : Y' ≅ Y) (N : Y.Modules) :
    IsIso ((pullbackPushforwardAdjunction e.hom).unit.app N) := by
  haveI : (pushforward e.hom).IsEquivalence :=
    (pushforwardEquivalenceOfIso e).isEquivalence_functor
  haveI : (pullback e.hom).IsEquivalence :=
    (pullbackPushforwardAdjunction e.hom).isEquivalence_left_of_isEquivalence_right
  infer_instance

/-- For an isomorphism of schemes `e : Y' ≅ Y` and `φ : e^* N ≅ N'`, the sheaf `N` is
isomorphic to `e_* N'`. -/
def isoPushforwardOfPullbackIso {Y' : Scheme.{u}} (e : Y' ≅ Y) (N : Y.Modules)
    {N' : Y'.Modules} (φ : (pullback e.hom).obj N ≅ N') : N ≅ (pushforward e.hom).obj N' :=
  haveI := isIso_pullbackUnit_of_iso e N
  asIso ((pullbackPushforwardAdjunction e.hom).unit.app N) ≪≫ (pushforward e.hom).mapIso φ

#print axioms hSucc_subsingleton_of_cochainEquiv
#print axioms hSucc_subsingleton_of_iso
#print axioms hSucc_subsingleton_of_coefficient
#print axioms isIso_pullbackUnit_of_iso
#print axioms isoPushforwardOfPullbackIso

end AlgebraicGeometry.Scheme.Modules.CechSchemeIsoTransport
