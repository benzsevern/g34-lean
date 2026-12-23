module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Invertible.Invertible
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_pullbackComp_hom_app_comp_pullbackUnitIso_hom

@[expose] public section

/-! # Trivializations of pulled-back modules along sections, and how they compose

Tools for `ModulesGlueLocallyDirected.exists_descentDatum_of_rigidified` (H-mod unit HM-A2P-pol, step P).
* `pc f g fg h`: the composite of `Scheme.Modules.pullbackComp f g` with `Scheme.Modules.pullbackCongr h`, so that
  pseudofunctor coherence can be stated for arbitrary composites (`pc_assoc`, `pc_naturality`, `pc_unit`);
* `triv e ε ι p hp N t`: from a trivialization `t` of `e^* N` and a square `ε ≫ ι = p ≫ e`, the induced trivialization
  of `ε^* ι^* N`;
* `triv_mapIso`, `triv_congr`, `triv_comp`: naturality in the module, invariance under equal maps, and the
  composition rule (the trivialization along a composite square is the composite of the trivializations).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace HodgeLean.Foundations.Library.Families.ModulesPullbackTriv

/-- The unit module of `X`, typed as an object of `X.Modules` (so that goals stay type-correct at reducible
transparency).
Source: Mathlib `SheafOfModules.unit` (checked against Mathlib source). -/
def unitM (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

/-- The canonical identification of the pullback of the unit module, between objects typed in `Scheme.Modules`.
Source: NYLL port `AlgebraicGeometry.Scheme.Modules.pullbackUnitIso` (checked against source). -/
def unitPullbackIso {X Y : Scheme.{u}} (f : X ⟶ Y) : (Scheme.Modules.pullback f).obj (unitM Y) ≅ unitM X :=
  Scheme.Modules.pullbackUnitIso f

/-- `pullbackComp f g` followed by `pullbackCongr h`, at a module `M`.
Source: Mathlib `AlgebraicGeometry.Scheme.Modules.pullbackComp` and `Scheme.Modules.pullbackCongr` (checked against
Mathlib source). -/
def pc {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) (M : Z.Modules) :
    (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M) ≅ (Scheme.Modules.pullback fg).obj M :=
  (Scheme.Modules.pullbackComp f g).app M ≪≫ (Scheme.Modules.pullbackCongr h).app M

/-- `pc` along the composite itself is `pullbackComp`.
Source: Mathlib `AlgebraicGeometry.Scheme.Modules.pullbackCongr` (an `eqToIso`; checked against Mathlib source). -/
theorem pc_rfl {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules) :
    pc f g (f ≫ g) rfl M = (Scheme.Modules.pullbackComp f g).app M := by
  ext : 1
  simp [pc, Scheme.Modules.pullbackCongr]

/-- Naturality of `pc` in the module.
Source: Mathlib `AlgebraicGeometry.Scheme.Modules.pullbackComp` (a natural isomorphism; checked against Mathlib
source). -/
@[reassoc]
theorem pc_naturality {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg)
    {M M' : Z.Modules} (x : M ⟶ M') :
    (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback g).map x) ≫ (pc f g fg h M').hom =
      (pc f g fg h M).hom ≫ (Scheme.Modules.pullback fg).map x := by
  subst h
  rw [pc_rfl, pc_rfl]
  exact (Scheme.Modules.pullbackComp f g).hom.naturality x

/-- Naturality of the inverse of `pc` in the module.
Source: `pc_naturality` (above). -/
@[reassoc]
theorem pc_inv_naturality {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg)
    {M M' : Z.Modules} (x : M ⟶ M') :
    (pc f g fg h M).inv ≫ (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback g).map x) =
      (Scheme.Modules.pullback fg).map x ≫ (pc f g fg h M').inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← pc_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Associativity of `pc` for arbitrary composites.
Source: Mathlib `AlgebraicGeometry.Scheme.Modules.pseudofunctor_associativity` (checked against Mathlib source). -/
theorem pc_assoc {X₀ X₁ X₂ X₃ : Scheme.{u}} (f₀₁ : X₀ ⟶ X₁) (f₁₂ : X₁ ⟶ X₂) (f₂₃ : X₂ ⟶ X₃)
    (f₀₂ : X₀ ⟶ X₂) (f₁₃ : X₁ ⟶ X₃) (f₀₃ : X₀ ⟶ X₃)
    (h₀₂ : f₀₁ ≫ f₁₂ = f₀₂) (h₁₃ : f₁₂ ≫ f₂₃ = f₁₃) (h₀₃ : f₀₁ ≫ f₁₃ = f₀₃) (h₀₂₃ : f₀₂ ≫ f₂₃ = f₀₃)
    (M : X₃.Modules) :
    (Scheme.Modules.pullback f₀₁).map (pc f₁₂ f₂₃ f₁₃ h₁₃ M).hom ≫ (pc f₀₁ f₁₃ f₀₃ h₀₃ M).hom =
      (pc f₀₁ f₁₂ f₀₂ h₀₂ ((Scheme.Modules.pullback f₂₃).obj M)).hom ≫ (pc f₀₂ f₂₃ f₀₃ h₀₂₃ M).hom := by
  subst h₀₂ h₁₃ h₀₃
  have h := congr_app (Scheme.Modules.pseudofunctor_associativity f₀₁ f₁₂ f₂₃) M
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.whiskerLeft_app, Category.id_comp, eqToHom_app] at h
  have h' : (Scheme.Modules.pullbackComp f₀₁ f₁₂).hom.app ((Scheme.Modules.pullback f₂₃).obj M) ≫
      (Scheme.Modules.pullbackComp (f₀₁ ≫ f₁₂) f₂₃).hom.app M =
        (Scheme.Modules.pullback f₀₁).map ((Scheme.Modules.pullbackComp f₁₂ f₂₃).hom.app M) ≫
          (Scheme.Modules.pullbackComp f₀₁ (f₁₂ ≫ f₂₃)).hom.app M ≫ eqToHom (by simp) := by
    rw [← h, Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
      Category.id_comp]
  rw [pc_rfl f₁₂ f₂₃, pc_rfl f₀₁ (f₁₂ ≫ f₂₃), pc_rfl f₀₁ f₁₂]
  simp only [pc, Iso.trans_hom, Iso.app_hom, Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app]
  rw [reassoc_of% h', eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Compatibility of `pc` with the canonical identification of the pullback of the unit module.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75,
`Scheme.Modules.pullbackComp_hom_app_comp_pullbackUnitIso_hom` (checked against source). -/
theorem pc_unit {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) :
    (pc f g fg h (unitM Z)).hom ≫ (unitPullbackIso fg).hom =
      (Scheme.Modules.pullback f).map (unitPullbackIso g).hom ≫ (unitPullbackIso f).hom := by
  subst h
  rw [pc_rfl]
  exact Scheme.Modules.pullbackComp_hom_app_comp_pullbackUnitIso_hom f g

/-- The trivialization of `ε^* ι^* N` induced by a trivialization `t` of `e^* N` along a square `ε ≫ ι = p ≫ e`.
Source: Mumford, *Geometric Invariant Theory*, 3rd ed. (1994), §0.5(d) (rigidified line bundles; citation not
checked against the text); FLT port of anthropics/fermats-last-theorem at 6e837e75,
`Scheme.Modules.pullback_map_conj_eq_trivialization_pair_of_pullback_map_eq` (the same composite appears in its
statement; checked against source). -/
def triv {B A T Y : Scheme.{u}} (e : B ⟶ A) (ε : T ⟶ Y) (ι : Y ⟶ A) (p : T ⟶ B) (hp : ε ≫ ι = p ≫ e)
    (N : A.Modules) (t : (Scheme.Modules.pullback e).obj N ≅ unitM B) :
    (Scheme.Modules.pullback ε).obj ((Scheme.Modules.pullback ι).obj N) ≅ unitM T :=
  pc ε ι (p ≫ e) hp N ≪≫ (pc p e (p ≫ e) rfl N).symm ≪≫ (Scheme.Modules.pullback p).mapIso t ≪≫
    unitPullbackIso p

/-- Naturality of `triv` in the module.
Source: `pc_naturality` and `pc_inv_naturality` (above). -/
theorem triv_mapIso {B A T Y : Scheme.{u}} (e : B ⟶ A) (ε : T ⟶ Y) (ι : Y ⟶ A) (p : T ⟶ B)
    (hp : ε ≫ ι = p ≫ e) {N N' : A.Modules} (x : N' ≅ N)
    (t : (Scheme.Modules.pullback e).obj N ≅ unitM B) :
    triv e ε ι p hp N' ((Scheme.Modules.pullback e).mapIso x ≪≫ t) =
      (Scheme.Modules.pullback ε).mapIso ((Scheme.Modules.pullback ι).mapIso x) ≪≫ triv e ε ι p hp N t := by
  ext : 1
  simp only [triv, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, CategoryTheory.Functor.map_comp, Category.assoc]
  rw [pc_naturality_assoc ε ι (p ≫ e) hp x.hom, pc_inv_naturality_assoc p e (p ≫ e) rfl x.hom]

/-- `triv` along equal maps.
Source: Mathlib `AlgebraicGeometry.Scheme.Modules.pullbackCongr` (checked against Mathlib source). -/
theorem triv_congr {B A T Y : Scheme.{u}} (e : B ⟶ A) (ε : T ⟶ Y) {ι ι' : Y ⟶ A} (h : ι = ι')
    {p p' : T ⟶ B} (hpp : p = p') (hp : ε ≫ ι = p ≫ e) (hp' : ε ≫ ι' = p' ≫ e) (N : A.Modules)
    (t : (Scheme.Modules.pullback e).obj N ≅ unitM B) :
    triv e ε ι p hp N t =
      (Scheme.Modules.pullback ε).mapIso ((Scheme.Modules.pullbackCongr h).app N) ≪≫ triv e ε ι' p' hp' N t := by
  subst h hpp
  ext : 1
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Scheme.Modules.pullbackCongr, eqToIso.hom,
    eqToHom_refl, NatTrans.id_app, CategoryTheory.Functor.map_id, Category.id_comp]

/-- **Composition rule.** The trivialization along the composite of two squares is the composite of the
trivializations.
Source: `pc_assoc`, `pc_naturality` and `pc_unit` (above). -/
theorem triv_comp {A₁ A₂ A₃ B₁ B₂ B₃ : Scheme.{u}} (e₁ : B₁ ⟶ A₁) (e₂ : B₂ ⟶ A₂) (e₃ : B₃ ⟶ A₃)
    (f : A₁ ⟶ A₂) (g : A₂ ⟶ A₃) (b : B₁ ⟶ B₂) (c : B₂ ⟶ B₃)
    (hf : e₁ ≫ f = b ≫ e₂) (hg : e₂ ≫ g = c ≫ e₃) (hfg : e₁ ≫ f ≫ g = (b ≫ c) ≫ e₃)
    (N : A₃.Modules) (t : (Scheme.Modules.pullback e₃).obj N ≅ unitM B₃) :
    triv e₃ e₁ (f ≫ g) (b ≫ c) hfg N t =
      (Scheme.Modules.pullback e₁).mapIso ((Scheme.Modules.pullbackComp f g).app N).symm ≪≫
        triv e₂ e₁ f b hf ((Scheme.Modules.pullback g).obj N) (triv e₃ e₂ g c hg N t) := by
  have h₁ : (b ≫ e₂) ≫ g = (b ≫ c) ≫ e₃ := by rw [Category.assoc, hg, ← Category.assoc]
  have h₂ : b ≫ c ≫ e₃ = (b ≫ c) ≫ e₃ := (Category.assoc _ _ _).symm
  -- the three instances of associativity
  have i₁ := pc_assoc e₁ f g (b ≫ e₂) (f ≫ g) ((b ≫ c) ≫ e₃) hf rfl hfg h₁ N
  have i₂ := pc_assoc b e₂ g (b ≫ e₂) (c ≫ e₃) ((b ≫ c) ≫ e₃) rfl hg h₂ h₁ N
  have i₃ := pc_assoc b c e₃ (b ≫ c) (c ≫ e₃) ((b ≫ c) ≫ e₃) rfl rfl h₂ rfl N
  rw [pc_rfl] at i₁
  have j₁ : (Scheme.Modules.pullback e₁).map ((Scheme.Modules.pullbackComp f g).inv.app N) ≫
      (pc e₁ f (b ≫ e₂) hf ((Scheme.Modules.pullback g).obj N)).hom =
        (pc e₁ (f ≫ g) ((b ≫ c) ≫ e₃) hfg N).hom ≫ (pc (b ≫ e₂) g ((b ≫ c) ≫ e₃) h₁ N).inv := by
    rw [Iso.eq_comp_inv]
    refine (Category.assoc _ _ _).trans ?_
    rw [← i₁, Iso.app_hom, ← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
      Category.id_comp]
  have j₂ : (pc b e₂ (b ≫ e₂) rfl ((Scheme.Modules.pullback g).obj N)).inv ≫
      (Scheme.Modules.pullback b).map (pc e₂ g (c ≫ e₃) hg N).hom =
        (pc (b ≫ e₂) g ((b ≫ c) ≫ e₃) h₁ N).hom ≫ (pc b (c ≫ e₃) ((b ≫ c) ≫ e₃) h₂ N).inv := by
    rw [Iso.eq_comp_inv]
    refine (Category.assoc _ _ _).trans ?_
    rw [i₂, Iso.inv_hom_id_assoc]
  have j₃ : (Scheme.Modules.pullback b).map (pc c e₃ (c ≫ e₃) rfl N).inv ≫
      (pc b c (b ≫ c) rfl ((Scheme.Modules.pullback e₃).obj N)).hom =
        (pc b (c ≫ e₃) ((b ≫ c) ≫ e₃) h₂ N).hom ≫ (pc (b ≫ c) e₃ ((b ≫ c) ≫ e₃) rfl N).inv := by
    rw [Iso.eq_comp_inv]
    refine (Category.assoc _ _ _).trans ?_
    rw [← i₃, ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  have tail : (Scheme.Modules.pullback b).map ((Scheme.Modules.pullback c).map t.hom) ≫
      (Scheme.Modules.pullback b).map (unitPullbackIso c).hom ≫ (unitPullbackIso b).hom =
      (pc b c (b ≫ c) rfl ((Scheme.Modules.pullback e₃).obj N)).hom ≫
        (Scheme.Modules.pullback (b ≫ c)).map t.hom ≫ (unitPullbackIso (b ≫ c)).hom := by
    rw [← pc_unit b c (b ≫ c) rfl, pc_naturality_assoc]
  ext : 1
  simp only [triv, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, CategoryTheory.Functor.map_comp, Category.assoc,
    Iso.app_inv]
  rw [tail, reassoc_of% j₁, reassoc_of% j₂, reassoc_of% j₃]
  simp only [Iso.inv_hom_id_assoc]

end HodgeLean.Foundations.Library.Families.ModulesPullbackTriv
