module

public import Mathlib.AlgebraicGeometry.Gluing
public import HodgeLean.Foundations.Library.Families.ModulesHomGlue
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_toDescentData_essSurj_of_openCover

@[expose] public section

/-! # Gluing modules along a thin locally directed diagram of open immersions: tools

Tools for `ModulesGlueLocallyDirected.exists_glue_of_descentDatum` (H-mod unit HM-A2P-pol, step P). For a thin
locally directed diagram `F` of open immersions, modules `N i` on the members and transition isomorphisms `θ`:
* `exists_mem_range_pullback_fst`, `fst_comp_eq`: two maps to members agreeing in the colimit factor, locally,
  through a common member;
* `tr a b = (θ a).hom ≫ (θ b).inv`, and `ph_tr` (its pullback along a diagram map, from the composition rule of `θ`);
* `IsLocTr f₁ f₂ φ`: `φ : f₁^* N i₁ ⟶ f₂^* N i₂` restricts to `tr` on every piece factoring through a member; such
  `φ` exist (`exists_isLocTr`), are unique (`isLocTr_unique`), restrict (`isLocTr_ph`), compose
  (`isLocTr_comp`) and are identities on the diagonal (`isLocTr_id`);
* `descentDatum`: the resulting descent datum for the members, and `exists_glue` (descent along the open cover by
  the members, FLT port `toDescentData_essSurj_of_openCover`).
-/

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeLean.Foundations.Library.Families.ModulesGlueLocallyDirectedTools

open HodgeLean.Foundations.Library.Families.ModulesPullbackTriv
open HodgeLean.Foundations.Library.Families.ModulesHomGlue

variable {J : Type w} [Category.{v} J] [Quiver.IsThin J] [Small.{u} J] (F : J ⥤ Scheme.{u})
  [∀ {i j : J} (h : i ⟶ j), IsOpenImmersion (F.map h)] [(F ⋙ Scheme.forget).IsLocallyDirected]

/-- Two maps to members of `F` with the same composite to the colimit factor, near every point, through a common
member.
Source: Mathlib `AlgebraicGeometry.Scheme.IsLocallyDirected.ι_eq_ι_iff` and
`AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback` (checked against Mathlib source). -/
theorem exists_mem_range_pullback_fst {T : Scheme.{u}} {k₁ k₂ : J} (c₁ : T ⟶ F.obj k₁) (c₂ : T ⟶ F.obj k₂)
    (hc : c₁ ≫ colimit.ι F k₁ = c₂ ≫ colimit.ι F k₂) (t : T) :
    ∃ α : Σ l : J, (l ⟶ k₁) × (l ⟶ k₂), t ∈ Set.range (pullback.fst c₁ (F.map α.2.1)).base := by
  have h1 : colimit.ι F k₁ (c₁ t) = colimit.ι F k₂ (c₂ t) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hc]
  obtain ⟨l, d₁, d₂, x, hx₁, -⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff F).1 h1
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := c₁) (g := F.map d₁) t x hx₁.symm
  exact ⟨⟨l, d₁, d₂⟩, z, hz⟩

/-- On the pieces of `exists_mem_range_pullback_fst`, the second map factors through the common member.
Source: Mathlib `CategoryTheory.Limits.colimit.w` and `pullback.condition` (colimit maps of open immersions are
monomorphisms; checked against Mathlib source). -/
theorem fst_comp_eq {T : Scheme.{u}} {k₁ k₂ l : J} (c₁ : T ⟶ F.obj k₁) (c₂ : T ⟶ F.obj k₂)
    (hc : c₁ ≫ colimit.ι F k₁ = c₂ ≫ colimit.ι F k₂) (d₁ : l ⟶ k₁) (d₂ : l ⟶ k₂) :
    pullback.fst c₁ (F.map d₁) ≫ c₂ = pullback.snd c₁ (F.map d₁) ≫ F.map d₂ := by
  rw [← cancel_mono (colimit.ι F k₂), Category.assoc, Category.assoc, colimit.w, ← hc, ← Category.assoc,
    pullback.condition, Category.assoc, colimit.w]

/-- A point of `T` lies in the pullback of some piece of an open cover.
Source: Mathlib `AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback` (checked against Mathlib source). -/
theorem exists_mem_range_pullback_fst_of_cover {Y T : Scheme.{u}} {A : Type*} {V : A → Scheme.{u}}
    (g : ∀ a, V a ⟶ Y) (hg : ∀ y : Y, ∃ a, y ∈ Set.range (g a).base) (z : T ⟶ Y) (t : T) :
    ∃ a, t ∈ Set.range (pullback.fst z (g a)).base := by
  obtain ⟨a, x, hx⟩ := hg (z t)
  obtain ⟨p, hp, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := z) (g := g a) t x hx.symm
  exact ⟨a, p, hp⟩

variable {F} (N : ∀ i, (F.obj i).Modules)
  (θ : ∀ {i j : J} (h : i ⟶ j), (Scheme.Modules.pullback (F.map h)).obj (N j) ≅ N i)

/-- The transition map between two members over a common member. Source: Stacks Project (2024),
Section 6.33 (glueing sheaves; citation not checked against the text). -/
def tr {k i₁ i₂ : J} (a : k ⟶ i₁) (b : k ⟶ i₂) :
    (Scheme.Modules.pullback (F.map a)).obj (N i₁) ⟶ (Scheme.Modules.pullback (F.map b)).obj (N i₂) :=
  (θ a).hom ≫ (θ b).inv

omit [Quiver.IsThin J] [Small.{u} J] [∀ {i j : J} (h : i ⟶ j), IsOpenImmersion (F.map h)]
  [(F ⋙ Scheme.forget).IsLocallyDirected] in
/-- Transition maps compose.
Source: `tr` (above). -/
theorem tr_comp {k i₁ i₂ i₃ : J} (a : k ⟶ i₁) (b : k ⟶ i₂) (c : k ⟶ i₃) :
    tr N θ a b ≫ tr N θ b c = tr N θ a c := by
  simp only [tr, Category.assoc, Iso.inv_hom_id_assoc]

omit [Quiver.IsThin J] [Small.{u} J] [∀ {i j : J} (h : i ⟶ j), IsOpenImmersion (F.map h)]
  [(F ⋙ Scheme.forget).IsLocallyDirected] in
/-- The transition map from a member to itself is the identity.
Source: `tr` (above). -/
theorem tr_self {k i : J} (a : k ⟶ i) : tr N θ a a = 𝟙 _ := by
  simp only [tr, Iso.hom_inv_id]

omit [Quiver.IsThin J] [Small.{u} J] [∀ {i j : J} (h : i ⟶ j), IsOpenImmersion (F.map h)]
  [(F ⋙ Scheme.forget).IsLocallyDirected] in
/-- Pullback of a transition map along a diagram map, from the composition rule of `θ`. Source:
Stacks Project (2024), Section 6.33 (cocycle condition; citation not checked against the text). -/
theorem ph_tr (hθ : ∀ {i j k : J} (h₁ : i ⟶ j) (h₂ : j ⟶ k),
      θ (h₁ ≫ h₂) = (Scheme.Modules.pullbackCongr (F.map_comp h₁ h₂)).app (N k) ≪≫
        ((Scheme.Modules.pullbackComp (F.map h₁) (F.map h₂)).app (N k)).symm ≪≫
        (Scheme.Modules.pullback (F.map h₁)).mapIso (θ h₂) ≪≫ θ h₁)
    {l k i₁ i₂ : J} (d : l ⟶ k) (a : k ⟶ i₁) (b : k ⟶ i₂) (a' : l ⟶ i₁) (b' : l ⟶ i₂)
    (ha : d ≫ a = a') (hb : d ≫ b = b') (h₁ : F.map d ≫ F.map a = F.map a') (h₂ : F.map d ≫ F.map b = F.map b') :
    ph (tr N θ a b) (F.map d) (F.map a') (F.map b') h₁ h₂ = tr N θ a' b' := by
  subst ha hb
  simp only [ph, tr, pc, hθ d a, hθ d b, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.mapIso_inv, Iso.app_hom, Iso.app_inv,
    CategoryTheory.Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc, Scheme.Modules.pullbackCongr,
    eqToIso.hom, eqToIso.inv, eqToHom_app]

omit [Quiver.IsThin J] [Small.{u} J] [∀ {i j : J} (h : i ⟶ j), IsOpenImmersion (F.map h)]
  [(F ⋙ Scheme.forget).IsLocallyDirected] in
/-- Restricting a pulled-back transition map to a piece factoring through a smaller member.
Source: `ph_ph`, `ph_congr` (ModulesHomGlue) and `ph_tr` (above). -/
theorem ph_ph_tr (hθ : ∀ {i j k : J} (h₁ : i ⟶ j) (h₂ : j ⟶ k),
      θ (h₁ ≫ h₂) = (Scheme.Modules.pullbackCongr (F.map_comp h₁ h₂)).app (N k) ≪≫
        ((Scheme.Modules.pullbackComp (F.map h₁) (F.map h₂)).app (N k)).symm ≪≫
        (Scheme.Modules.pullback (F.map h₁)).mapIso (θ h₂) ≪≫ θ h₁)
    {Z T : Scheme.{u}} {k l i₁ i₂ : J} (z : Z ⟶ T) (c : T ⟶ F.obj k) (e : Z ⟶ F.obj l) (d : l ⟶ k)
    (hzc : z ≫ c = e ≫ F.map d) (a : k ⟶ i₁) (b : k ⟶ i₂) (a' : l ⟶ i₁) (b' : l ⟶ i₂) (ha : d ≫ a = a')
    (hb : d ≫ b = b') (G₁ : T ⟶ F.obj i₁) (G₂ : T ⟶ F.obj i₂) (h₁ : c ≫ F.map a = G₁) (h₂ : c ≫ F.map b = G₂)
    (h₁' : z ≫ G₁ = e ≫ F.map a') (h₂' : z ≫ G₂ = e ≫ F.map b') :
    ph (ph (tr N θ a b) c G₁ G₂ h₁ h₂) z (e ≫ F.map a') (e ≫ F.map b') h₁' h₂' =
      ph (tr N θ a' b') e (e ≫ F.map a') (e ≫ F.map b') rfl rfl := by
  subst ha hb
  have hh₁ : (z ≫ c) ≫ F.map a = e ≫ F.map (d ≫ a) := by rw [Category.assoc, h₁, h₁']
  have hh₂ : (z ≫ c) ≫ F.map b = e ≫ F.map (d ≫ b) := by rw [Category.assoc, h₂, h₂']
  have kk₁ : (e ≫ F.map d) ≫ F.map a = e ≫ F.map (d ≫ a) := by rw [Category.assoc, F.map_comp]
  have kk₂ : (e ≫ F.map d) ≫ F.map b = e ≫ F.map (d ≫ b) := by rw [Category.assoc, F.map_comp]
  rw [ph_ph _ _ _ _ _ _ _ _ _ _ _ hh₁ hh₂, ph_congr _ hzc _ _ hh₁ hh₂ kk₁ kk₂,
    ← ph_ph (tr N θ a b) (F.map d) (F.map (d ≫ a)) (F.map (d ≫ b)) (F.map_comp d a).symm (F.map_comp d b).symm
      e (e ≫ F.map (d ≫ a)) (e ≫ F.map (d ≫ b)) rfl rfl kk₁ kk₂,
    ph_tr N θ hθ d a b (d ≫ a) (d ≫ b) rfl rfl _ _]

/-- **Compatibility of transition maps.** Two factorizations of the same pair of maps through members give the
same pulled-back transition map. Source: Stacks Project (2024), Section 6.33 (glueing sheaves; citation not
checked against the text); here from `ph_ext` over the cover of `exists_mem_range_pullback_fst` and thinness of
the diagram. -/
theorem ph_tr_eq (hθ : ∀ {i j k : J} (h₁ : i ⟶ j) (h₂ : j ⟶ k),
      θ (h₁ ≫ h₂) = (Scheme.Modules.pullbackCongr (F.map_comp h₁ h₂)).app (N k) ≪≫
        ((Scheme.Modules.pullbackComp (F.map h₁) (F.map h₂)).app (N k)).symm ≪≫
        (Scheme.Modules.pullback (F.map h₁)).mapIso (θ h₂) ≪≫ θ h₁)
    {T : Scheme.{u}} {k₁ k₂ i₁ i₂ : J} (c₁ : T ⟶ F.obj k₁) (c₂ : T ⟶ F.obj k₂) (a₁ : k₁ ⟶ i₁) (b₁ : k₁ ⟶ i₂)
    (a₂ : k₂ ⟶ i₁) (b₂ : k₂ ⟶ i₂) (G₁ : T ⟶ F.obj i₁) (G₂ : T ⟶ F.obj i₂) (h₁ : c₁ ≫ F.map a₁ = G₁)
    (h₂ : c₁ ≫ F.map b₁ = G₂) (h₁' : c₂ ≫ F.map a₂ = G₁) (h₂' : c₂ ≫ F.map b₂ = G₂) :
    ph (tr N θ a₁ b₁) c₁ G₁ G₂ h₁ h₂ = ph (tr N θ a₂ b₂) c₂ G₁ G₂ h₁' h₂' := by
  have hc : c₁ ≫ colimit.ι F k₁ = c₂ ≫ colimit.ι F k₂ := by
    rw [← colimit.w F a₁, ← Category.assoc, h₁, ← h₁', Category.assoc, colimit.w]
  refine ph_ext (fun α : (Σ l : J, (l ⟶ k₁) × (l ⟶ k₂)) ↦ pullback.fst c₁ (F.map α.2.1))
    (exists_mem_range_pullback_fst F c₁ c₂ hc) (fun α ↦ ?_)
  obtain ⟨l, d₁, d₂⟩ := α
  dsimp only
  have hu₁ : pullback.fst c₁ (F.map d₁) ≫ c₁ = pullback.snd c₁ (F.map d₁) ≫ F.map d₁ := pullback.condition
  have hu₂ := fst_comp_eq F c₁ c₂ hc d₁ d₂
  have ea : d₂ ≫ a₂ = d₁ ≫ a₁ := Subsingleton.elim _ _
  have eb : d₂ ≫ b₂ = d₁ ≫ b₁ := Subsingleton.elim _ _
  have p₁ : pullback.fst c₁ (F.map d₁) ≫ G₁ = pullback.snd c₁ (F.map d₁) ≫ F.map (d₁ ≫ a₁) := by
    rw [← h₁, ← Category.assoc, hu₁, Category.assoc, F.map_comp]
  have p₂ : pullback.fst c₁ (F.map d₁) ≫ G₂ = pullback.snd c₁ (F.map d₁) ≫ F.map (d₁ ≫ b₁) := by
    rw [← h₂, ← Category.assoc, hu₁, Category.assoc, F.map_comp]
  refine ⟨_, _, p₁, p₂, ?_⟩
  rw [ph_ph_tr N θ hθ _ c₁ _ d₁ hu₁ a₁ b₁ (d₁ ≫ a₁) (d₁ ≫ b₁) rfl rfl G₁ G₂ h₁ h₂ p₁ p₂,
    ph_ph_tr N θ hθ _ c₂ _ d₂ hu₂ a₂ b₂ (d₁ ≫ a₁) (d₁ ≫ b₁) ea eb G₁ G₂ h₁' h₂' p₁ p₂]

/-- `φ : f₁^* N i₁ ⟶ f₂^* N i₂` restricts to the transition maps on every piece factoring through a member.
Source: Stacks Project (2024), Section 6.33 (glueing sheaves; citation not checked against the text). -/
def IsLocTr {Y : Scheme.{u}} {i₁ i₂ : J} (f₁ : Y ⟶ F.obj i₁) (f₂ : Y ⟶ F.obj i₂)
    (φ : (Scheme.Modules.pullback f₁).obj (N i₁) ⟶ (Scheme.Modules.pullback f₂).obj (N i₂)) : Prop :=
  ∀ (Z : Scheme.{u}) (z : Z ⟶ Y) (k : J) (c : Z ⟶ F.obj k) (a : k ⟶ i₁) (b : k ⟶ i₂)
    (ha : z ≫ f₁ = c ≫ F.map a) (hb : z ≫ f₂ = c ≫ F.map b),
    ph φ z (c ≫ F.map a) (c ≫ F.map b) ha hb = ph (tr N θ a b) c (c ≫ F.map a) (c ≫ F.map b) rfl rfl

omit [Quiver.IsThin J] [Small.{u} J] [∀ {i j : J} (h : i ⟶ j), IsOpenImmersion (F.map h)]
  [(F ⋙ Scheme.forget).IsLocallyDirected] in
/-- Restrictions of local transition maps are local transition maps.
Source: `ph_ph` (ModulesHomGlue). -/
theorem isLocTr_ph {Y Y' : Scheme.{u}} {i₁ i₂ : J} {f₁ : Y ⟶ F.obj i₁} {f₂ : Y ⟶ F.obj i₂}
    {φ : (Scheme.Modules.pullback f₁).obj (N i₁) ⟶ (Scheme.Modules.pullback f₂).obj (N i₂)}
    (hφ : IsLocTr N θ f₁ f₂ φ) (z₀ : Y' ⟶ Y) (g₁ : Y' ⟶ F.obj i₁) (g₂ : Y' ⟶ F.obj i₂) (h₁ : z₀ ≫ f₁ = g₁)
    (h₂ : z₀ ≫ f₂ = g₂) : IsLocTr N θ g₁ g₂ (ph φ z₀ g₁ g₂ h₁ h₂) := by
  intro Z z k c a b ha hb
  have e₁ : (z ≫ z₀) ≫ f₁ = c ≫ F.map a := by rw [Category.assoc, h₁, ha]
  have e₂ : (z ≫ z₀) ≫ f₂ = c ≫ F.map b := by rw [Category.assoc, h₂, hb]
  rw [ph_ph _ _ _ _ _ _ _ _ _ _ _ e₁ e₂]
  exact hφ Z (z ≫ z₀) k c a b e₁ e₂

omit [Small.{u} J] [∀ {i j : J} (h : i ⟶ j), IsOpenImmersion (F.map h)]
  [(F ⋙ Scheme.forget).IsLocallyDirected] in
/-- The identity is a local transition map on the diagonal (thinness of the diagram).
Source: `ph_id` (ModulesHomGlue) and `tr_self` (above). -/
theorem isLocTr_id {Y : Scheme.{u}} {i : J} (f : Y ⟶ F.obj i) : IsLocTr N θ f f (𝟙 _) := by
  intro Z z k c a b ha hb
  obtain rfl : a = b := Subsingleton.elim _ _
  rw [ph_id, tr_self, ph_id]

omit [Quiver.IsThin J] [Small.{u} J] [∀ {i j : J} (h : i ⟶ j), IsOpenImmersion (F.map h)]
  [(F ⋙ Scheme.forget).IsLocallyDirected] in
/-- One piece of `isLocTr_comp`.
Source: `ph_ph`, `ph_comp` (ModulesHomGlue), `tr_comp` and `ph_ph_tr` (above). -/
theorem isLocTr_comp_piece (hθ : ∀ {i j k : J} (h₁ : i ⟶ j) (h₂ : j ⟶ k),
      θ (h₁ ≫ h₂) = (Scheme.Modules.pullbackCongr (F.map_comp h₁ h₂)).app (N k) ≪≫
        ((Scheme.Modules.pullbackComp (F.map h₁) (F.map h₂)).app (N k)).symm ≪≫
        (Scheme.Modules.pullback (F.map h₁)).mapIso (θ h₂) ≪≫ θ h₁)
    {Y Z W : Scheme.{u}} {i₁ i₂ i₃ k l : J} {f₁ : Y ⟶ F.obj i₁} {f₂ : Y ⟶ F.obj i₂} {f₃ : Y ⟶ F.obj i₃}
    {φ : (Scheme.Modules.pullback f₁).obj (N i₁) ⟶ (Scheme.Modules.pullback f₂).obj (N i₂)}
    {φ' : (Scheme.Modules.pullback f₂).obj (N i₂) ⟶ (Scheme.Modules.pullback f₃).obj (N i₃)}
    (hφ : IsLocTr N θ f₁ f₂ φ) (hφ' : IsLocTr N θ f₂ f₃ φ')
    (z : Z ⟶ Y) (c : Z ⟶ F.obj k) (a : k ⟶ i₁) (b : k ⟶ i₃) (ha : z ≫ f₁ = c ≫ F.map a)
    (hb : z ≫ f₃ = c ≫ F.map b) (u : W ⟶ Z) (e : W ⟶ F.obj l) (d₁ : l ⟶ k) (d₂ : l ⟶ i₂)
    (hu₁ : u ≫ c = e ≫ F.map d₁) (hu₂ : u ≫ z ≫ f₂ = e ≫ F.map d₂)
    (h₁ : u ≫ c ≫ F.map a = e ≫ F.map (d₁ ≫ a)) (h₂ : u ≫ c ≫ F.map b = e ≫ F.map (d₁ ≫ b)) :
    ph (ph (φ ≫ φ') z (c ≫ F.map a) (c ≫ F.map b) ha hb) u (e ≫ F.map (d₁ ≫ a)) (e ≫ F.map (d₁ ≫ b)) h₁ h₂ =
      ph (ph (tr N θ a b) c (c ≫ F.map a) (c ≫ F.map b) rfl rfl) u (e ≫ F.map (d₁ ≫ a))
        (e ≫ F.map (d₁ ≫ b)) h₁ h₂ := by
  have ha' : (u ≫ z) ≫ f₁ = e ≫ F.map (d₁ ≫ a) := by rw [Category.assoc, ha, h₁]
  have hb' : (u ≫ z) ≫ f₂ = e ≫ F.map d₂ := by rw [Category.assoc, hu₂]
  have hc' : (u ≫ z) ≫ f₃ = e ≫ F.map (d₁ ≫ b) := by rw [Category.assoc, hb, h₂]
  rw [ph_ph _ _ _ _ _ _ _ _ _ _ _ ha' hc', ← ph_comp φ φ' (u ≫ z) _ (e ≫ F.map d₂) _ ha' hb' hc',
    hφ _ (u ≫ z) l e (d₁ ≫ a) d₂ ha' hb', hφ' _ (u ≫ z) l e d₂ (d₁ ≫ b) hb' hc', ph_comp, tr_comp,
    ph_ph_tr N θ hθ u c e d₁ hu₁ a b (d₁ ≫ a) (d₁ ≫ b) rfl rfl _ _ rfl rfl h₁ h₂]

/-- Local transition maps compose.
Source: `ph_ext` (ModulesHomGlue) over the cover of `exists_mem_range_pullback_fst`, and `isLocTr_comp_piece`. -/
theorem isLocTr_comp (hθ : ∀ {i j k : J} (h₁ : i ⟶ j) (h₂ : j ⟶ k),
      θ (h₁ ≫ h₂) = (Scheme.Modules.pullbackCongr (F.map_comp h₁ h₂)).app (N k) ≪≫
        ((Scheme.Modules.pullbackComp (F.map h₁) (F.map h₂)).app (N k)).symm ≪≫
        (Scheme.Modules.pullback (F.map h₁)).mapIso (θ h₂) ≪≫ θ h₁)
    {Y : Scheme.{u}} {i₁ i₂ i₃ : J} {f₁ : Y ⟶ F.obj i₁} {f₂ : Y ⟶ F.obj i₂} {f₃ : Y ⟶ F.obj i₃}
    (w : f₁ ≫ colimit.ι F i₁ = f₂ ≫ colimit.ι F i₂)
    {φ : (Scheme.Modules.pullback f₁).obj (N i₁) ⟶ (Scheme.Modules.pullback f₂).obj (N i₂)}
    {φ' : (Scheme.Modules.pullback f₂).obj (N i₂) ⟶ (Scheme.Modules.pullback f₃).obj (N i₃)}
    (hφ : IsLocTr N θ f₁ f₂ φ) (hφ' : IsLocTr N θ f₂ f₃ φ') : IsLocTr N θ f₁ f₃ (φ ≫ φ') := by
  intro Z z k c a b ha hb
  have hc : c ≫ colimit.ι F k = (z ≫ f₂) ≫ colimit.ι F i₂ := by
    rw [Category.assoc, ← w, ← Category.assoc, ha, Category.assoc, colimit.w]
  refine ph_ext (fun α : (Σ l : J, (l ⟶ k) × (l ⟶ i₂)) ↦ pullback.fst c (F.map α.2.1))
    (exists_mem_range_pullback_fst F c (z ≫ f₂) hc) (fun α ↦ ?_)
  obtain ⟨l, d₁, d₂⟩ := α
  have hu₁ : pullback.fst c (F.map d₁) ≫ c = pullback.snd c (F.map d₁) ≫ F.map d₁ := pullback.condition
  have h₁ : pullback.fst c (F.map d₁) ≫ c ≫ F.map a = pullback.snd c (F.map d₁) ≫ F.map (d₁ ≫ a) := by
    rw [← Category.assoc, hu₁, Category.assoc, F.map_comp]
  have h₂ : pullback.fst c (F.map d₁) ≫ c ≫ F.map b = pullback.snd c (F.map d₁) ≫ F.map (d₁ ≫ b) := by
    rw [← Category.assoc, hu₁, Category.assoc, F.map_comp]
  exact ⟨_, _, h₁, h₂, isLocTr_comp_piece N θ hθ hφ hφ' z c a b ha hb _ _ d₁ d₂ hu₁
    (fst_comp_eq F c (z ≫ f₂) hc d₁ d₂) h₁ h₂⟩

/-- Local transition maps are unique.
Source: `ph_ext` (ModulesHomGlue) over the cover of `exists_mem_range_pullback_fst`. -/
theorem isLocTr_unique {Y : Scheme.{u}} {i₁ i₂ : J} {f₁ : Y ⟶ F.obj i₁} {f₂ : Y ⟶ F.obj i₂}
    (w : f₁ ≫ colimit.ι F i₁ = f₂ ≫ colimit.ι F i₂)
    {φ φ' : (Scheme.Modules.pullback f₁).obj (N i₁) ⟶ (Scheme.Modules.pullback f₂).obj (N i₂)}
    (hφ : IsLocTr N θ f₁ f₂ φ) (hφ' : IsLocTr N θ f₁ f₂ φ') : φ = φ' := by
  refine ph_ext (fun α : (Σ k : J, (k ⟶ i₁) × (k ⟶ i₂)) ↦ pullback.fst f₁ (F.map α.2.1))
    (exists_mem_range_pullback_fst F f₁ f₂ w) (fun α ↦ ?_)
  obtain ⟨k, a, b⟩ := α
  have h₁ : pullback.fst f₁ (F.map a) ≫ f₁ = pullback.snd f₁ (F.map a) ≫ F.map a := pullback.condition
  have h₂ := fst_comp_eq F f₁ f₂ w a b
  exact ⟨_, _, h₁, h₂, (hφ _ _ k _ a b h₁ h₂).trans (hφ' _ _ k _ a b h₁ h₂).symm⟩

/-- The local piece of the glued transition map. Source: Stacks Project (2024), Section 6.33
(glueing sheaves; citation not checked against the text). -/
def locPiece {Y : Scheme.{u}} {i₁ i₂ : J} (f₁ : Y ⟶ F.obj i₁) (f₂ : Y ⟶ F.obj i₂)
    (w : f₁ ≫ colimit.ι F i₁ = f₂ ≫ colimit.ι F i₂) (α : Σ k : J, (k ⟶ i₁) × (k ⟶ i₂)) :
    (Scheme.Modules.pullback (pullback.fst f₁ (F.map α.2.1))).obj ((Scheme.Modules.pullback f₁).obj (N i₁)) ⟶
      (Scheme.Modules.pullback (pullback.fst f₁ (F.map α.2.1))).obj ((Scheme.Modules.pullback f₂).obj (N i₂)) :=
  (pc _ f₁ _ pullback.condition (N i₁)).hom ≫
    ph (tr N θ α.2.1 α.2.2) (pullback.snd f₁ (F.map α.2.1)) _ _ rfl rfl ≫
      (pc _ f₂ _ (fst_comp_eq F f₁ f₂ w α.2.1 α.2.2) (N i₂)).inv

/-- `ph` of a local piece.
Source: `ph_conj` and `ph_ph` (ModulesHomGlue). -/
theorem ph_locPiece {Y T : Scheme.{u}} {i₁ i₂ : J} (f₁ : Y ⟶ F.obj i₁) (f₂ : Y ⟶ F.obj i₂)
    (w : f₁ ≫ colimit.ι F i₁ = f₂ ≫ colimit.ι F i₂) (α : Σ k : J, (k ⟶ i₁) × (k ⟶ i₂))
    (t : T ⟶ pullback f₁ (F.map α.2.1)) (q : T ⟶ Y) (h : t ≫ pullback.fst f₁ (F.map α.2.1) = q) :
    ph (locPiece N θ f₁ f₂ w α) t q q h h =
      (pc q f₁ (q ≫ f₁) rfl (N i₁)).hom ≫
        ph (tr N θ α.2.1 α.2.2) (t ≫ pullback.snd f₁ (F.map α.2.1)) (q ≫ f₁) (q ≫ f₂)
          (by rw [Category.assoc, ← pullback.condition, ← Category.assoc, h])
          (by rw [Category.assoc, ← fst_comp_eq F f₁ f₂ w α.2.1 α.2.2, ← Category.assoc, h]) ≫
        (pc q f₂ (q ≫ f₂) rfl (N i₂)).inv := by
  have k₁ : t ≫ pullback.snd f₁ (F.map α.2.1) ≫ F.map α.2.1 = q ≫ f₁ := by
    rw [← pullback.condition, ← Category.assoc, h]
  have k₂ : t ≫ pullback.snd f₁ (F.map α.2.1) ≫ F.map α.2.2 = q ≫ f₂ := by
    rw [← fst_comp_eq F f₁ f₂ w α.2.1 α.2.2, ← Category.assoc, h]
  have m₁ : (t ≫ pullback.snd f₁ (F.map α.2.1)) ≫ F.map α.2.1 = q ≫ f₁ := by rw [Category.assoc, k₁]
  have m₂ : (t ≫ pullback.snd f₁ (F.map α.2.1)) ≫ F.map α.2.2 = q ≫ f₂ := by rw [Category.assoc, k₂]
  rw [locPiece, ph_conj _ _ _ _ _ _ t q h (q ≫ f₁) (q ≫ f₂) rfl rfl k₁ k₂, ph_ph _ _ _ _ _ _ _ _ _ _ _ m₁ m₂]

/-- One piece of `exists_isLocTr`.
Source: `ph_ph`, `ph_congr`, `ph_of_map_eq` (ModulesHomGlue) and `ph_tr_eq` (above). -/
theorem exists_isLocTr_piece (hθ : ∀ {i j k : J} (h₁ : i ⟶ j) (h₂ : j ⟶ k),
      θ (h₁ ≫ h₂) = (Scheme.Modules.pullbackCongr (F.map_comp h₁ h₂)).app (N k) ≪≫
        ((Scheme.Modules.pullbackComp (F.map h₁) (F.map h₂)).app (N k)).symm ≪≫
        (Scheme.Modules.pullback (F.map h₁)).mapIso (θ h₂) ≪≫ θ h₁)
    {Y Z W V : Scheme.{u}} {i₁ i₂ k k' : J} {f₁ : Y ⟶ F.obj i₁} {f₂ : Y ⟶ F.obj i₂}
    (φ : (Scheme.Modules.pullback f₁).obj (N i₁) ⟶ (Scheme.Modules.pullback f₂).obj (N i₂))
    (z : Z ⟶ Y) (c : Z ⟶ F.obj k) (a : k ⟶ i₁) (b : k ⟶ i₂) (ha : z ≫ f₁ = c ≫ F.map a)
    (hb : z ≫ f₂ = c ≫ F.map b) (s : W ⟶ Z) (t : W ⟶ V) (g : V ⟶ Y) (hs : s ≫ z = t ≫ g) (e : V ⟶ F.obj k')
    (a' : k' ⟶ i₁) (b' : k' ⟶ i₂) (he₁ : g ≫ f₁ = e ≫ F.map a') (he₂ : g ≫ f₂ = e ≫ F.map b')
    (hφ : (Scheme.Modules.pullback g).map φ = (pc g f₁ _ he₁ (N i₁)).hom ≫
      ph (tr N θ a' b') e (e ≫ F.map a') (e ≫ F.map b') rfl rfl ≫ (pc g f₂ _ he₂ (N i₂)).inv)
    (h₁ : s ≫ c ≫ F.map a = (t ≫ g) ≫ f₁) (h₂ : s ≫ c ≫ F.map b = (t ≫ g) ≫ f₂) :
    ph (ph φ z (c ≫ F.map a) (c ≫ F.map b) ha hb) s ((t ≫ g) ≫ f₁) ((t ≫ g) ≫ f₂) h₁ h₂ =
      ph (ph (tr N θ a b) c (c ≫ F.map a) (c ≫ F.map b) rfl rfl) s ((t ≫ g) ≫ f₁) ((t ≫ g) ≫ f₂) h₁ h₂ := by
  have q₁ : (s ≫ z) ≫ f₁ = (t ≫ g) ≫ f₁ := by rw [hs]
  have q₂ : (s ≫ z) ≫ f₂ = (t ≫ g) ≫ f₂ := by rw [hs]
  have kt₁ : t ≫ e ≫ F.map a' = (t ≫ g) ≫ f₁ := by rw [Category.assoc, he₁]
  have kt₂ : t ≫ e ≫ F.map b' = (t ≫ g) ≫ f₂ := by rw [Category.assoc, he₂]
  have m₁ : (t ≫ e) ≫ F.map a' = (t ≫ g) ≫ f₁ := by rw [Category.assoc, kt₁]
  have m₂ : (t ≫ e) ≫ F.map b' = (t ≫ g) ≫ f₂ := by rw [Category.assoc, kt₂]
  have n₁ : (s ≫ c) ≫ F.map a = (t ≫ g) ≫ f₁ := by rw [Category.assoc, h₁]
  have n₂ : (s ≫ c) ≫ F.map b = (t ≫ g) ≫ f₂ := by rw [Category.assoc, h₂]
  rw [ph_ph _ _ _ _ _ _ _ _ _ _ _ q₁ q₂, ph_congr _ hs _ _ q₁ q₂ rfl rfl,
    ph_of_map_eq φ g _ _ he₁ he₂ _ hφ t _ _ rfl rfl kt₁ kt₂, ph_ph _ _ _ _ _ _ _ _ _ _ _ m₁ m₂,
    ph_ph _ _ _ _ _ _ _ _ _ _ _ n₁ n₂]
  exact ph_tr_eq N θ hθ (t ≫ e) (s ≫ c) a' b' a b _ _ m₁ m₂ n₁ n₂

/-- **Existence of local transition maps.**
Source: `exists_hom_of_openCover` (ModulesHomGlue) over the cover of `exists_mem_range_pullback_fst`, with
compatibility from `ph_tr_eq`. -/
theorem exists_isLocTr (hθ : ∀ {i j k : J} (h₁ : i ⟶ j) (h₂ : j ⟶ k),
      θ (h₁ ≫ h₂) = (Scheme.Modules.pullbackCongr (F.map_comp h₁ h₂)).app (N k) ≪≫
        ((Scheme.Modules.pullbackComp (F.map h₁) (F.map h₂)).app (N k)).symm ≪≫
        (Scheme.Modules.pullback (F.map h₁)).mapIso (θ h₂) ≪≫ θ h₁)
    {Y : Scheme.{u}} {i₁ i₂ : J} (f₁ : Y ⟶ F.obj i₁) (f₂ : Y ⟶ F.obj i₂)
    (w : f₁ ≫ colimit.ι F i₁ = f₂ ≫ colimit.ι F i₂) :
    ∃ φ : (Scheme.Modules.pullback f₁).obj (N i₁) ⟶ (Scheme.Modules.pullback f₂).obj (N i₂),
      IsLocTr N θ f₁ f₂ φ := by
  have hcov := exists_mem_range_pullback_fst F f₁ f₂ w
  obtain ⟨φ, hφ⟩ := exists_hom_of_openCover
    (fun α : (Σ k : J, (k ⟶ i₁) × (k ⟶ i₂)) ↦ pullback.fst f₁ (F.map α.2.1)) hcov _ _
    (locPiece N θ f₁ f₂ w) (fun α β T q t₁ t₂ h₁ h₂ ↦ by
      rw [ph_locPiece N θ f₁ f₂ w α t₁ q h₁, ph_locPiece N θ f₁ f₂ w β t₂ q h₂]
      exact congrArg (fun x ↦ (pc q f₁ (q ≫ f₁) rfl (N i₁)).hom ≫ x ≫ (pc q f₂ (q ≫ f₂) rfl (N i₂)).inv)
        (ph_tr_eq N θ hθ _ _ _ _ _ _ _ _ _ _ _ _))
  refine ⟨φ, fun Z z k c a b ha hb ↦ ?_⟩
  refine ph_ext (fun α : (Σ k : J, (k ⟶ i₁) × (k ⟶ i₂)) ↦ pullback.fst z (pullback.fst f₁ (F.map α.2.1)))
    (exists_mem_range_pullback_fst_of_cover _ hcov z) (fun α ↦ ?_)
  have hs : pullback.fst z (pullback.fst f₁ (F.map α.2.1)) ≫ z =
      pullback.snd z (pullback.fst f₁ (F.map α.2.1)) ≫ pullback.fst f₁ (F.map α.2.1) := pullback.condition
  have h₁ : pullback.fst z (pullback.fst f₁ (F.map α.2.1)) ≫ c ≫ F.map a =
      (pullback.snd z (pullback.fst f₁ (F.map α.2.1)) ≫ pullback.fst f₁ (F.map α.2.1)) ≫ f₁ := by
    rw [← hs, Category.assoc, ha]
  have h₂ : pullback.fst z (pullback.fst f₁ (F.map α.2.1)) ≫ c ≫ F.map b =
      (pullback.snd z (pullback.fst f₁ (F.map α.2.1)) ≫ pullback.fst f₁ (F.map α.2.1)) ≫ f₂ := by
    rw [← hs, Category.assoc, hb]
  exact ⟨_, _, h₁, h₂, exists_isLocTr_piece N θ hθ φ z c a b ha hb _ _ _ hs _ α.2.1 α.2.2 pullback.condition
    (fst_comp_eq F f₁ f₂ w α.2.1 α.2.2) (hφ α) h₁ h₂⟩

/-- The glued transition morphism: the local transition map of `exists_isLocTr`. Source: Stacks
Project (2024), Section 6.33 (glueing sheaves; citation not checked against the text). -/
def glueHom (hθ : ∀ {i j k : J} (h₁ : i ⟶ j) (h₂ : j ⟶ k),
      θ (h₁ ≫ h₂) = (Scheme.Modules.pullbackCongr (F.map_comp h₁ h₂)).app (N k) ≪≫
        ((Scheme.Modules.pullbackComp (F.map h₁) (F.map h₂)).app (N k)).symm ≪≫
        (Scheme.Modules.pullback (F.map h₁)).mapIso (θ h₂) ≪≫ θ h₁) {Y : Scheme.{u}} {i₁ i₂ : J} (f₁ : Y ⟶ F.obj i₁) (f₂ : Y ⟶ F.obj i₂)
    (w : f₁ ≫ colimit.ι F i₁ = f₂ ≫ colimit.ι F i₂) :
    (Scheme.Modules.pullback f₁).obj (N i₁) ⟶ (Scheme.Modules.pullback f₂).obj (N i₂) :=
  (exists_isLocTr N θ hθ f₁ f₂ w).choose

/-- The glued transition morphism is a local transition map.
Source: `exists_isLocTr` (above). -/
theorem glueHom_spec (hθ : ∀ {i j k : J} (h₁ : i ⟶ j) (h₂ : j ⟶ k),
      θ (h₁ ≫ h₂) = (Scheme.Modules.pullbackCongr (F.map_comp h₁ h₂)).app (N k) ≪≫
        ((Scheme.Modules.pullbackComp (F.map h₁) (F.map h₂)).app (N k)).symm ≪≫
        (Scheme.Modules.pullback (F.map h₁)).mapIso (θ h₂) ≪≫ θ h₁) {Y : Scheme.{u}} {i₁ i₂ : J} (f₁ : Y ⟶ F.obj i₁) (f₂ : Y ⟶ F.obj i₂)
    (w : f₁ ≫ colimit.ι F i₁ = f₂ ≫ colimit.ι F i₂) : IsLocTr N θ f₁ f₂ (glueHom N θ hθ f₁ f₂ w) :=
  (exists_isLocTr N θ hθ f₁ f₂ w).choose_spec

/-- Characterization of the glued transition morphism.
Source: `isLocTr_unique` (above). -/
theorem glueHom_eq (hθ : ∀ {i j k : J} (h₁ : i ⟶ j) (h₂ : j ⟶ k),
      θ (h₁ ≫ h₂) = (Scheme.Modules.pullbackCongr (F.map_comp h₁ h₂)).app (N k) ≪≫
        ((Scheme.Modules.pullbackComp (F.map h₁) (F.map h₂)).app (N k)).symm ≪≫
        (Scheme.Modules.pullback (F.map h₁)).mapIso (θ h₂) ≪≫ θ h₁) {Y : Scheme.{u}} {i₁ i₂ : J} (f₁ : Y ⟶ F.obj i₁) (f₂ : Y ⟶ F.obj i₂)
    (w : f₁ ≫ colimit.ι F i₁ = f₂ ≫ colimit.ι F i₂)
    {φ : (Scheme.Modules.pullback f₁).obj (N i₁) ⟶ (Scheme.Modules.pullback f₂).obj (N i₂)}
    (hφ : IsLocTr N θ f₁ f₂ φ) : glueHom N θ hθ f₁ f₂ w = φ :=
  isLocTr_unique N θ w (glueHom_spec N θ hθ f₁ f₂ w) hφ

/-- The descent datum for the open cover of the colimit by the members.
Source: Mathlib `CategoryTheory.Pseudofunctor.DescentData` (checked against Mathlib source); Stacks Project
(2024), Section 6.33 (descent data for open coverings; citation not checked against the text). -/
def descentDatum (hθ : ∀ {i j k : J} (h₁ : i ⟶ j) (h₂ : j ⟶ k),
      θ (h₁ ≫ h₂) = (Scheme.Modules.pullbackCongr (F.map_comp h₁ h₂)).app (N k) ≪≫
        ((Scheme.Modules.pullbackComp (F.map h₁) (F.map h₂)).app (N k)).symm ≪≫
        (Scheme.Modules.pullback (F.map h₁)).mapIso (θ h₂) ≪≫ θ h₁) : (Mdl.{u}).DescentData (fun i : J ↦ colimit.ι F i) where
  obj := N
  hom _ _ _ _ f₁ f₂ hf₁ hf₂ := glueHom N θ hθ f₁ f₂ (hf₁.trans hf₂.symm)
  pullHom_hom _ _ g _ _ _ _ _ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ :=
    (pullHom_eq_ph _ g gf₁ gf₂ hgf₁ hgf₂).trans (glueHom_eq N θ hθ gf₁ gf₂ _
      (isLocTr_ph N θ (glueHom_spec N θ hθ f₁ f₂ (hf₁.trans hf₂.symm)) g gf₁ gf₂ hgf₁ hgf₂)).symm
  hom_self _ _ _ g _ := glueHom_eq N θ hθ g g _ (isLocTr_id N θ g)
  hom_comp _ _ _ _ _ f₁ f₂ f₃ hf₁ hf₂ hf₃ := (glueHom_eq N θ hθ f₁ f₃ _ (isLocTr_comp N θ hθ
    (hf₁.trans hf₂.symm) (glueHom_spec N θ hθ f₁ f₂ _) (glueHom_spec N θ hθ f₂ f₃ (hf₂.trans hf₃.symm)))).symm

/-- **Gluing along a thin locally directed diagram of open immersions.** Source: Hartshorne, *Algebraic Geometry*
(1977), Ch. II, Ex. 1.22 (glueing sheaves; citation not checked against the text); FLT port of
anthropics/fermats-last-theorem at 6e837e75, `Scheme.Modules.toDescentData_essSurj_of_openCover` (checked against
source); Mathlib `AlgebraicGeometry.Scheme.IsLocallyDirected.ι_jointly_surjective` (checked against Mathlib
source). -/
theorem exists_glue (hθ : ∀ {i j k : J} (h₁ : i ⟶ j) (h₂ : j ⟶ k),
      θ (h₁ ≫ h₂) = (Scheme.Modules.pullbackCongr (F.map_comp h₁ h₂)).app (N k) ≪≫
        ((Scheme.Modules.pullbackComp (F.map h₁) (F.map h₂)).app (N k)).symm ≪≫
        (Scheme.Modules.pullback (F.map h₁)).mapIso (θ h₂) ≪≫ θ h₁) :
    ∃ Ng : (colimit F).Modules, ∀ i, Nonempty ((Scheme.Modules.pullback (colimit.ι F i)).obj Ng ≅ N i) := by
  have : (Mdl.{u}.toDescentData (fun i : J ↦ colimit.ι F i)).EssSurj :=
    Scheme.Modules.toDescentData_essSurj_of_openCover (fun i : J ↦ colimit.ι F i) (fun y ↦ by
      obtain ⟨i, x, hx⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective F y
      exact ⟨i, x, hx⟩)
  let e := (Mdl.{u}.toDescentData (fun i : J ↦ colimit.ι F i)).objObjPreimageIso (descentDatum N θ hθ)
  refine ⟨(Mdl.{u}.toDescentData (fun i : J ↦ colimit.ι F i)).objPreimage (descentDatum N θ hθ),
    fun i ↦ ⟨⟨e.hom.hom i, e.inv.hom i, ?_, ?_⟩⟩⟩
  · have h := Pseudofunctor.DescentData.comp_hom e.hom e.inv i
    rw [e.hom_inv_id, Pseudofunctor.DescentData.id_hom] at h
    exact h.symm
  · have h := Pseudofunctor.DescentData.comp_hom e.inv e.hom i
    rw [e.inv_hom_id, Pseudofunctor.DescentData.id_hom] at h
    exact h.symm

end HodgeLean.Foundations.Library.Families.ModulesGlueLocallyDirectedTools
