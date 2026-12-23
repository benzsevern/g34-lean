module

public import HodgeLean.Foundations.Library.SheafLocalSystem.OfLocallyConstantProofs
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import HodgeLean.Foundations.Library.LocalSystem.VHSTransferDefs

@[expose] public section

/-!
# The local system of a locally constant sheaf (unit C2 of the Leray chain C)

For a locally constant sheaf `F` of finite `ℚ`-modules on `B` (`IsLocallyConstantSheaf`),
`d1_LocalSystem.ofLocallyConstant F hF` is the rational local system whose fibre at `x` is the
stalk `F_x` (`ofLocallyConstant_fiber`) and whose transport along a homotopy class of paths is
the monodromy of the étalé covering (`ofLocallyConstant_transport`); along a path inside an open
`U`, it carries the germ of a section of `F` over `U` to the germ of the same section
(`ofLocallyConstant_transport_germ`).

On a locally path-connected base, the sheaf of flat sections of `ofLocallyConstant F hF` (unit
C1, `d1_LocalSystem.toSheaf`) is isomorphic to `F` (`toSheaf_ofLocallyConstant`): a section of
`F` goes to the flat family of its germs. A morphism of sheaves commutes with transport
(`ofLocallyConstant_transport_map`), so an isomorphism `F ≅ G` of locally constant sheaves gives
a flat isomorphism of their local systems (`sheafIsoFlatIso`, the bridge unit C19 reads).

Semilocal simple connectedness is not needed for these statements: the étalé space of a locally
constant sheaf is a covering space over any base, and homotopy lifting holds for every covering
map.

Scope: general topology and sheaf theory; no G34 term. Used in
`sheafIsoFlatIso`. Not claimed here: that `ofLocallyConstant L.toSheaf` is flat-isomorphic to
`L` for an arbitrary path.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace

namespace HodgeLean.Foundations.Program

namespace d1_LocalSystem

variable {B : Type} [TopologicalSpace B]

/-- Transport of germs along a path inside `U` carries the germ of a section over `U` at the start
to its germ at the end. Source: Kashiwara–Schapira, *Sheaves on Manifolds*, Grundlehren 292 (1990),
§2.7 (citation not checked against the text); Mathlib `IsCoveringMap.monodromy_eq_apply_one`. Paper
silent (lem:gm treats local systems as locally constant sheaves); standard source: Iversen,
Cohomology of Sheaves, I.8 / Kashiwara-Schapira, Sheaves on Manifolds §2.7 (here: Kashiwara–Schapira
§2.7, citation not checked against the text). -/
theorem transportFun_germ (F : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of B))
    (hF : IsLocallyConstantSheaf F) {U : Opens B} (f : ToType (F.presheaf.obj (op U)))
    {y z : B} (γ : Path y z) (hγ : ∀ t, γ t ∈ U) (hy : y ∈ U) (hz : z ∈ U) :
    transportFun F hF (Path.Homotopic.Quotient.mk γ) (F.presheaf.germ U y hy f) =
      F.presheaf.germ U z hz f :=
  transportFun_germ_aux F hF f γ hγ hy hz

/-- Transport of germs along the constant path is the identity.
Source: Mathlib `IsCoveringMap.monodromy_refl`. -/
theorem transportFun_refl (F : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of B))
    (hF : IsLocallyConstantSheaf F) (x : B) (v : ToType (F.presheaf.stalk x)) :
    transportFun F hF (Path.Homotopic.Quotient.refl x) v = v :=
  transportFun_refl_aux F hF x v

/-- Transport of germs along a composite is the composite of the transports.
Source: Mathlib `IsCoveringMap.monodromy_trans_apply`. -/
theorem transportFun_trans (F : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of B))
    (hF : IsLocallyConstantSheaf F) {x y z : B} (γ : Path.Homotopic.Quotient x y)
    (δ : Path.Homotopic.Quotient y z) (v : ToType (F.presheaf.stalk x)) :
    transportFun F hF (γ.trans δ) v = transportFun F hF δ (transportFun F hF γ v) :=
  transportFun_trans_aux F hF γ δ v

/-- Transport of germs is additive. Source: Kashiwara–Schapira, *Sheaves on Manifolds* (1990), §2.7
(citation not checked against the text); Mathlib `IsCoveringMap.monodromy_eq_apply_one` (the sum of
two lifts is a lift). -/
theorem transportFun_add (F : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of B))
    (hF : IsLocallyConstantSheaf F) {x y : B} (γ : Path.Homotopic.Quotient x y)
    (v w : ToType (F.presheaf.stalk x)) :
    transportFun F hF γ (v + w) = transportFun F hF γ v + transportFun F hF γ w :=
  transportFun_add_aux F hF γ v w

/-- Transport of germs commutes with scalars. Source: Kashiwara–Schapira, *Sheaves on Manifolds*
(1990), §2.7 (citation not checked against the text); Mathlib
`IsCoveringMap.monodromy_eq_apply_one`. -/
theorem transportFun_smul (F : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of B))
    (hF : IsLocallyConstantSheaf F) {x y : B} (γ : Path.Homotopic.Quotient x y) (c : ℚ)
    (v : ToType (F.presheaf.stalk x)) :
    transportFun F hF γ (c • v) = c • transportFun F hF γ v :=
  transportFun_smul_aux F hF γ c v

/-- Transport of germs as a `ℚ`-linear map between stalks.
Source: `transportFun_add`, `transportFun_smul`. -/
def transportLinear (F : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of B))
    (hF : IsLocallyConstantSheaf F) {x y : B} (γ : Path.Homotopic.Quotient x y) :
    F.presheaf.stalk x →ₗ[ℚ] F.presheaf.stalk y where
  toFun := transportFun F hF γ
  map_add' := transportFun_add F hF γ
  map_smul' := transportFun_smul F hF γ

/-- The rational local system of a locally constant sheaf of finite `ℚ`-modules: the fibre at `x` is
the stalk `F_x`, and transport along a homotopy class of paths moves germs along the lift of the
path to the étalé space. Source: Kashiwara–Schapira, *Sheaves on Manifolds*, Grundlehren 292 (1990),
§2.7 (locally constant sheaves and representations of the fundamental groupoid; citation not checked
against the text); Mathlib `TopCat.Presheaf.EtaleSpace.isCoveringMap_base`,
`IsCoveringMap.monodromyFunctor`. Paper silent (lem:gm treats local systems as locally constant
sheaves); standard source: Iversen, Cohomology of Sheaves, I.8 / Kashiwara-Schapira, Sheaves on
Manifolds §2.7 (here: Kashiwara–Schapira §2.7, the equivalence of locally constant sheaves with
local systems, citation not checked against the text). -/
def ofLocallyConstant (F : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of B))
    (hF : IsLocallyConstantSheaf F) : d1_LocalSystem B where
  functor :=
    { obj := fun x ↦ F.presheaf.stalk x.as
      map := fun {x y} γ ↦ ModuleCat.ofHom (transportLinear F hF (x := x.as) (y := y.as) γ)
      map_id := fun x ↦ ModuleCat.hom_ext (LinearMap.ext fun v ↦ transportFun_refl F hF x.as v)
      map_comp := fun {x y z} γ δ ↦ ModuleCat.hom_ext (LinearMap.ext fun v ↦
        transportFun_trans F hF (x := x.as) (y := y.as) (z := z.as) γ δ v) }
  finite x := hF.finite x.as

/-- The fibre of `ofLocallyConstant F hF` at `x` is the stalk of `F` at `x`. Source: definition of
`ofLocallyConstant`; Kashiwara–Schapira (1990), §2.7 (citation not checked against the text). Paper
silent (lem:gm treats local systems as locally constant sheaves); standard source: Iversen,
Cohomology of Sheaves, I.8 / Kashiwara-Schapira, Sheaves on Manifolds §2.7 (here: Kashiwara–Schapira
§2.7, citation not checked against the text). -/
theorem ofLocallyConstant_fiber (F : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of B))
    (hF : IsLocallyConstantSheaf F) (x : B) :
    (ofLocallyConstant F hF).fiber x = ToType (F.presheaf.stalk x) :=
  rfl

/-- Transport in `ofLocallyConstant F hF` is the transport of germs `transportFun`.
Source: definition of `ofLocallyConstant`. -/
theorem ofLocallyConstant_transport (F : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of B))
    (hF : IsLocallyConstantSheaf F) {x y : B} (γ : Path.Homotopic.Quotient x y)
    (v : (ofLocallyConstant F hF).fiber x) :
    (ofLocallyConstant F hF).transport γ v = transportFun F hF γ v :=
  rfl

/-- Transport in `ofLocallyConstant F hF` along a path inside `U` carries the germ of a section of
`F` over `U` at the start to its germ at the end. Source: Kashiwara–Schapira, *Sheaves on Manifolds*
(1990), §2.7 (citation not checked against the text); `transportFun_germ`. Paper silent (lem:gm
treats local systems as locally constant sheaves); standard source: Iversen, Cohomology of Sheaves,
I.8 / Kashiwara-Schapira, Sheaves on Manifolds §2.7 (here: Kashiwara–Schapira §2.7, citation not
checked against the text). -/
theorem ofLocallyConstant_transport_germ (F : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of B))
    (hF : IsLocallyConstantSheaf F) {U : Opens B} (f : ToType (F.presheaf.obj (op U)))
    {y z : B} (γ : Path y z) (hγ : ∀ t, γ t ∈ U) (hy : y ∈ U) (hz : z ∈ U) :
    (ofLocallyConstant F hF).transport (Path.Homotopic.Quotient.mk γ)
        (F.presheaf.germ U y hy f) = F.presheaf.germ U z hz f :=
  transportFun_germ F hF f γ hγ hy hz

/-- A morphism of locally constant sheaves commutes with transport: its stalk maps intertwine the
transports of the two local systems. Source: Kashiwara–Schapira, *Sheaves on Manifolds* (1990), §2.7
(functoriality; citation not checked against the text); Mathlib
`IsCoveringMap.monodromy_eq_apply_one`, `TopCat.Presheaf.stalkFunctor_map_germ_apply`. -/
theorem ofLocallyConstant_transport_map {F G : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of B)}
    (hF : IsLocallyConstantSheaf F) (hG : IsLocallyConstantSheaf G) (ψ : F.presheaf ⟶ G.presheaf)
    {x y : B} (γ : Path.Homotopic.Quotient x y) (v : ToType (F.presheaf.stalk x)) :
    (ofLocallyConstant G hG).transport γ
        ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) x).map ψ v) =
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) y).map ψ
        ((ofLocallyConstant F hF).transport γ v) :=
  transportFun_map_aux hF hG ψ γ v

/-- An isomorphism of locally constant sheaves gives a flat isomorphism of their local systems: the
fibrewise maps are the stalk isomorphisms. Source: Kashiwara–Schapira, *Sheaves on Manifolds*
(1990), §2.7 (citation not checked against the text); `ofLocallyConstant_transport_map`. Paper
silent (lem:gm treats local systems as locally constant sheaves); standard source: Iversen,
Cohomology of Sheaves, I.8 / Kashiwara-Schapira, Sheaves on Manifolds §2.7 (here: Kashiwara–Schapira
§2.7, citation not checked against the text). -/
def sheafIsoFlatIso {F G : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of B)}
    {hF : IsLocallyConstantSheaf F} {hG : IsLocallyConstantSheaf G} (φ : F ≅ G) :
    FlatIso (ofLocallyConstant F hF) (ofLocallyConstant G hG) where
  equiv b :=
    let e : F.presheaf.stalk b ≅ G.presheaf.stalk b :=
      (TopCat.Presheaf.stalkFunctor (X := TopCat.of B) (ModuleCat.{0} ℚ) b).mapIso
        ((TopCat.Sheaf.forget (ModuleCat.{0} ℚ) (TopCat.of B)).mapIso φ)
    e.toLinearEquiv
  flat γ v := ofLocallyConstant_transport_map hF hG φ.hom.hom γ v

/-- The germs of a section of `F` over `U`, as a flat section of `ofLocallyConstant F hF`. Source:
`ofLocallyConstant_transport_germ`; Kashiwara–Schapira (1990), §2.7 (citation not checked against
the text). -/
def germSections (F : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of B))
    (hF : IsLocallyConstantSheaf F) (U : Opens B) :
    F.presheaf.obj (op U) →ₗ[ℚ] (ofLocallyConstant F hF).flatSections U where
  toFun f := ⟨fun x ↦ F.presheaf.germ U x x.2 f, fun x ↦ ⟨U, le_rfl, x.2,
    fun _ _ hy hz γ hγ ↦ transportFun_germ F hF f γ hγ hy hz⟩⟩
  map_add' f g := Subtype.ext (funext fun x ↦ map_add (ConcreteCategory.hom (F.presheaf.germ U x x.2)) f g)
  map_smul' c f := Subtype.ext (funext fun x ↦ map_smul (ConcreteCategory.hom (F.presheaf.germ U x x.2)) c f)

/-- The morphism of presheaves from `F` to the sheaf of flat sections of `ofLocallyConstant F hF`
sending a section to the family of its germs.
Source: `germSections`; Mathlib `TopCat.Presheaf.germ_res_apply'`. -/
def germSectionsHom (F : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of B))
    (hF : IsLocallyConstantSheaf F) :
    F.presheaf ⟶ (ofLocallyConstant F hF).toSheaf.presheaf where
  app U := ModuleCat.ofHom (germSections F hF U.unop)
  naturality _ _ i := ModuleCat.hom_ext (LinearMap.ext fun f ↦ Subtype.ext (funext fun x ↦
    F.presheaf.germ_res_apply' i x x.2 f))

/-- On a locally path-connected base, the stalk maps of `germSectionsHom` are bijective. Source:
Kashiwara–Schapira, *Sheaves on Manifolds* (1990), §2.7 (citation not checked against the text);
`d1_LocalSystem.stalkToFiber_germ`, `ofLocallyConstant_transport_germ`. -/
theorem germSectionsHom_stalk_bijective (F : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of B))
    (hF : IsLocallyConstantSheaf F) [LocallyPathConnectedSpace B] (x : B) :
    Function.Bijective ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) x).map
      (germSectionsHom F hF)) := by
  have hleft : ∀ g, ((ofLocallyConstant F hF).stalkToFiber x).hom
      ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) x).map (germSectionsHom F hF) g) = g := by
    intro g
    obtain ⟨U, hxU, f, rfl⟩ := F.presheaf.exists_germ_eq g
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
    exact (ofLocallyConstant F hF).stalkToFiber_germ U x hxU _
  refine ⟨fun g g' h ↦ by rw [← hleft g, ← hleft g', h], ?_⟩
  intro g'
  obtain ⟨U, hxU, s, rfl⟩ := (ofLocallyConstant F hF).toSheaf.presheaf.exists_germ_eq g'
  obtain ⟨W₀, hW₀U, hxW₀, hflat⟩ := s.2 ⟨x, hxU⟩
  obtain ⟨T, hxT, hT⟩ := hF.germ_bijective x
  obtain ⟨t, ht⟩ := (hT x hxT).2 (s.1 ⟨x, hxU⟩)
  have hWTo : IsOpen ((W₀ ⊓ T : Opens B) : Set B) := (W₀ ⊓ T).isOpen
  have hxWT : x ∈ ((W₀ ⊓ T : Opens B) : Set B) := ⟨hxW₀, hxT⟩
  let P : Opens B := ⟨pathComponentIn ((W₀ ⊓ T : Opens B) : Set B) x, hWTo.pathComponentIn x⟩
  have hxP : x ∈ P := mem_pathComponentIn_self hxWT
  have hPWT : ∀ y ∈ P, y ∈ W₀ ∧ y ∈ T := fun y hy ↦ pathComponentIn_subset hy
  have hpc : IsPathConnected (P : Set B) := isPathConnected_pathComponentIn hxWT
  have hPT : P ≤ T := fun y hy ↦ (hPWT y hy).2
  have hPU : P ≤ U := fun y hy ↦ hW₀U (hPWT y hy).1
  have hclaim : germSections F hF P (F.presheaf.map (homOfLE hPT).op t) =
      (ofLocallyConstant F hF).toSheaf.presheaf.map (homOfLE hPU).op s := by
    apply Subtype.ext
    funext y
    have hj := hpc.joinedIn x hxP y y.2
    have hval := hflat x y hxW₀ (hPWT y y.2).1 hj.somePath
      (fun τ ↦ (hPWT _ (hj.somePath_mem τ)).1)
    have hgerm := transportFun_germ F hF t hj.somePath
      (fun τ ↦ (hPWT _ (hj.somePath_mem τ)).2) hxT (hPWT y y.2).2
    show F.presheaf.germ P y y.2 (F.presheaf.map (homOfLE hPT).op t) = s.1 ⟨y, hPU y.2⟩
    rw [F.presheaf.germ_res_apply, ← hgerm, ht]
    exact hval
  refine ⟨F.presheaf.germ P x hxP (F.presheaf.map (homOfLE hPT).op t), ?_⟩
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  show (ofLocallyConstant F hF).toSheaf.presheaf.germ P x hxP
    (germSections F hF P (F.presheaf.map (homOfLE hPT).op t)) = _
  rw [hclaim, TopCat.Presheaf.germ_res_apply]

/-- On a locally path-connected base, the sheaf of flat sections of the local system of a locally
constant sheaf `F` is isomorphic to `F` (a section of `F` corresponds to the flat family of its
germs). Source: Kashiwara–Schapira, *Sheaves on Manifolds*, Grundlehren 292 (1990), §2.7 (citation
not checked against the text); Mathlib `TopCat.Presheaf.isIso_of_stalkFunctor_map_iso`. Paper silent
(lem:gm treats local systems as locally constant sheaves); standard source: Iversen, Cohomology of
Sheaves, I.8 / Kashiwara-Schapira, Sheaves on Manifolds §2.7 (here: Kashiwara–Schapira §2.7,
citation not checked against the text). -/
def toSheaf_ofLocallyConstant (F : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of B))
    (hF : IsLocallyConstantSheaf F) [LocallyPathConnectedSpace B] :
    (ofLocallyConstant F hF).toSheaf ≅ F :=
  haveI : ∀ x : B, IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) x).map
      (ObjectProperty.homMk (P := _) (Y := (ofLocallyConstant F hF).toSheaf)
        (germSectionsHom F hF)).hom) := fun x ↦
    (ConcreteCategory.isIso_iff_bijective _).mpr (germSectionsHom_stalk_bijective F hF x)
  haveI := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso
    (ObjectProperty.homMk (P := _) (Y := (ofLocallyConstant F hF).toSheaf) (germSectionsHom F hF))
  (asIso (ObjectProperty.homMk (P := _) (Y := (ofLocallyConstant F hF).toSheaf)
    (germSectionsHom F hF))).symm

/-- The isomorphism `toSheaf_ofLocallyConstant` sends the family of germs of a section `f` of `F`
to `f`.
Source: `toSheaf_ofLocallyConstant`, `germSections`. -/
theorem toSheaf_ofLocallyConstant_inv_app (F : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of B))
    (hF : IsLocallyConstantSheaf F) [LocallyPathConnectedSpace B] (U : Opens B)
    (f : ToType (F.presheaf.obj (op U))) (x : U) :
    (((toSheaf_ofLocallyConstant F hF).inv.hom.app (op U)) f).1 x =
      F.presheaf.germ U x x.2 f :=
  rfl


/-- On a locally path-connected, semilocally simply connected space, the sheaf of flat sections of a
rational local system is locally constant with finite stalks (on a path-connected open in which
paths with the same end points are homotopic, a flat section is determined by its value at any
point). Source: Kashiwara–Schapira, *Sheaves on Manifolds*, Grundlehren 292 (1990), §2.7 (citation
not checked against the text); Hatcher, *Algebraic Topology* (2002), §1.3, p. 64 (the hypothesis on
`B`; citation not checked against the text). Paper silent (lem:gm treats local systems as locally
constant sheaves); standard source: Iversen, Cohomology of Sheaves, I.8 / Kashiwara-Schapira,
Sheaves on Manifolds §2.7 (here: Kashiwara–Schapira §2.7, citation not checked against the text). -/
theorem toSheaf_isLocallyConstant (L : d1_LocalSystem B) [LocallyPathConnectedSpace B]
    (hsl : ∀ x : B, ∃ U ∈ nhds x, ∀ (y z : B) (γ γ' : Path y z),
      (∀ t, γ t ∈ U) → (∀ t, γ' t ∈ U) → γ.Homotopic γ') :
    IsLocallyConstantSheaf L.toSheaf :=
  toSheaf_isLocallyConstant_aux L hsl

end d1_LocalSystem

end HodgeLean.Foundations.Program
