module

public import HodgeLean.Foundations.Library.SheafLocalSystem.GroupCohomologyDefs
public import HodgeLean.Ported.Stacks.Weil.Topology.Sheaves.Cohomology.HomotopyInvariance
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Covering.Basic

@[expose] public section

/-!
# Local systems on a simply connected space are constant (step (a) of unit C9)

On a simply connected, locally path-connected space `X`, the sheaf of flat sections of a rational
local system `L` (unit C1, as an abelian sheaf `d1_LocalSystem.toAbSheaf`) is isomorphic to the
constant sheaf with value the fibre `L_{x₀}` (`toAbSheaf_iso_constantSheaf`). On a contractible,
locally path-connected space it is therefore acyclic: `Hⁿ(X, L) = 0` for `n ≥ 1`
(`subsingleton_sheafH_toAbSheaf_of_contractible`, through F1's
`TopCat.SheafCohomology.subsingleton_H_of_contractibleSpace`).

This is step (a) of the route to `sheafH1_localSystem_equiv_groupCohomology`: on the contractible
covering space `E → B` the pulled-back local system has no higher cohomology. General topology and
sheaf theory only; no G34 term.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite

namespace HodgeLean.Foundations.Library.SheafLocalSystem.SimplyConnected

open HodgeLean.Foundations.Program

variable {X : Type} [TopologicalSpace X]

/-- On a simply connected space, transporting `v ∈ L_{x₀}` along paths from `x₀` gives a flat global
section. Source: Hatcher, *Algebraic Topology* (2002), §1.3, Prop. 1.33 (lifting criterion; citation
not checked against the text); Mathlib `SimplyConnectedSpace`. -/
theorem isFlatSection_transport_of_simplyConnected [SimplyConnectedSpace X]
    (L : d1_LocalSystem X) (x₀ : X) (v : L.fiber x₀) :
    L.IsFlatSection ⊤
      (fun y ↦ L.transport (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ y.1)) v) := by
  intro y
  refine ⟨⊤, le_rfl, trivial, ?_⟩
  intro a b _ _ γ _
  rw [← L.d1per_transport_trans]
  exact congrArg (fun q ↦ L.transport q v) (Subsingleton.elim _ _)

/-- Near every point `y` of a locally path-connected space, a flat global section vanishes at `y`
exactly when it vanishes at the nearby points (transport along a short path is injective). Source:
Kashiwara–Schapira, *Sheaves on Manifolds*, Grundlehren 292 (1990), §2.7 (citation not checked
against the text); Mathlib `IsOpen.pathComponentIn`. -/
theorem flatSection_zero_iff_near [LocallyPathConnectedSpace X] (L : d1_LocalSystem X)
    {s : ∀ x : (⊤ : Opens X), L.fiber x} (hs : L.IsFlatSection ⊤ s) (y : X) :
    ∃ W : Set X, IsOpen W ∧ y ∈ W ∧
      ∀ z ∈ W, (s ⟨y, trivial⟩ = 0 ↔ s ⟨z, trivial⟩ = 0) := by
  obtain ⟨W, hWU, hyW, hW⟩ := hs ⟨y, trivial⟩
  refine ⟨pathComponentIn (W : Set X) y, W.isOpen.pathComponentIn y,
    mem_pathComponentIn_self hyW, ?_⟩
  intro z hz
  have hj : JoinedIn (W : Set X) y z := hz
  have ht := hW y z hyW hj.mem.2 hj.somePath hj.somePath_mem
  rw [← ht]
  exact (LinearEquiv.map_eq_zero_iff _).symm

/-- On a connected, locally path-connected space, a flat global section that vanishes at one point
vanishes everywhere. Source: Kashiwara–Schapira, *Sheaves on Manifolds*, Grundlehren 292 (1990),
§2.7 (citation not checked against the text); Mathlib `IsClopen.eq_univ`. -/
theorem flatSection_eq_zero_of_eq_zero [ConnectedSpace X] [LocallyPathConnectedSpace X]
    (L : d1_LocalSystem X) {s : ∀ x : (⊤ : Opens X), L.fiber x} (hs : L.IsFlatSection ⊤ s)
    (x₀ : X) (h0 : s ⟨x₀, trivial⟩ = 0) (y : X) : s ⟨y, trivial⟩ = 0 := by
  have hopen : IsOpen {z : X | s ⟨z, trivial⟩ = 0} := by
    refine isOpen_iff_forall_mem_open.mpr fun z hz ↦ ?_
    obtain ⟨W, hW, hzW, hiff⟩ := flatSection_zero_iff_near L hs z
    exact ⟨W, fun w hw ↦ (hiff w hw).mp hz, hW, hzW⟩
  have hclosed : IsOpen {z : X | s ⟨z, trivial⟩ = 0}ᶜ := by
    refine isOpen_iff_forall_mem_open.mpr fun z hz ↦ ?_
    obtain ⟨W, hW, hzW, hiff⟩ := flatSection_zero_iff_near L hs z
    exact ⟨W, fun w hw hw0 ↦ hz ((hiff w hw).mpr hw0), hW, hzW⟩
  have hclopen : IsClopen {z : X | s ⟨z, trivial⟩ = 0} :=
    ⟨isOpen_compl_iff.mp hclosed, hopen⟩
  have huniv := hclopen.eq_univ ⟨x₀, h0⟩
  have hy : y ∈ {z : X | s ⟨z, trivial⟩ = 0} := by
    rw [huniv]
    exact Set.mem_univ y
  exact hy

/-- On a simply connected, locally path-connected space, evaluation at `x₀` is a bijection from
global flat sections onto the fibre `L_{x₀}` (so the sheaf of flat sections of a local system on the
universal cover has the global sections of a constant sheaf). Source: Kashiwara–Schapira, *Sheaves
on Manifolds*, Grundlehren 292 (1990), §2.7 (citation not checked against the text);
`isFlatSection_transport_of_simplyConnected`, `flatSection_eq_zero_of_eq_zero`. -/
theorem globalFlatSection_eval_bijective [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (L : d1_LocalSystem X) (x₀ : X) :
    Function.Bijective (fun s : L.flatSections ⊤ ↦ s.1 ⟨x₀, trivial⟩) := by
  constructor
  · intro s t hst
    have hzero : ∀ y : X, (s - t).1 ⟨y, trivial⟩ = 0 :=
      flatSection_eq_zero_of_eq_zero L (s - t).2 x₀ (sub_eq_zero.mpr hst)
    exact sub_eq_zero.mp (Subtype.ext (funext fun y ↦ hzero y.1))
  · intro v
    refine ⟨⟨fun y ↦ L.transport (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ y.1)) v,
      isFlatSection_transport_of_simplyConnected L x₀ v⟩, ?_⟩
    change L.transport (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x₀)) v = v
    rw [Subsingleton.elim (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x₀))
      (Path.Homotopic.Quotient.mk (Path.refl x₀)), L.d1per_transport_refl]

/-- On a simply connected space, a flat section over an open `U` agrees, on the path component in a
flatness neighbourhood `W` of `x`, with the global flat section obtained by transporting its value
at `x` along paths from `x`. Source: Kashiwara–Schapira, *Sheaves on Manifolds*, Grundlehren 292
(1990), §2.7 (citation not checked against the text); Mathlib `JoinedIn.somePath`. -/
theorem flatSection_eq_transport_near [SimplyConnectedSpace X] (L : d1_LocalSystem X)
    {U W : Opens X} (hWU : W ≤ U) {x : X} (hx : x ∈ U) (hxW : x ∈ W) (s : ∀ y : U, L.fiber y)
    (hflat : ∀ (y z : X) (hy : y ∈ W) (hz : z ∈ W) (γ : Path y z), (∀ t, γ t ∈ W) →
      L.transport (Path.Homotopic.Quotient.mk γ) (s ⟨y, hWU hy⟩) = s ⟨z, hWU hz⟩)
    (z : X) (hz : z ∈ pathComponentIn (W : Set X) x) :
    L.transport (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x z)) (s ⟨x, hx⟩) =
      s ⟨z, hWU (hz : JoinedIn (W : Set X) x z).mem.2⟩ := by
  have hj : JoinedIn (W : Set X) x z := hz
  have h := hflat x z hxW hj.mem.2 hj.somePath hj.somePath_mem
  rw [← h]
  exact congrArg (fun q ↦ L.transport q (s ⟨x, hx⟩)) (Subsingleton.elim _ _)

set_option quotPrecheck false in
/-- The constant sheaf functor on `X`, at the site spelling of F1. -/
local notation "c(" X ")" => constantSheaf (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat

/-- **A local system on a simply connected space is constant.** On a simply connected, locally
path-connected space, the sheaf of flat sections of `L` is isomorphic to the constant sheaf with
value the fibre `L_{x₀}`, by an isomorphism that sends the constant section `v` to the global flat
section with value `v` at `x₀`; on the stalk at `x` it is `v ↦ (transport of v from x₀ to x)`, a
bijection. Source: Kashiwara–Schapira, *Sheaves on Manifolds*, Grundlehren 292 (1990), §2.7 (a
locally constant sheaf on a simply connected, locally path-connected space is constant; citation not
checked against the text); Mathlib `TopCat.Presheaf.isIso_of_stalkFunctor_map_iso`; F1
`Weil.ConstantSheafSections.germ_constSection_top_bijective`. -/
theorem toAbSheaf_iso_constantSheaf [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (L : d1_LocalSystem X) (x₀ : X) :
    ∃ i : (c(X)).obj (AddCommGrpCat.of (L.fiber x₀)) ≅ L.toAbSheaf, ∀ a : L.fiber x₀,
      (i.hom.hom.app (op ⊤) (Weil.ConstantSheafSections.constSection (X := TopCat.of X)
        (AddCommGrpCat.of (L.fiber x₀)) ⊤ a) : L.flatSections ⊤).1 ⟨x₀, trivial⟩ = a := by
  let A : AddCommGrpCat.{0} := AddCommGrpCat.of (L.fiber x₀)
  let ev : L.flatSections ⊤ →ₗ[ℚ] L.fiber x₀ :=
    { toFun := fun s ↦ s.1 ⟨x₀, trivial⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let e : L.flatSections ⊤ ≃ₗ[ℚ] L.fiber x₀ :=
    LinearEquiv.ofBijective ev (globalFlatSection_eval_bijective L x₀)
  let ψ : A ⟶ (sheafSections (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat).obj
      (op ⊤) |>.obj L.toAbSheaf :=
    AddCommGrpCat.ofHom (e.symm.toLinearMap.toAddMonoidHom :
      L.fiber x₀ →+ L.flatSections ⊤)
  let φ : (c(X)).obj A ⟶ L.toAbSheaf :=
    ((TopCat.SheafCohomology.constantSheafAdjunction (TopCat.of X)).homEquiv _ _).symm ψ
  have hφ : ∀ a : A, φ.hom.app (op ⊤)
      (Weil.ConstantSheafSections.constSection (X := TopCat.of X) A ⊤ a) = ψ a := by
    intro a
    have h := (TopCat.SheafCohomology.constantSheafAdjunction (TopCat.of X)).homEquiv_unit
      A L.toAbSheaf φ
    rw [Equiv.apply_symm_apply] at h
    rw [h, ConcreteCategory.comp_apply,
      TopCat.SheafCohomology.constantSheafAdjunction_unit_apply]
    rfl
  have hstalk : ∀ x : X, Function.Bijective
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map φ.hom) := by
    intro x
    have hg := Weil.ConstantSheafSections.germ_constSection_top_bijective (X := TopCat.of X) A x
    have hk : Function.Bijective
        (fun a : A => TopCat.Presheaf.germ L.toAbSheaf.obj ⊤ x (Opens.mem_top x) (ψ a)) := by
      constructor
      · intro a b hab
        obtain ⟨W, hxW, iU, iV, hW⟩ := TopCat.Presheaf.germ_eq L.toAbSheaf.obj x
          (Opens.mem_top x) (Opens.mem_top x) (ψ a) (ψ b) hab
        have hval : (e.symm a).1 ⟨x, trivial⟩ = (e.symm b).1 ⟨x, trivial⟩ :=
          congrArg (fun s : L.flatSections W ↦ s.1 ⟨x, hxW⟩) hW
        have hs : e.symm a = e.symm b := (globalFlatSection_eval_bijective L x).1 hval
        exact e.symm.injective hs
      · intro t
        obtain ⟨U, hx, s, hs⟩ := TopCat.Presheaf.exists_germ_eq L.toAbSheaf.obj t
        let s' : L.flatSections U := s
        obtain ⟨W, hWU, hxW, hflat⟩ := s'.2 ⟨x, hx⟩
        let σ : L.flatSections ⊤ :=
          ⟨fun y ↦ L.transport (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x y.1))
            (s'.1 ⟨x, hx⟩), isFlatSection_transport_of_simplyConnected L x (s'.1 ⟨x, hx⟩)⟩
        let V : Opens X := ⟨pathComponentIn (W : Set X) x, W.isOpen.pathComponentIn x⟩
        have hxV : x ∈ V := mem_pathComponentIn_self hxW
        have hVW : V ≤ W := fun z hz ↦ (hz : JoinedIn (W : Set X) x z).mem.2
        have hres : L.toAbSheaf.obj.map (homOfLE (hVW.trans hWU)).op s =
            L.toAbSheaf.obj.map (homOfLE (le_top : V ≤ ⊤)).op σ := by
          apply Subtype.ext
          funext z
          exact (flatSection_eq_transport_near L hWU hx hxW s'.1 hflat z.1 z.2).symm
        refine ⟨e σ, ?_⟩
        change TopCat.Presheaf.germ L.toAbSheaf.obj ⊤ x (Opens.mem_top x) (e.symm (e σ)) = t
        rw [LinearEquiv.symm_apply_apply, ← hs]
        exact (TopCat.Presheaf.germ_res_apply L.toAbSheaf.obj (homOfLE (le_top : V ≤ ⊤)) x hxV
          σ).symm.trans ((congrArg _ hres).symm.trans (TopCat.Presheaf.germ_res_apply
            L.toAbSheaf.obj (homOfLE (hVW.trans hWU)) x hxV s))
    have hfun : ∀ a : A, (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map φ.hom
        (TopCat.Presheaf.germ ((c(X)).obj A).obj ⊤ x (Opens.mem_top x)
          (Weil.ConstantSheafSections.constSection (X := TopCat.of X) A ⊤ a)) =
        TopCat.Presheaf.germ L.toAbSheaf.obj ⊤ x (Opens.mem_top x) (ψ a) := fun a ↦
      (TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ x (Opens.mem_top x) φ.hom _).trans
        (congrArg _ (hφ a))
    refine (Function.Bijective.of_comp_iff _ hg).1
      ⟨fun a b h ↦ hk.1 ((hfun a).symm.trans (h.trans (hfun b))), fun z ↦ ?_⟩
    obtain ⟨a, ha⟩ := hk.2 z
    exact ⟨a, (hfun a).trans ha⟩
  have : ∀ x : X, IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map φ.hom) :=
    fun x ↦ (ConcreteCategory.isIso_iff_bijective _).2 (hstalk x)
  have hiso : IsIso φ := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso
    (F := ((c(X)).obj A : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X))) φ
  refine ⟨asIso φ, fun a ↦ ?_⟩
  change (φ.hom.app (op ⊤) (Weil.ConstantSheafSections.constSection (X := TopCat.of X) A ⊤ a) :
    L.flatSections ⊤).1 ⟨x₀, trivial⟩ = a
  rw [hφ a]
  exact e.apply_symm_apply a

/-- **A local system on a contractible space is acyclic.** On a contractible, locally path-connected
space, the sheaf of flat sections of a rational local system has `Hⁿ(X, L) = 0` for every `n ≥ 1`.
Source: Kashiwara–Schapira, *Sheaves on Manifolds*, Grundlehren 292 (1990), §2.7 and Prop. 2.7.5
(homotopy invariance of the cohomology of locally constant sheaves; citation not checked against the
text); `toAbSheaf_iso_constantSheaf`; F1
`TopCat.SheafCohomology.subsingleton_H_of_contractibleSpace` (Stacks Project, Tag 09V5). -/
theorem subsingleton_sheafH_toAbSheaf_of_contractible [ContractibleSpace X]
    [LocallyPathConnectedSpace X] (L : d1_LocalSystem X) (n : ℕ) (hn : 0 < n) :
    Subsingleton (Sheaf.H.{0} L.toAbSheaf n) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨i, -⟩ := toAbSheaf_iso_constantSheaf L x₀
  have h0 := TopCat.SheafCohomology.subsingleton_H_of_contractibleSpace (TopCat.of X)
    (AddCommGrpCat.of (L.fiber x₀)) n hn
  have hb := TopCat.SheafCohomology.sheafH_map_bijective i.hom n
  constructor
  intro a b
  obtain ⟨a', rfl⟩ := hb.2 a
  obtain ⟨b', rfl⟩ := hb.2 b
  rw [Subsingleton.elim a' b']

/-- A space with a local homeomorphism to a locally path-connected space is locally path-connected
(so is the total space of a covering of a locally path-connected space). Source: Hatcher, *Algebraic
Topology* (2002), §1.3, p. 56 (covering spaces inherit local properties of the base; citation not
checked against the text); Mathlib `Topology.IsOpenEmbedding.locallyPathConnectedSpace`,
`OpenPartialHomeomorph.toHomeomorphSourceTarget`. -/
theorem locallyPathConnectedSpace_of_isLocalHomeomorph {E B : Type} [TopologicalSpace E]
    [TopologicalSpace B] [LocallyPathConnectedSpace B] {p : E → B} (hp : IsLocalHomeomorph p) :
    LocallyPathConnectedSpace E := by
  refine ⟨fun x ↦ ⟨fun n ↦ ⟨fun hn ↦ ?_, fun ⟨t, ht, hts⟩ ↦ Filter.mem_of_superset ht.1 hts⟩⟩⟩
  obtain ⟨φ, hxφ, -⟩ := hp x
  have : LocallyPathConnectedSpace φ.target := φ.open_target.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace φ.source :=
    φ.toHomeomorphSourceTarget.symm.locallyPathConnectedSpace
  have hemb : Topology.IsOpenEmbedding (Subtype.val : φ.source → E) :=
    φ.open_source.isOpenEmbedding_subtypeVal
  have hn' : Subtype.val ⁻¹' n ∈ nhds (⟨x, hxφ⟩ : φ.source) :=
    hemb.continuous.continuousAt.preimage_mem_nhds hn
  obtain ⟨t, ⟨htn, htc⟩, hts⟩ :=
    (LocallyPathConnectedSpace.path_connected_basis (⟨x, hxφ⟩ : φ.source)).mem_iff.mp hn'
  refine ⟨Subtype.val '' t, ⟨hemb.isOpenMap.image_mem_nhds htn,
    htc.image continuous_subtype_val⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hts hy

/-- **Step (a) of unit C9 on a covering.** For a covering map `p : E → B` from a contractible space
onto a locally path-connected space, the pullback of a rational local system `L` to `E` has
`Hⁿ(E, p^*L) = 0` for every `n ≥ 1`. Source: Kashiwara–Schapira, *Sheaves on Manifolds*, Grundlehren
292 (1990), §2.7 (citation not checked against the text);
`subsingleton_sheafH_toAbSheaf_of_contractible`, `locallyPathConnectedSpace_of_isLocalHomeomorph`;
Mathlib `IsCoveringMap.isLocalHomeomorph`. -/
theorem subsingleton_sheafH_pullback_of_covering {B E : Type} [TopologicalSpace B]
    [TopologicalSpace E] [LocallyPathConnectedSpace B] [ContractibleSpace E]
    (L : d1_LocalSystem B) {p : E → B} (hp : IsCoveringMap p) (n : ℕ) (hn : 0 < n) :
    Subsingleton (Sheaf.H.{0} (L.pullback ⟨p, hp.continuous⟩).toAbSheaf n) := by
  have := locallyPathConnectedSpace_of_isLocalHomeomorph hp.isLocalHomeomorph
  exact subsingleton_sheafH_toAbSheaf_of_contractible _ n hn

end HodgeLean.Foundations.Library.SheafLocalSystem.SimplyConnected
