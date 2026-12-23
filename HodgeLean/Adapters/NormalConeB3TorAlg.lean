module

public import HodgeLean.Adapters.IntersectionProductDiagonalTor
public import HodgeLean.Adapters.IntersectionProductHerbrandDim
public import HodgeLean.Adapters.IntersectionProductCMTor

@[expose] public section

/-! # Diagonal cone coefficient: `Tor` over the product at a diagonal point

Let `k` be a field, `A` a `k`-algebra, `T = A ⊗ₖ A`, `μ : T → A` the multiplication, `P` a prime
of `A` and `𝔭`, `𝔮` ideals of `A`. For any localization `B` of `T` at `μ⁻¹ P` and any localization
`O` of `A` at `P`, the length over `B` of `Tor_i^B(B ⧸ (𝔭 ⊗ 1 + 1 ⊗ 𝔮), B ⧸ ker μ)` is the length
over `O` of `Tor_i^O(O ⧸ 𝔭, O ⧸ 𝔮)` (`a3b3_length_tor_diag`). This is Serre's reduction to the
diagonal, localized.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace HodgeLean.Adapters

universe u

section extLen
open scoped ChangeOfRings

/-- Extension of scalars along an algebra map is the usual base change. -/
def a3b3_extEquiv {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (M : ModuleCat.{u} A) :
    ((ModuleCat.extendScalars (algebraMap A B)).obj M : Type u) ≃ₗ[B] B ⊗[A] M :=
  let e0 : ((ModuleCat.restrictScalars (algebraMap A B)).obj (ModuleCat.of B B) : Type u) ≃ₗ[A] B :=
    { AddEquiv.refl _ with
      map_smul' := fun a b => by
        change algebraMap A B a * (show B from b) = a • (show B from b)
        rw [Algebra.smul_def] }
  let e := TensorProduct.congr e0 (LinearEquiv.refl A M)
  { e.toAddEquiv with
    map_smul' := fun b x => by
      induction x using TensorProduct.inductionOn with
      | tmul b' m =>
        change e ((b * show B from b') ⊗ₜ[A, algebraMap A B] m) = b • e (b' ⊗ₜ[A, algebraMap A B] m)
        rfl
      | add x y hx hy =>
        change e (b • (x + y)) = b • e (x + y)
        change e (b • x) = b • e x at hx
        change e (b • y) = b • e y at hy
        rw [smul_add, map_add, map_add, hx, hy, smul_add] }

/-- Extension of scalars along an algebra map has the length of the usual base change. -/
theorem a3b3_length_extendScalars {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (M : ModuleCat.{u} A) :
    Module.length B ((ModuleCat.extendScalars (algebraMap A B)).obj M) =
      Module.length B (B ⊗[A] M) :=
  (a3b3_extEquiv M).length_eq

/-- `B ⊗_A (A ⧸ I) ≅ B ⧸ I B` for extension of scalars. -/
def a3b3_extQuot {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (I : Ideal A) :
    (ModuleCat.extendScalars (algebraMap A B)).obj (ModuleCat.of A (A ⧸ I)) ≅
      ModuleCat.of B (B ⧸ I.map (algebraMap A B)) :=
  ((a3b3_extEquiv (ModuleCat.of A (A ⧸ I))).trans
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).symm.toLinearEquiv).toModuleIso

/-- `B ⊗_A (A ⧸ I) ≅ B ⧸ I B` for extension of scalars along any ring map. -/
def a3b3_extQuot' {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) (I : Ideal A) :
    (ModuleCat.extendScalars f).obj (ModuleCat.of A (A ⧸ I)) ≅ ModuleCat.of B (B ⧸ I.map f) :=
  letI := f.toAlgebra
  a3b3_extQuot (B := B) I

/-- `(R ⧸ I) ⊗_R (R ⧸ J) ≅ R ⧸ (I ⊔ J)`.
Source: Mathlib, `TensorProduct.quotTensorEquivQuotSMul` and
`Submodule.quotientQuotientEquivQuotientSup`. -/
def a3b3_quotTensorQuot {R : Type u} [CommRing R] (I J : Ideal R) :
    ((R ⧸ I) ⊗[R] (R ⧸ J)) ≃ₗ[R] R ⧸ (I ⊔ J) :=
  (TensorProduct.quotTensorEquivQuotSMul (R ⧸ J) I) ≪≫ₗ
    Submodule.quotEquivOfEq (I • (⊤ : Submodule R (R ⧸ J))) (Submodule.map (Submodule.mkQ J) I) (by
      rw [Ideal.smul_top_eq_map]
      ext x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      simp only [Submodule.restrictScalars_mem, Submodule.mem_map, Submodule.mkQ_apply]
      constructor
      · intro hx
        rw [Ideal.Quotient.algebraMap_eq, Ideal.mem_map_iff_of_surjective _
          Ideal.Quotient.mk_surjective] at hx
        obtain ⟨y, hy, hyx⟩ := hx
        exact ⟨y, hy, hyx⟩
      · rintro ⟨y, hy, hyx⟩
        rw [← hyx]
        exact Ideal.mem_map_of_mem _ hy) ≪≫ₗ
    Submodule.quotientQuotientEquivQuotientSup J I ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (sup_comm J I)

end extLen


section loc
variable {S : Type u} [CommRing S] (R : Ideal S) [R.IsPrime] (A : Type u) [CommRing A]
  [Algebra S A] [IsLocalization.AtPrime A R]

/-- Lengths of `Tor` over a localization `A = S_R` are localized lengths of `Tor` over `S`.
Source: Weibel, *An Introduction to Homological Algebra*, Proposition 3.2.9 (flat base change);
theorems `a3q_tor_baseChange` and `a3q_locLen_eq_length`. -/
theorem a3b3_length_tor_localization (𝔭 𝔮 : Ideal S) (i : ℕ) :
    Module.length A (((Tor (ModuleCat.{u} A) i).obj
      (ModuleCat.of A (A ⧸ 𝔭.map (algebraMap S A)))).obj
        (ModuleCat.of A (A ⧸ 𝔮.map (algebraMap S A)))) =
    a3e_locLen ⟨R, inferInstance⟩ (((Tor (ModuleCat.{u} S) i).obj
      (ModuleCat.of S (S ⧸ 𝔭))).obj (ModuleCat.of S (S ⧸ 𝔮))) := by
  let f := algebraMap S A
  have hf : f.Flat := RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat A R.primeCompl)
  obtain ⟨eb⟩ := a3q_tor_baseChange f hf (ModuleCat.of S (S ⧸ 𝔭)) (ModuleCat.of S (S ⧸ 𝔮)) i
  let e := (((Tor (ModuleCat.{u} A) i).mapIso (a3b3_extQuot 𝔭)).app _ ≪≫
    ((Tor (ModuleCat.{u} A) i).obj _).mapIso (a3b3_extQuot 𝔮)).symm ≪≫ eb
  rw [e.toLinearEquiv.length_eq, a3b3_length_extendScalars]
  exact (a3q_locLen_eq_length ⟨R, inferInstance⟩ _ _ (TensorProduct.mk S A _ 1)).symm

end loc

section diag
variable (k : Type u) [Field k] (S : Type u) [CommRing S] [Algebra k S]

/-- `S_Δ ≅ (S ⊗ S) ⧸ ker μ`. -/
def a3b3_SDquot : ModuleCat.of (S ⊗[k] S) ((S ⊗[k] S) ⧸ RingHom.ker (a3d_mu k S)) ≅
    a3d_SD k S :=
  LinearEquiv.toModuleIso (X₂ := (a3d_SD k S : Type u))
    (LinearEquiv.ofBijective
      { toFun := fun x => (show a3d_SD k S from Ideal.Quotient.lift _ (a3d_mu k S) (fun _ h => h) x)
        map_add' := fun x y => map_add _ x y
        map_smul' := fun t x => by
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Ideal.Quotient.lift _ (a3d_mu k S) _ (Ideal.Quotient.mk _ (t * x)) =
            a3d_mu k S t * Ideal.Quotient.lift _ (a3d_mu k S) _ (Ideal.Quotient.mk _ x)
          simp }
      (RingHom.quotientKerEquivOfSurjective (f := a3d_mu k S)
        (fun s => ⟨s ⊗ₜ[k] (1 : S), by simp⟩)).bijective)

variable (R : Ideal S) [R.IsPrime]

/-- The prime `μ⁻¹(R)` of `S ⊗_k S`. -/
abbrev a3b3_dM : Ideal (S ⊗[k] S) := R.comap (a3d_mu k S)

instance : (a3b3_dM k S R).IsPrime := Ideal.comap_isPrime _ _

/-- The local ring `(S ⊗_k S)_{μ⁻¹(R)}`. -/
abbrev a3b3_dB : Type u := Localization.AtPrime (a3b3_dM k S R)

/-- `B → S_R`, induced by the multiplication. -/
abbrev a3b3_dpi : a3b3_dB k S R →+* Localization.AtPrime R :=
  Localization.localRingHom (a3b3_dM k S R) R (a3d_mu k S) rfl

theorem a3b3_mu_inl (s : S) : a3d_mu k S (algebraMap S (S ⊗[k] S) s) = s := by
  simp

theorem a3b3_dpi_surjective : Function.Surjective (a3b3_dpi k S R) := by
  intro y
  obtain ⟨s, u, rfl⟩ := IsLocalization.exists_mk'_eq R.primeCompl y
  have hu : algebraMap S (S ⊗[k] S) u ∈ (a3b3_dM k S R).primeCompl := by
    change a3d_mu k S (algebraMap S (S ⊗[k] S) u) ∉ R
    rw [a3b3_mu_inl]; exact u.2
  refine ⟨IsLocalization.mk' _ (algebraMap S (S ⊗[k] S) s) ⟨_, hu⟩, ?_⟩
  rw [Localization.localRingHom_mk']
  congr 1
  · exact a3b3_mu_inl k S s
  · exact Subtype.ext (a3b3_mu_inl k S u)

/-- A module over `S ⊗_k S` killed by the kernel of the multiplication has the same localized
length at `μ⁻¹(R)` as its restriction to `S` (through the left factor) has at `R`.
Source: Serre, *Algèbre locale, multiplicités*, Chapitre V, B.3; theorem `a3q_locLen_eq_length`. -/
theorem a3b3_locLen_eq (F : ModuleCat.{u} (S ⊗[k] S))
    (hF : ∀ a ∈ RingHom.ker (a3d_mu k S), ∀ f : F, a • f = 0) :
    a3e_locLen ⟨a3b3_dM k S R, inferInstance⟩ F =
      a3e_locLen ⟨R, inferInstance⟩ ((ModuleCat.restrictScalars (algebraMap S (S ⊗[k] S))).obj F) := by
  let G := (ModuleCat.restrictScalars (algebraMap S (S ⊗[k] S))).obj F
  let X := LocalizedModule R.primeCompl G
  let : Module (a3b3_dB k S R) X := Module.compHom X (a3b3_dpi k S R)
  let : Module (S ⊗[k] S) X :=
    Module.compHom X ((a3b3_dpi k S R).comp (algebraMap (S ⊗[k] S) (a3b3_dB k S R)))
  have : IsScalarTower (S ⊗[k] S) (a3b3_dB k S R) X := ⟨fun t b x => by
    change a3b3_dpi k S R (t • b) • x = a3b3_dpi k S R (algebraMap _ (a3b3_dB k S R) t) •
      a3b3_dpi k S R b • x
    rw [Algebra.smul_def, map_mul, mul_smul]⟩
  have hact : ∀ (t : S ⊗[k] S) (f : F), t • f = algebraMap S (S ⊗[k] S) (a3d_mu k S t) • f := by
    intro t f
    have h := hF (t - algebraMap S (S ⊗[k] S) (a3d_mu k S t)) (by
      rw [RingHom.mem_ker, map_sub, a3b3_mu_inl, sub_self]) f
    rwa [sub_smul, sub_eq_zero] at h
  have hpi : ∀ t : S ⊗[k] S, a3b3_dpi k S R (algebraMap _ (a3b3_dB k S R) t) =
      algebraMap S (Localization.AtPrime R) (a3d_mu k S t) := fun t =>
    Localization.localRingHom_to_map _ _ _ _ t
  let g : F →ₗ[S ⊗[k] S] X :=
    { toFun := fun f => LocalizedModule.mkLinearMap R.primeCompl G f
      map_add' := fun f f' => map_add (LocalizedModule.mkLinearMap R.primeCompl G) f f'
      map_smul' := fun t f => by
        rw [RingHom.id_apply]
        calc LocalizedModule.mkLinearMap R.primeCompl G (t • f)
            = LocalizedModule.mkLinearMap R.primeCompl G
                (a3d_mu k S t • (show G from f)) := by rw [hact]; rfl
          _ = a3d_mu k S t • LocalizedModule.mkLinearMap R.primeCompl G f := map_smul _ _ _
          _ = _ := by
            change _ = a3b3_dpi k S R (algebraMap _ (a3b3_dB k S R) t) •
              (LocalizedModule.mkLinearMap R.primeCompl G f : X)
            rw [hpi, algebraMap_smul] }
  have hinl : ∀ u : R.primeCompl,
      algebraMap S (S ⊗[k] S) u ∈ (a3b3_dM k S R).primeCompl := fun u => by
    change a3d_mu k S (algebraMap S (S ⊗[k] S) u) ∉ R
    rw [a3b3_mu_inl]; exact u.2
  have hsmulX : ∀ (t : S ⊗[k] S) (x : X), t • x = a3d_mu k S t • x := fun t x => by
    change a3b3_dpi k S R (algebraMap _ (a3b3_dB k S R) t) • x = _
    rw [hpi, algebraMap_smul]
  have : IsLocalizedModule (a3b3_dM k S R).primeCompl g := by
    constructor
    · rintro ⟨t, ht⟩
      have hu : a3d_mu k S t ∈ R.primeCompl := ht
      have hb := (Module.End.isUnit_iff _).1
        (IsLocalizedModule.map_units (LocalizedModule.mkLinearMap R.primeCompl G) ⟨_, hu⟩)
      rw [Module.End.isUnit_iff]
      convert hb using 1
      funext x
      exact hsmulX t x
    · intro y
      induction y using LocalizedModule.induction_on with
      | h m u =>
        refine ⟨(m, ⟨_, hinl u⟩), ?_⟩
        change algebraMap S (S ⊗[k] S) u • LocalizedModule.mk m u = LocalizedModule.mk m 1
        rw [hsmulX, a3b3_mu_inl, LocalizedModule.smul'_mk, ← Submonoid.smul_def,
          LocalizedModule.mk_cancel]
    · intro f f' h
      obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.1 h
      refine ⟨⟨_, hinl u⟩, ?_⟩
      simp only [one_smul] at hu
      change algebraMap S (S ⊗[k] S) u • f = algebraMap S (S ⊗[k] S) u • f'
      exact hu
  have h1 := a3q_locLen_eq_length (A := S ⊗[k] S) (B := a3b3_dB k S R)
    ⟨a3b3_dM k S R, inferInstance⟩ F X g
  rw [h1]
  let : Algebra (a3b3_dB k S R) (Localization.AtPrime R) := (a3b3_dpi k S R).toAlgebra
  have : IsScalarTower (a3b3_dB k S R) (Localization.AtPrime R) X := ⟨fun b r x => by
    change (a3b3_dpi k S R b * r) • x = a3b3_dpi k S R b • (r • x)
    rw [mul_smul]⟩
  exact Module.length_eq_of_surjective (a3b3_dpi_surjective k S R)


variable (𝔭 𝔮 : Ideal S)

/-- The ideal `𝔭 ⊗ 1 + 1 ⊗ 𝔮` of `S ⊗_k S`. -/
abbrev a3b3_prodIdeal0 : Ideal (S ⊗[k] S) :=
  𝔭.map (algebraMap S (S ⊗[k] S)) ⊔ 𝔮.map (a3d_inr k S)

/-- `(S ⧸ 𝔭) ⊗_k (S ⧸ 𝔮) ≅ (S ⊗_k S) ⧸ (𝔭 ⊗ 1 + 1 ⊗ 𝔮)` as modules over `S ⊗_k S`.
Source: theorems `a3d_extIso`, `a3b3_extQuot` and `a3b3_quotTensorQuot`. -/
def a3b3_XMquot : a3d_XM k S (S ⧸ 𝔮) (ModuleCat.of S (S ⧸ 𝔭)) ≅
    ModuleCat.of (S ⊗[k] S) ((S ⊗[k] S) ⧸ a3b3_prodIdeal0 k S 𝔭 𝔮) :=
  tensorIso (a3b3_extQuot (B := S ⊗[k] S) 𝔭)
      ((a3d_extIso k S (S ⧸ 𝔮)).symm ≪≫ a3b3_extQuot' (a3d_inr k S) 𝔮) ≪≫
    (a3b3_quotTensorQuot _ _).toModuleIso

/-- Serre's reduction to the diagonal at a point: for localizations `B` of `S ⊗_k S` at `μ⁻¹ P` and
`O` of `S` at `P`, the lengths of `Tor_i^B(B ⧸ (𝔭 ⊗ 1 + 1 ⊗ 𝔮), B ⧸ ker μ)` and
`Tor_i^O(O ⧸ 𝔭, O ⧸ 𝔮)` agree.
Source: Serre, *Algèbre locale, multiplicités*, Chapitre V, B.3 (réduction à la diagonale);
theorems `a3d_tor_diag`, `a3b3_locLen_eq` and `a3b3_length_tor_localization`. -/
theorem a3b3_length_tor_diag (B : Type u) [CommRing B] [Algebra (S ⊗[k] S) B]
    [IsLocalization.AtPrime B (a3b3_dM k S R)] (O : Type u) [CommRing O] [Algebra S O]
    [IsLocalization.AtPrime O R] (i : ℕ) :
    Module.length B (((Tor (ModuleCat.{u} B) i).obj
      (ModuleCat.of B (B ⧸ (a3b3_prodIdeal0 k S 𝔭 𝔮).map (algebraMap (S ⊗[k] S) B)))).obj
        (ModuleCat.of B (B ⧸ (RingHom.ker (a3d_mu k S)).map (algebraMap (S ⊗[k] S) B)))) =
    Module.length O (((Tor (ModuleCat.{u} O) i).obj
      (ModuleCat.of O (O ⧸ 𝔭.map (algebraMap S O)))).obj
        (ModuleCat.of O (O ⧸ 𝔮.map (algebraMap S O)))) := by
  rw [a3b3_length_tor_localization R O 𝔭 𝔮 i,
    a3b3_length_tor_localization (a3b3_dM k S R) B (a3b3_prodIdeal0 k S 𝔭 𝔮)
      (RingHom.ker (a3d_mu k S)) i]
  obtain ⟨e0⟩ := a3d_tor_diag k S (S ⧸ 𝔮) (ModuleCat.of S (S ⧸ 𝔭)) i
  set F := ((Tor (ModuleCat.{u} (S ⊗[k] S)) i).obj
    (a3d_XM k S (S ⧸ 𝔮) (ModuleCat.of S (S ⧸ 𝔭)))).obj (a3d_SD k S)
  have hF : ∀ a ∈ RingHom.ker (a3d_mu k S), ∀ f : F, a • f = 0 := by
    intro a ha f
    refine a3c_smul_tor_eq_zero_of_mem_annihilator_right _ _ a ?_ i f
    rw [Module.mem_annihilator]
    intro x
    change a3d_mu k S a * (show S from x) = 0
    rw [RingHom.mem_ker.1 ha, zero_mul]
  let eF := (((Tor (ModuleCat.{u} (S ⊗[k] S)) i).mapIso (a3b3_XMquot k S 𝔭 𝔮)).app
      (ModuleCat.of (S ⊗[k] S) ((S ⊗[k] S) ⧸ RingHom.ker (a3d_mu k S)))).symm ≪≫
    ((Tor (ModuleCat.{u} (S ⊗[k] S)) i).obj
      (a3d_XM k S (S ⧸ 𝔮) (ModuleCat.of S (S ⧸ 𝔭)))).mapIso (a3b3_SDquot k S)
  rw [a3e_locLen_congr _ eF.toLinearEquiv, a3b3_locLen_eq k S R F hF,
    a3e_locLen_congr _ e0.toLinearEquiv]

end diag

end HodgeLean.Adapters
