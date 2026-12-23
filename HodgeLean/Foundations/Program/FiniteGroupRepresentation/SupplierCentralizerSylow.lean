module

public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierCentralizerProduct

@[expose] public section

/-! The ambient elementary subgroup selected by a centralizer Sylow subgroup. -/
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The image in the ambient group of a Sylow subgroup of an element centralizer. -/
def supplierCentralizerSylow {G : Type*} [Group G] (p : ℕ) (s : G)
    (P : Sylow p (Subgroup.centralizer ({s} : Set G))) : Subgroup G :=
  (P : Subgroup (Subgroup.centralizer ({s} : Set G))).map
    (Subgroup.centralizer ({s} : Set G)).subtype

/-- The ambient Sylow image lies in the element centralizer.
Source: Serre, Linear Representations of Finite Groups, §10.3. -/
theorem supplier_centralizerSylow_le {G : Type*} [Group G] (p : ℕ) (s : G)
    (P : Sylow p (Subgroup.centralizer ({s} : Set G))) :
    supplierCentralizerSylow p s P ≤ Subgroup.centralizer ({s} : Set G) := by
  rintro x ⟨z, hz, rfl⟩
  exact z.property

/-- The commuting product homomorphism selected by a centralizer Sylow subgroup. -/
def supplierCentralizerElementaryHom {G : Type*} [Group G] (p : ℕ) (s : G)
    (P : Sylow p (Subgroup.centralizer ({s} : Set G))) :
    Subgroup.zpowers s × supplierCentralizerSylow p s P →* G :=
  supplierCommutingProductHom _ _
    (supplier_centralizer_zpowers_commute s _ (supplier_centralizerSylow_le p s P))

/-- The elementary subgroup selected by the cyclic factor and centralizer Sylow subgroup. -/
def supplierCentralizerElementary {G : Type*} [Group G] (p : ℕ) (s : G)
    (P : Sylow p (Subgroup.centralizer ({s} : Set G))) : Subgroup G :=
  (supplierCentralizerElementaryHom p s P).range

/-- The selected ambient subgroup retains its elementary product presentation.
Source: Serre, Linear Representations of Finite Groups, §10.3. -/
theorem supplier_centralizerElementary_presentation {G : Type*} [Group G] [Finite G]
    (p : ℕ) (hp : p.Prime) (s : G) (hs : ¬ p ∣ orderOf s)
    (P : Sylow p (Subgroup.centralizer ({s} : Set G))) :
    ∃ C' P' : Subgroup (supplierCentralizerElementary p s P),
      IsCyclic C' ∧ IsPGroup p P' ∧ Nat.Coprime (Nat.card C') p ∧
        Nonempty (C' × P' ≃* supplierCentralizerElementary p s P) := by
  exact supplier_centralizer_product_elementary p hp s hs _
    (P.isPGroup'.map _) (supplier_centralizerSylow_le p s P)

end HodgeLean.Foundations.Program.G34Native
