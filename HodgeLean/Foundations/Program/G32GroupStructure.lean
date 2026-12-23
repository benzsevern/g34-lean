module

public import HodgeLean.Foundations.Program.G32GroupDefs
public import HodgeLean.Foundations.Program.G32Finite

@[expose] public section

namespace HodgeLean.Foundations.Program

noncomputable instance b4b_group : Group b4b_Group := LeftCancelMonoid.groupOfFinite

end HodgeLean.Foundations.Program
