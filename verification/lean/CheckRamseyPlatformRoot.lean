module

public import RamseyPlatformRoot

open RamseyCNF.PlatformRoot

#print axioms RamseyCNF.PlatformRoot.compl_comap_equiv
#print axioms RamseyCNF.PlatformRoot.pageCaps_relabel
#print axioms RamseyCNF.PlatformRoot.fixedRoot_relabel
#print axioms RamseyCNF.PlatformRoot.root_unit_condition

example : rootedColor 0 24 = some false := rfl
example : rootedColor 2 10 = some false := rfl
example : rootedColor 10 3 = some true := rfl
example : rootedColor 9 12 = none := rfl
