import RamseyNumberedTape

open RamseyCNF Std.Sat

#print axioms RamseyCNF.matchesBlock_clause
#print axioms RamseyCNF.matchedTape_model

private def firstBlock : NumberedBlock :=
  (.triangle true 1 2 25 301, [
    [(1,false),(2,false),(25,false),(301,true)],
    [(301,false),(1,true)], [(301,false),(2,true)], [(301,false),(25,true)]])

example : matchesBlock SharedAtom.input firstBlock = true := by decide

example : matchesBlock SharedAtom.input
    (firstBlock.1, [[(1,true),(2,false),(25,false),(301,true)]] ++ firstBlock.2.drop 1) = false := by
  decide
