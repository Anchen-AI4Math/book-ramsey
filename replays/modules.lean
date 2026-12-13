/- Report the actual module names in the environment used by the upstream checker. -/
import Lean
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `LeapsInBounds.Statements.BookRamsey},
                            {module := `LeapsInBounds.Proofs.Book310.Solution}] {}
  for n in env.header.moduleNames do
    IO.println n
