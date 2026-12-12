module
public import LeapsInBounds.Proofs.OneLow112.Walk
@[expose] public section
namespace LeapsInBounds.Proofs.OneLow112.Prefix
open LeapsInBounds.Proofs.BookRamseyOneLow112
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem pilot3 : walk7 0 0 1 1 1 0 0 = true := by decide +kernel
theorem pilot0 : walk7 0 0 0 0 2 0 1 = true := by decide +kernel
#print axioms pilot3
#print axioms pilot0
end LeapsInBounds.Proofs.OneLow112.Prefix
