"""Compile the graph-to-mask correspondence and test the five interval boundary labels."""
from verification.eight_cycle_platform_pages import run_proof


def run():
    # The expected pair is (cycle mask, exterior mask) for a singleton support.
    boundaries = [(0, 0, 0), (1, 1, 0), (8, 128, 0), (9, 0, 1), (24, 0, 32768)]
    examples = [
        f"example : (pack 8 (fun i => decide (1+i = {label})), "
        f"pack 16 (fun i => decide (9+i = {label}))) = ({cycle}, {exterior}) := by decide +kernel"
        for label, cycle, exterior in boundaries
    ]
    run_proof(["EightCyclePages", "EightCycleMasks"], "LeapsInBounds.Proofs.EightCycleMasks",
              ["pack_bit", "pack_lt", "mask_bit", "common_eq_window", "mask_common_cap",
               "exterior_symm"], "eight-cycle-platform-masks", examples, concurrent_jobs=1)
