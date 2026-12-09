# The last class-seven representative

The parent manifest excludes 349 of the 350 representatives. Its only unresolved index is 344, of weight one. The three singleton groups have identical masks 0,1,2,4. The seven unattached vertices have masks 0,3,3,5,5,6,6 on the three double attachments. The same low triangle, degrees, blue double pairs and label order as in the parent apply.

Let D(i,G) be the sum over vertices in free group G of the shortfall from the common-red upper bound with low root i. Every completion has exactly one such three-by-four integer table. The fixed pairs consume part of the two-unit deficit at each low vertex. Enumerating all four-part compositions of each remaining budget and applying the parent's diagonal tests and equality of opposite cut sizes leaves 24 distinct tables. Their order in the manifest is lexicographic.

For a fixed table the red-edge count inside the four-set X_i equals half the difference between its total available incidence with root i and the designated entry D(i,X_i). Keep precisely the admissible four-set graphs with this edge count. As each free row is chosen, subtract its three actual low-root deficits from the entries for its group. An entry cannot become negative, and a completed coloring must exhaust every entry. Thus these 24 search cases are mutually exclusive and cover all completions of representative 344.

Each tree stores one byte per pivot, with all compatible red rows in increasing mask order. Replay independently calculates blue pages by counting the complement of both complete rows. The parent proof files are identified by their original run and manifest hashes. The combined class count increases from 349 to 350 only after all 24 child trees pass replay.

From this child's commit, `python -B -m exact.triangle_seven_last --audit RUN_DIRECTORY` rebuilds the 24 tables and checks all archived trees. Replay the parent's proofs from its separately recorded commit.
