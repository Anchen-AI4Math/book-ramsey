module
public import LeapsInBounds.Proofs.BookRamseyDefectTrTable
public import LeapsInBounds.Proofs.BookRamseyDefectTrLex
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Orbit.K3
open LeapsInBounds.Proofs.IncidenceCuts
open Model
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {t : Block} (h : Limited 3 t) (st : Stable 3 t) (hn : ¬ Canon 3 t)
include h in
private theorem c0 : Cut (flags t) 9728 0 := h.colCut 1 0 (by decide +kernel)
include h in
private theorem c1 : Cut (flags t) 0 918020 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c2 : Cut (flags t) 0 1442308 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c3 : Cut (flags t) 0 1704452 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c4 : Cut (flags t) 0 1835524 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c5 : Cut (flags t) 0 1966084 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c6 : Cut (flags t) 0 1966592 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c7 : Cut (flags t) 1180160 0 := h.colCut 2 0 (by decide +kernel)
include h in
private theorem c8 : Cut (flags t) 1835008 0 := h.colCut 2 1 (by decide +kernel)
include h in
private theorem c9 : Cut (flags t) 0 100795400 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c10 : Cut (flags t) 0 235012104 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c11 : Cut (flags t) 134349824 0 := h.colCut 3 0 (by decide +kernel)
include h in
private theorem c12 : Cut (flags t) 234881024 0 := h.colCut 3 2 (by decide +kernel)
include h in
private theorem c13 : Cut (flags t) 0 8623753232 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c14 : Cut (flags t) 0 17213687824 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c15 : Cut (flags t) 0 25770067984 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c16 : Cut (flags t) 0 25803360272 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c17 : Cut (flags t) 0 25803620368 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c18 : Cut (flags t) 0 25803622400 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c19 : Cut (flags t) 0 8657571872 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c20 : Cut (flags t) 0 2207613718560 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c21 : Cut (flags t) 0 2207680303136 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c22 : Cut (flags t) 0 2207680823328 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c23 : Cut (flags t) 0 2207680827392 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c24 : Cut (flags t) 0 17180926016 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c25 : Cut (flags t) 0 2199024312384 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c26 : Cut (flags t) 0 17314095168 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c27 : Cut (flags t) 0 2199157481536 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c28 : Cut (flags t) 0 2216203132992 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c29 : Cut (flags t) 0 17315135552 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c30 : Cut (flags t) 0 2199158521920 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c31 : Cut (flags t) 0 2216204173376 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c32 : Cut (flags t) 0 2216337342528 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c33 : Cut (flags t) 0 17315143680 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c34 : Cut (flags t) 0 2199158530048 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c35 : Cut (flags t) 0 2216204181504 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c36 : Cut (flags t) 0 2216337350656 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c37 : Cut (flags t) 0 2216338391040 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c38 : Cut (flags t) 135274496 0 := h.colCut 6 0 (by decide +kernel)
include h in
private theorem c39 : Cut (flags t) 17180140100 0 := h.pairCut 2 6 (by decide +kernel)
include h in
private theorem c40 : Cut (flags t) 1048644 0 := h.pairCut 2 6 (by decide +kernel)
include h in
private theorem c41 : Cut (flags t) 1057280 0 := h.pairCut 2 6 (by decide +kernel)
include h in
private theorem c42 : Cut (flags t) 135397376 0 := h.pairCut 2 6 (by decide +kernel)
include h in
private theorem c43 : Cut (flags t) 17181179904 0 := h.pairCut 2 6 (by decide +kernel)
include h in
private theorem c44 : Cut (flags t) 2199024828416 0 := h.pairCut 2 6 (by decide +kernel)
include h in
private theorem c45 : Cut (flags t) 67114024 0 := h.pairCut 3 5 (by decide +kernel)
include h in
private theorem c46 : Cut (flags t) 17213432904 0 := h.pairCut 3 6 (by decide +kernel)
include h in
private theorem c47 : Cut (flags t) 134217800 0 := h.pairCut 3 6 (by decide +kernel)
include h in
private theorem c48 : Cut (flags t) 134226944 0 := h.pairCut 3 6 (by decide +kernel)
include h in
private theorem c49 : Cut (flags t) 17347641344 0 := h.pairCut 3 6 (by decide +kernel)
include h in
private theorem c50 : Cut (flags t) 2199224582144 0 := h.pairCut 3 6 (by decide +kernel)
include h in
private theorem c51 : Cut (flags t) 100669488 0 := h.pairCut 4 5 (by decide +kernel)
include h in
private theorem c52 : Cut (flags t) 8589934640 0 := h.pairCut 4 5 (by decide +kernel)
include h in
private theorem c53 : Cut (flags t) 8690597888 0 := h.pairCut 4 5 (by decide +kernel)
include h in
private theorem c54 : Cut (flags t) 167782480 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c55 : Cut (flags t) 17179869264 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c56 : Cut (flags t) 17179879424 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c57 : Cut (flags t) 1585248 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c58 : Cut (flags t) 201338976 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c59 : Cut (flags t) 2199023255648 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c60 : Cut (flags t) 2199023267840 0 := h.pairCut 5 6 (by decide +kernel)
include h st in
private theorem c61 : Cut (flags t) 16 32 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c62 : Cut (flags t) 2096 4096 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c63 : Cut (flags t) 2048 4144 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c64 : Cut (flags t) 262192 530432 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c65 : Cut (flags t) 268288 524336 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c66 : Cut (flags t) 262144 530480 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c67 : Cut (flags t) 33560576 67895344 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c68 : Cut (flags t) 4 8 := symCut h.toModel st (![0,1,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c69 : Cut (flags t) 512 1036 := symCut h.toModel st (![0,1,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c70 : Cut (flags t) 524 1024 := symCut h.toModel st (![0,1,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c71 : Cut (flags t) 262144 33555980 := symCut h.toModel st (![0,1,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c72 : Cut (flags t) 263680 33554444 := symCut h.toModel st (![0,1,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c73 : Cut (flags t) 262156 33555968 := symCut h.toModel st (![0,1,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c74 : Cut (flags t) 524288 100664844 := symCut h.toModel st (![0,1,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c75 : Cut (flags t) 525824 100663308 := symCut h.toModel st (![0,1,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c76 : Cut (flags t) 786432 67110412 := symCut h.toModel st (![0,1,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c77 : Cut (flags t) 524300 100664832 := symCut h.toModel st (![0,1,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c78 : Cut (flags t) 1310720 201328140 := symCut h.toModel st (![0,1,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c79 : Cut (flags t) 1572864 167773708 := symCut h.toModel st (![0,1,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c80 : Cut (flags t) 1579008 201328188 := symCut h.toModel st (![0,1,3,2,5,4,6]) (![0,2,1]) (by decide +kernel)
include h in
private theorem c81 : Cut (flags t) 120 0 := h.momentCut {3,4,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c82 : Cut (flags t) 1188864 0 := h.momentCut {1,2,3,6} {0} (1) (by decide +kernel)
include h in
private theorem c83 : Cut (flags t) 15360 0 := h.momentCut {3,4,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c84 : Cut (flags t) 1179648 2199090888704 := h.momentCut {2,3,6} {0} (1) (by decide +kernel)
include hn in
private theorem c85 : Cut (flags t) 34877544 2224995044886 := reject hn (by decide +kernel)
include h in
private theorem c86 : Cut (flags t) 12386 0 := h.momentCut {0,1,5,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c87 : Cut (flags t) 34878560 2224995043870 := reject hn (by decide +kernel)
include hn in
private theorem c88 : Cut (flags t) 34878568 2224995043862 := reject hn (by decide +kernel)
include hn in
private theorem c89 : Cut (flags t) 34878576 2224995043854 := reject hn (by decide +kernel)
include hn in
private theorem c90 : Cut (flags t) 34879592 2224995042838 := reject hn (by decide +kernel)
include h in
private theorem c91 : Cut (flags t) 1572864 201457664 := h.momentCut {2,5,6} {1} (1) (by decide +kernel)
include hn in
private theorem c92 : Cut (flags t) 35268704 2224994653726 := reject hn (by decide +kernel)
include hn in
private theorem c93 : Cut (flags t) 35268706 2224994653724 := reject hn (by decide +kernel)
include h in
private theorem c94 : Cut (flags t) 1704040 0 := h.momentCut {2,3,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c95 : Cut (flags t) 35272776 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c96 : Cut (flags t) 1179648 17213685760 := h.momentCut {2,3,6} {0} (1) (by decide +kernel)
include h in
private theorem c97 : Cut (flags t) 1310720 167903232 := h.momentCut {2,4,6} {1} (1) (by decide +kernel)
include h in
private theorem c98 : Cut (flags t) 1056768 2199023783936 := h.momentCut {1,2,6} {0} (1) (by decide +kernel)
include h in
private theorem c99 : Cut (flags t) 68565096 0 := h.totalCut (by decide +kernel)
include h in
private theorem c100 : Cut (flags t) 1056768 17180133376 := h.momentCut {1,2,6} {0} (1) (by decide +kernel)
include h in
private theorem c101 : Cut (flags t) 100663296 56 := h.momentCut {3,4,5} {2} (1) (by decide +kernel)
include h in
private theorem c102 : Cut (flags t) 101857352 0 := h.weightCut 0 (by decide +kernel)
include hn in
private theorem c103 : Cut (flags t) 101857376 2224928065054 := reject hn (by decide +kernel)
include hn in
private theorem c104 : Cut (flags t) 101986376 2224927936054 := reject hn (by decide +kernel)
include h in
private theorem c105 : Cut (flags t) 8258 17179871248 := h.momentCut {0,1,6} {0} (1) (by decide +kernel)
include hn in
private theorem c106 : Cut (flags t) 101986400 2224927936030 := reject hn (by decide +kernel)
include h in
private theorem c107 : Cut (flags t) 67108904 655364 := h.momentCut {0,3,5} {2} (1) (by decide +kernel)
include hn in
private theorem c108 : Cut (flags t) 101986416 2224927936014 := reject hn (by decide +kernel)
include h in
private theorem c109 : Cut (flags t) 67122176 0 := h.momentCut {1,3,5,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c110 : Cut (flags t) 101988448 2224927933982 := reject hn (by decide +kernel)
include h in
private theorem c111 : Cut (flags t) 34996224 0 := h.momentCut {2,3,4,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c112 : Cut (flags t) 102246496 2224927675934 := reject hn (by decide +kernel)
include h in
private theorem c113 : Cut (flags t) 1056834 134349832 := h.momentCut {0,1,2,6} ∅ (1) (by decide +kernel)
include h in
private theorem c114 : Cut (flags t) 67108904 5122 := h.momentCut {0,3,5} {2} (1) (by decide +kernel)
include h in
private theorem c115 : Cut (flags t) 102246506 0 := h.totalCut (by decide +kernel)
include h in
private theorem c116 : Cut (flags t) 33565696 0 := h.momentCut {1,3,4,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c117 : Cut (flags t) 102250568 2224927671862 := reject hn (by decide +kernel)
include h in
private theorem c118 : Cut (flags t) 102250570 0 := h.totalCut (by decide +kernel)
include h in
private theorem c119 : Cut (flags t) 68812800 0 := h.momentCut {2,3,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c120 : Cut (flags t) 135267840 0 := h.momentCut {1,2,3,6} {0} (1) (by decide +kernel)
include h in
private theorem c121 : Cut (flags t) 1310720 10752 := h.momentCut {2,4,6} {1} (1) (by decide +kernel)
include h in
private theorem c122 : Cut (flags t) 135266304 2199090888704 := h.momentCut {2,3,6} {0} (1) (by decide +kernel)
include h in
private theorem c123 : Cut (flags t) 135266304 17213685760 := h.momentCut {2,3,6} {0} (1) (by decide +kernel)
include h in
private theorem c124 : Cut (flags t) 134225920 2199090368512 := h.momentCut {1,3,6} {0} (1) (by decide +kernel)
include hn in
private theorem c125 : Cut (flags t) 168439920 2224861482510 := reject hn (by decide +kernel)
include hn in
private theorem c126 : Cut (flags t) 168441920 2224861480510 := reject hn (by decide +kernel)
include h in
private theorem c127 : Cut (flags t) 168441922 0 := h.weightCut 0 (by decide +kernel)
include hn in
private theorem c128 : Cut (flags t) 168441952 2224861480478 := reject hn (by decide +kernel)
include h in
private theorem c129 : Cut (flags t) 167772160 11264 := h.momentCut {3,4,6} {2} (1) (by decide +kernel)
include h in
private theorem c130 : Cut (flags t) 1572864 12800 := h.momentCut {2,5,6} {1} (1) (by decide +kernel)
include hn in
private theorem c131 : Cut (flags t) 169350256 2224860572174 := reject hn (by decide +kernel)
include h in
private theorem c132 : Cut (flags t) 169350258 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c133 : Cut (flags t) 169351232 2224860571198 := reject hn (by decide +kernel)
include hn in
private theorem c134 : Cut (flags t) 169351234 2224860571196 := reject hn (by decide +kernel)
include hn in
private theorem c135 : Cut (flags t) 169351264 2224860571166 := reject hn (by decide +kernel)
include hn in
private theorem c136 : Cut (flags t) 169351266 2224860571164 := reject hn (by decide +kernel)
include hn in
private theorem c137 : Cut (flags t) 169351280 2224860571150 := reject hn (by decide +kernel)
include h in
private theorem c138 : Cut (flags t) 169351282 0 := h.totalCut (by decide +kernel)
include h in
private theorem c139 : Cut (flags t) 167775232 0 := h.momentCut {1,3,4,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c140 : Cut (flags t) 202640480 2224827281950 := reject hn (by decide +kernel)
include hn in
private theorem c141 : Cut (flags t) 202640482 2224827281948 := reject hn (by decide +kernel)
include h in
private theorem c142 : Cut (flags t) 201331712 0 := h.momentCut {1,3,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c143 : Cut (flags t) 8589934592 48 := h.momentCut {4,5} {1,2} (1) (by decide +kernel)
include h in
private theorem c144 : Cut (flags t) 8591245312 0 := h.momentCut {2,4,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c145 : Cut (flags t) 8591507456 0 := h.momentCut {2,4,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c146 : Cut (flags t) 8758374496 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c147 : Cut (flags t) 8791926880 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c148 : Cut (flags t) 17180131328 167903232 := h.momentCut {2,4,6} {1} (1) (by decide +kernel)
include hn in
private theorem c149 : Cut (flags t) 17180274792 2207849647638 := reject hn (by decide +kernel)
include hn in
private theorem c150 : Cut (flags t) 17180275304 2207849647126 := reject hn (by decide +kernel)
include h in
private theorem c151 : Cut (flags t) 132096 14 := h.momentCut {1,2,3} {0} (1) (by decide +kernel)
include hn in
private theorem c152 : Cut (flags t) 17180275816 2207849646614 := reject hn (by decide +kernel)
include h in
private theorem c153 : Cut (flags t) 17180275820 0 := h.totalCut (by decide +kernel)
include h in
private theorem c154 : Cut (flags t) 17180655616 0 := h.momentCut {2,4,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c155 : Cut (flags t) 17180917760 167903232 := h.momentCut {2,4,6} {1} (1) (by decide +kernel)
include h in
private theorem c156 : Cut (flags t) 17181442048 0 := h.momentCut {2,4,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c157 : Cut (flags t) 17213554764 2207680823296 := h.momentCut {2,3,4,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c158 : Cut (flags t) 17213567592 2207816354838 := reject hn (by decide +kernel)
include h in
private theorem c159 : Cut (flags t) 17213685760 2207680823296 := h.momentCut {2,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c160 : Cut (flags t) 17213423616 1441792 := h.momentCut {3,4,6} {2} (1) (by decide +kernel)
include hn in
private theorem c161 : Cut (flags t) 17214087264 2207815835166 := reject hn (by decide +kernel)
include h in
private theorem c162 : Cut (flags t) 8258 135267852 := h.momentCut {0,1,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c163 : Cut (flags t) 17214087272 2207815835158 := reject hn (by decide +kernel)
include hn in
private theorem c164 : Cut (flags t) 17214087274 2207815835156 := reject hn (by decide +kernel)
include h in
private theorem c165 : Cut (flags t) 655404 0 := h.momentCut {0,2,3,5} ∅ (1) (by decide +kernel)
include hn in
private theorem c166 : Cut (flags t) 17214087784 2207815834646 := reject hn (by decide +kernel)
include h in
private theorem c167 : Cut (flags t) 17214087786 0 := h.totalCut (by decide +kernel)
include h in
private theorem c168 : Cut (flags t) 9216 2199090368512 := h.momentCut {1,3,6} {0} (1) (by decide +kernel)
include hn in
private theorem c169 : Cut (flags t) 17214091328 2207815831102 := reject hn (by decide +kernel)
include hn in
private theorem c170 : Cut (flags t) 17214091336 2207815831094 := reject hn (by decide +kernel)
include hn in
private theorem c171 : Cut (flags t) 17214091338 2207815831092 := reject hn (by decide +kernel)
include hn in
private theorem c172 : Cut (flags t) 17214091340 2207815831090 := reject hn (by decide +kernel)
include h in
private theorem c173 : Cut (flags t) 17214091342 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c174 : Cut (flags t) 17214091360 2207815831070 := reject hn (by decide +kernel)
include hn in
private theorem c175 : Cut (flags t) 17214091368 2207815831062 := reject hn (by decide +kernel)
include h in
private theorem c176 : Cut (flags t) 17214091848 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c177 : Cut (flags t) 17214092354 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c178 : Cut (flags t) 17213423616 11264 := h.momentCut {3,4,6} {2} (1) (by decide +kernel)
include h in
private theorem c179 : Cut (flags t) 1536 14 := h.momentCut {1,2,3} {0} (1) (by decide +kernel)
include hn in
private theorem c180 : Cut (flags t) 17214477922 2207815444508 := reject hn (by decide +kernel)
include hn in
private theorem c181 : Cut (flags t) 17214477928 2207815444502 := reject hn (by decide +kernel)
include h in
private theorem c182 : Cut (flags t) 17214477930 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c183 : Cut (flags t) 17214478952 2207815443478 := reject hn (by decide +kernel)
include h in
private theorem c184 : Cut (flags t) 17214478954 0 := h.totalCut (by decide +kernel)
include h in
private theorem c185 : Cut (flags t) 17214479970 0 := h.totalCut (by decide +kernel)
include h in
private theorem c186 : Cut (flags t) 17214479976 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c187 : Cut (flags t) 17214484524 2207815437906 := reject hn (by decide +kernel)
include hn in
private theorem c188 : Cut (flags t) 17214484526 2207815437904 := reject hn (by decide +kernel)
include h in
private theorem c189 : Cut (flags t) 33554456 3074 := h.momentCut {0,3,4} {2} (1) (by decide +kernel)
include h in
private theorem c190 : Cut (flags t) 17214484542 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c191 : Cut (flags t) 17214485548 2207815436882 := reject hn (by decide +kernel)
include h in
private theorem c192 : Cut (flags t) 17214485550 0 := h.totalCut (by decide +kernel)
include h in
private theorem c193 : Cut (flags t) 17214485564 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c194 : Cut (flags t) 17247379562 2207782542868 := reject hn (by decide +kernel)
include h in
private theorem c195 : Cut (flags t) 17247380074 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c196 : Cut (flags t) 17247380578 2207782541852 := reject hn (by decide +kernel)
include hn in
private theorem c197 : Cut (flags t) 17247380584 2207782541846 := reject hn (by decide +kernel)
include h in
private theorem c198 : Cut (flags t) 17247380586 0 := h.totalCut (by decide +kernel)
include h in
private theorem c199 : Cut (flags t) 17247380588 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c200 : Cut (flags t) 17247383624 2207782538806 := reject hn (by decide +kernel)
include hn in
private theorem c201 : Cut (flags t) 17247383626 2207782538804 := reject hn (by decide +kernel)
include hn in
private theorem c202 : Cut (flags t) 17247383656 2207782538774 := reject hn (by decide +kernel)
include h in
private theorem c203 : Cut (flags t) 17247384136 0 := h.weightCut 0 (by decide +kernel)
include hn in
private theorem c204 : Cut (flags t) 17248159840 2207781762590 := reject hn (by decide +kernel)
include hn in
private theorem c205 : Cut (flags t) 17248159842 2207781762588 := reject hn (by decide +kernel)
include h in
private theorem c206 : Cut (flags t) 68288616 13824 := h.momentCut {2,3,5,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c207 : Cut (flags t) 17248160866 2207781761564 := reject hn (by decide +kernel)
include hn in
private theorem c208 : Cut (flags t) 17248160872 2207781761558 := reject hn (by decide +kernel)
include h in
private theorem c209 : Cut (flags t) 17248160874 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c210 : Cut (flags t) 17248163904 2207781758526 := reject hn (by decide +kernel)
include hn in
private theorem c211 : Cut (flags t) 17248163906 2207781758524 := reject hn (by decide +kernel)
include hn in
private theorem c212 : Cut (flags t) 17248163912 2207781758518 := reject hn (by decide +kernel)
include hn in
private theorem c213 : Cut (flags t) 17248163914 2207781758516 := reject hn (by decide +kernel)
include hn in
private theorem c214 : Cut (flags t) 17248163936 2207781758494 := reject hn (by decide +kernel)
include hn in
private theorem c215 : Cut (flags t) 17248163938 2207781758492 := reject hn (by decide +kernel)
include hn in
private theorem c216 : Cut (flags t) 17248163944 2207781758486 := reject hn (by decide +kernel)
include h in
private theorem c217 : Cut (flags t) 17248163946 0 := h.totalCut (by decide +kernel)
include h in
private theorem c218 : Cut (flags t) 17248164930 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c219 : Cut (flags t) 17248164936 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c220 : Cut (flags t) 1179648 76 := h.momentCut {2,3,6} {0} (1) (by decide +kernel)
include h in
private theorem c221 : Cut (flags t) 1056768 70 := h.momentCut {1,2,6} {0} (1) (by decide +kernel)
include h in
private theorem c222 : Cut (flags t) 17248170042 0 := h.totalCut (by decide +kernel)
include h in
private theorem c223 : Cut (flags t) 17248170044 0 := h.totalCut (by decide +kernel)
include h in
private theorem c224 : Cut (flags t) 17280532480 0 := h.momentCut {3,4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c225 : Cut (flags t) 134348800 2199090888704 := h.momentCut {2,3,6} {0} (1) (by decide +kernel)
include h in
private theorem c226 : Cut (flags t) 17180131328 84 := h.momentCut {2,4,6} {1} (1) (by decide +kernel)
include h in
private theorem c227 : Cut (flags t) 8704 70 := h.momentCut {1,2,6} {0} (1) (by decide +kernel)
include h in
private theorem c228 : Cut (flags t) 17314361914 0 := h.totalCut (by decide +kernel)
include h in
private theorem c229 : Cut (flags t) 17314624058 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c230 : Cut (flags t) 17314754616 2207715167814 := reject hn (by decide +kernel)
include h in
private theorem c231 : Cut (flags t) 17314754618 0 := h.totalCut (by decide +kernel)
include h in
private theorem c232 : Cut (flags t) 17381195776 0 := h.momentCut {3,4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c233 : Cut (flags t) 25769803776 0 := h.momentCut {4,5,6} {1,2} (1) (by decide +kernel)
include h in
private theorem c234 : Cut (flags t) 2199024566272 0 := h.momentCut {2,4,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c235 : Cut (flags t) 2199024304128 201457664 := h.momentCut {2,5,6} {1} (1) (by decide +kernel)
include hn in
private theorem c236 : Cut (flags t) 2199057999914 25971922516 := reject hn (by decide +kernel)
include hn in
private theorem c237 : Cut (flags t) 2199057999916 25971922514 := reject hn (by decide +kernel)
include h in
private theorem c238 : Cut (flags t) 2199057999918 0 := h.totalCut (by decide +kernel)
include h in
private theorem c239 : Cut (flags t) 2199123918848 0 := h.momentCut {3,4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c240 : Cut (flags t) 272896 0 := h.momentCut {1,2,4,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c241 : Cut (flags t) 2199157876776 25872045654 := reject hn (by decide +kernel)
include hn in
private theorem c242 : Cut (flags t) 2199157876778 25872045652 := reject hn (by decide +kernel)
include h in
private theorem c243 : Cut (flags t) 2199024041984 0 := h.momentCut {2,4,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c244 : Cut (flags t) 2199191027712 0 := h.momentCut {3,4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c245 : Cut (flags t) 2207613190144 0 := h.momentCut {4,5,6} {1,2} (1) (by decide +kernel)
include h in
private theorem c246 : Cut (flags t) 2216203124736 0 := h.momentCut {4,5,6} {1,2} (1) (by decide +kernel)
include h in
private theorem c247 : Cut (flags t) 2199158521856 0 := propagate (add 25 (c244 h) (add 34 (c246 h) (add 18 (c123 h) (add 0 (c234 h) (nil (flags t)))))) (by decide +kernel)
include hn in
private theorem c248 : Cut (flags t) 2199157876776 25872045652 := propagate (add 1 (c241 hn) (add 0 (c242 hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c249 : Cut (flags t) 2199157876744 0 := propagate (add 9 (c240 h) (add 12 (c60 h) (add 19 (c243 h) (add 26 (c50 h) (add 33 (c245 h) (add 5 (c19 h) (add 4 (c62 h st) (add 6 (c59 h) (add 10 (c11 h) (add 20 (c247 h) (add 25 (c244 h) (add 34 (c246 h) (add 2 (c73 h st) (add 0 (c248 hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c250 : Cut (flags t) 2199157876736 0 := propagate (add 10 (c11 h) (add 25 (c244 h) (add 9 (c240 h) (add 3 (c249 h st hn) (add 2 (c68 h st) (add 0 (c71 h st) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c251 : Cut (flags t) 2199157874688 0 := propagate (add 19 (c243 h) (add 25 (c244 h) (add 26 (c50 h) (add 34 (c246 h) (add 33 (c245 h) (add 12 (c60 h) (add 5 (c19 h) (add 11 (c250 h st hn) (add 4 (c16 h) (add 0 (c64 h st) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c252 : Cut (flags t) 2199157866496 0 := propagate (add 20 (c247 h) (add 25 (c244 h) (add 34 (c246 h) (add 10 (c11 h) (add 13 (c251 h st hn) (add 6 (c24 h) (add 3 (c47 h) (add 2 (c68 h st) (add 9 (c69 h st) (add 0 (c71 h st) (nil (flags t)))))))))))) (by decide +kernel)
include h st in
private theorem c253 : Cut (flags t) 262144 102367240 := propagate (add 2 (c68 h st) (add 10 (c9 h) (add 9 (c72 h st) (add 0 (c3 h) (nil (flags t)))))) (by decide +kernel)
include h st in
private theorem c254 : Cut (flags t) 262152 35259904 := propagate (add 2 (c3 h) (add 0 (c73 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c255 : Cut (flags t) 2199157735424 0 := propagate (add 20 (c247 h) (add 25 (c244 h) (add 26 (c50 h) (add 34 (c246 h) (add 33 (c245 h) (add 19 (c243 h) (add 17 (c252 h st hn) (add 3 (c253 h st) (add 6 (c47 h) (add 13 (c24 h) (add 12 (c60 h) (add 10 (c48 h) (add 5 (c19 h) (add 9 (c254 h st) (add 11 (c240 h) (add 4 (c16 h) (add 0 (c64 h st) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c256 : Cut (flags t) 2199157473280 0 := propagate (add 34 (c246 h) (add 33 (c245 h) (add 25 (c244 h) (add 20 (c247 h) (add 18 (c255 h st hn) (add 4 (c17 h) (add 11 (c18 h) (add 5 (c61 h st) (add 12 (c62 h st) (add 6 (c59 h) (add 13 (c60 h) (add 0 (c24 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c257 : Cut (flags t) 2199023255552 33816576 := propagate (add 27 (c256 h st hn) (add 34 (c246 h) (add 33 (c245 h) (add 4 (c17 h) (add 11 (c18 h) (add 5 (c61 h st) (add 12 (c62 h st) (add 6 (c59 h) (add 13 (c60 h) (add 0 (c26 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c258 : Cut (flags t) 2199023255552 33554432 := propagate (add 27 (c256 h st hn) (add 34 (c246 h) (add 33 (c245 h) (add 18 (c257 h st hn) (add 20 (c234 h) (add 13 (c33 h) (add 6 (c29 h) (add 12 (c60 h) (add 5 (c59 h) (add 4 (c61 h st) (add 11 (c63 h st) (add 0 (c16 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c259 : Cut (flags t) 2199023517696 0 := propagate (add 25 (c258 h st hn) (add 26 (c239 h) (add 27 (c256 h st hn) (add 34 (c246 h) (add 33 (c245 h) (add 20 (c234 h) (add 19 (c243 h) (add 13 (c33 h) (add 6 (c29 h) (add 12 (c60 h) (add 5 (c59 h) (add 0 (c19 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c260 : Cut (flags t) 2199023255552 4128 := propagate (add 18 (c259 h st hn) (add 34 (c246 h) (add 33 (c245 h) (add 4 (c61 h st) (add 11 (c63 h st) (add 0 (c15 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c261 : Cut (flags t) 2199023263752 4 := propagate (add 12 (c60 h) (add 5 (c260 h st hn) (add 18 (c259 h st hn) (add 34 (c246 h) (add 27 (c256 h st hn) (add 6 (c59 h) (add 20 (c29 h) (add 11 (c100 h) (add 4 (c62 h st) (add 25 (c258 h st hn) (add 26 (c239 h) (add 17 (c235 h) (add 10 (c82 h) (add 9 (c41 h) (add 19 (c44 h) (add 33 (c245 h) (add 1 (c221 h) (add 0 (c236 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c262 : Cut (flags t) 2199023263752 0 := propagate (add 12 (c60 h) (add 5 (c260 h st hn) (add 18 (c259 h st hn) (add 34 (c246 h) (add 27 (c256 h st hn) (add 6 (c59 h) (add 20 (c29 h) (add 11 (c100 h) (add 4 (c62 h st) (add 25 (c258 h st hn) (add 26 (c239 h) (add 17 (c235 h) (add 10 (c82 h) (add 9 (c41 h) (add 19 (c44 h) (add 33 (c245 h) (add 2 (c261 h st hn) (add 1 (c238 h) (add 0 (c237 hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c263 : Cut (flags t) 2199023263744 0 := propagate (add 25 (c258 h st hn) (add 26 (c239 h) (add 27 (c256 h st hn) (add 34 (c246 h) (add 12 (c60 h) (add 5 (c260 h st hn) (add 6 (c59 h) (add 20 (c29 h) (add 17 (c235 h) (add 3 (c262 h st hn) (add 2 (c68 h st) (add 0 (c220 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c264 : Cut (flags t) 2199023255552 0 := propagate (add 33 (c245 h) (add 34 (c246 h) (add 27 (c256 h st hn) (add 25 (c258 h st hn) (add 26 (c239 h) (add 18 (c259 h st hn) (add 13 (c263 h st hn) (add 6 (c26 h) (add 20 (c33 h) (add 5 (c59 h) (add 19 (c44 h) (add 4 (c61 h st) (add 12 (c260 h st hn) (add 11 (c15 h) (add 0 (c67 h st) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c265 : Cut (flags t) 169351232 25837315644 := propagate (add 41 (c264 h st hn) (add 1 (c133 hn) (add 0 (c134 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c266 : Cut (flags t) 4160 17246986272 := propagate (add 41 (c264 h st hn) (add 4 (c61 h st) (add 33 (c143 h) (add 20 (c35 h) (add 2 (c40 h) (add 27 (c36 h) (add 17 (c42 h) (add 3 (c47 h) (add 19 (c122 h) (add 18 (c8 h) (add 25 (c17 h) (add 11 (c15 h) (add 10 (c139 h) (add 9 (c69 h st) (add 0 (c265 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st in
private theorem c267 : Cut (flags t) 202379264 17179869196 := propagate (add 25 (c12 h) (add 10 (c142 h) (add 18 (c123 h) (add 9 (c69 h st) (add 0 (c71 h st) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c268 : Cut (flags t) 169351264 25837315612 := propagate (add 41 (c264 h st hn) (add 1 (c136 hn) (add 0 (c135 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c269 : Cut (flags t) 169351264 25837315596 := propagate (add 41 (c264 h st hn) (add 4 (c268 h st hn) (add 1 (c138 h) (add 0 (c137 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c270 : Cut (flags t) 4160 17179878400 := propagate (add 41 (c264 h st hn) (add 20 (c35 h) (add 27 (c36 h) (add 3 (c47 h) (add 2 (c40 h) (add 26 (c267 h st) (add 19 (c122 h) (add 18 (c8 h) (add 25 (c123 h) (add 33 (c145 h) (add 5 (c266 h st hn) (add 17 (c42 h) (add 9 (c69 h st) (add 11 (c129 h) (add 0 (c269 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c271 : Cut (flags t) 169350256 25837316620 := propagate (add 41 (c264 h st hn) (add 1 (c131 hn) (add 0 (c132 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c272 : Cut (flags t) 4160 17179877376 := propagate (add 41 (c264 h st hn) (add 20 (c35 h) (add 2 (c40 h) (add 27 (c36 h) (add 17 (c42 h) (add 3 (c47 h) (add 26 (c267 h st) (add 19 (c122 h) (add 5 (c266 h st hn) (add 18 (c8 h) (add 33 (c145 h) (add 25 (c123 h) (add 10 (c270 h st hn) (add 9 (c120 h) (add 11 (c139 h) (add 4 (c15 h) (add 0 (c271 h st hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st in
private theorem c273 : Cut (flags t) 135266816 12 := propagate (add 10 (c69 h st) (add 0 (c120 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c274 : Cut (flags t) 202640480 25804026396 := propagate (add 41 (c264 h st hn) (add 1 (c140 hn) (add 0 (c141 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c275 : Cut (flags t) 96 17179877376 := propagate (add 41 (c264 h st hn) (add 20 (c35 h) (add 2 (c40 h) (add 27 (c36 h) (add 3 (c47 h) (add 9 (c273 h st) (add 17 (c42 h) (add 12 (c272 h st hn) (add 19 (c130 h) (add 18 (c1 h) (add 26 (c122 h) (add 25 (c12 h) (add 10 (c71 h st) (add 11 (c121 h) (add 33 (c144 h) (add 4 (c62 h st) (add 0 (c274 h st hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c276 : Cut (flags t) 64 17179877376 := propagate (add 41 (c264 h st hn) (add 27 (c36 h) (add 20 (c35 h) (add 3 (c47 h) (add 17 (c42 h) (add 2 (c40 h) (add 12 (c272 h st hn) (add 9 (c273 h st) (add 19 (c130 h) (add 18 (c1 h) (add 33 (c144 h) (add 5 (c275 h st hn) (add 0 (c20 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st in
private theorem c277 : Cut (flags t) 134742016 101974536 := propagate (add 2 (c68 h st) (add 17 (c2 h) (add 10 (c74 h st) (add 0 (c11 h) (nil (flags t)))))) (by decide +kernel)
include h st in
private theorem c278 : Cut (flags t) 524800 100663308 := propagate (add 10 (c75 h st) (add 0 (c69 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c279 : Cut (flags t) 17314086976 4096 := propagate (add 41 (c264 h st hn) (add 33 (c233 h) (add 25 (c49 h) (add 26 (c232 h) (add 3 (c47 h) (add 19 (c23 h) (add 2 (c68 h st) (add 20 (c156 h) (add 18 (c154 h) (add 9 (c277 h st) (add 0 (c278 h st) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c280 : Cut (flags t) 17248159840 8758507036 := propagate (add 41 (c264 h st hn) (add 1 (c205 hn) (add 0 (c204 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c281 : Cut (flags t) 17248159840 8758506012 := propagate (add 41 (c264 h st hn) (add 10 (c280 h st hn) (add 1 (c151 h) (add 0 (c207 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c282 : Cut (flags t) 17248160872 8758506004 := propagate (add 41 (c264 h st hn) (add 1 (c208 hn) (add 0 (c209 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c283 : Cut (flags t) 17248159840 8758506004 := propagate (add 3 (c281 h st hn) (add 10 (c206 h) (add 0 (c282 h st hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c284 : Cut (flags t) 64 12288 := propagate (add 41 (c264 h st hn) (add 34 (c276 h st hn) (add 33 (c233 h) (add 4 (c55 h) (add 27 (c279 h st hn) (add 20 (c34 h) (add 18 (c43 h) (add 2 (c40 h) (add 19 (c156 h) (add 26 (c23 h) (add 5 (c20 h) (add 25 (c224 h) (add 17 (c155 h) (add 11 (c13 h) (add 9 (c7 h) (add 0 (c283 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c285 : Cut (flags t) 67108968 532996 := propagate (add 41 (c264 h st hn) (add 34 (c276 h st hn) (add 25 (c224 h) (add 4 (c55 h) (add 33 (c233 h) (add 27 (c232 h) (add 20 (c34 h) (add 18 (c43 h) (add 11 (c13 h) (add 17 (c155 h) (add 12 (c284 h st hn) (add 10 (c219 h) (add 1 (c217 h) (add 0 (c216 hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c286 : Cut (flags t) 17248163936 8758502940 := propagate (add 41 (c264 h st hn) (add 1 (c215 hn) (add 0 (c214 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c287 : Cut (flags t) 17248163936 8758501916 := propagate (add 10 (c286 h st hn) (add 1 (c151 h) (add 0 (c218 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c288 : Cut (flags t) 67108960 532996 := propagate (add 41 (c264 h st hn) (add 34 (c276 h st hn) (add 25 (c224 h) (add 4 (c55 h) (add 33 (c233 h) (add 27 (c232 h) (add 20 (c34 h) (add 18 (c43 h) (add 11 (c13 h) (add 17 (c155 h) (add 12 (c284 h st hn) (add 3 (c285 h st hn) (add 0 (c287 h st hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h in
private theorem c289 : Cut (flags t) 17248031808 12 := propagate (add 25 (c224 h) (add 4 (c55 h) (add 33 (c233 h) (add 18 (c43 h) (add 11 (c13 h) (add 27 (c232 h) (add 17 (c155 h) (add 1 (c151 h) (add 0 (c218 h) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c290 : Cut (flags t) 17248163904 8758502972 := propagate (add 41 (c264 h st hn) (add 1 (c211 hn) (add 0 (c210 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c291 : Cut (flags t) 67108928 533004 := propagate (add 41 (c264 h st hn) (add 5 (c288 h st hn) (add 34 (c276 h st hn) (add 25 (c224 h) (add 4 (c55 h) (add 33 (c233 h) (add 27 (c232 h) (add 20 (c34 h) (add 18 (c43 h) (add 11 (c13 h) (add 17 (c155 h) (add 12 (c284 h st hn) (add 10 (c289 h) (add 0 (c290 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c292 : Cut (flags t) 17248163912 8758502964 := propagate (add 41 (c264 h st hn) (add 1 (c213 hn) (add 0 (c212 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c293 : Cut (flags t) 67108928 532996 := propagate (add 41 (c264 h st hn) (add 12 (c284 h st hn) (add 34 (c276 h st hn) (add 33 (c233 h) (add 4 (c55 h) (add 25 (c224 h) (add 27 (c232 h) (add 20 (c34 h) (add 18 (c43 h) (add 17 (c155 h) (add 11 (c13 h) (add 5 (c288 h st hn) (add 3 (c291 h st hn) (add 10 (c219 h) (add 0 (c292 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c294 : Cut (flags t) 17180917760 67633668 := propagate (add 41 (c264 h st hn) (add 18 (c43 h) (add 17 (c84 h) (add 0 (c1 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c295 : Cut (flags t) 64 532996 := propagate (add 41 (c264 h st hn) (add 34 (c276 h st hn) (add 26 (c293 h st hn) (add 20 (c294 h st hn) (add 27 (c34 h) (add 17 (c3 h) (add 0 (c225 h) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c296 : Cut (flags t) 64 8708 := propagate (add 41 (c264 h st hn) (add 34 (c276 h st hn) (add 19 (c295 h st hn) (add 20 (c156 h) (add 18 (c154 h) (add 27 (c34 h) (add 17 (c2 h) (add 25 (c49 h) (add 26 (c232 h) (add 3 (c47 h) (add 10 (c11 h) (add 0 (c74 h st) (nil (flags t)))))))))))))) (by decide +kernel)
include h st in
private theorem c297 : Cut (flags t) 17314087488 67108868 := propagate (add 25 (c49 h) (add 3 (c47 h) (add 10 (c69 h st) (add 20 (c273 h st) (add 19 (c278 h st) (add 17 (c11 h) (add 18 (c72 h st) (add 0 (c5 h) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c298 : Cut (flags t) 17214477922 8792186908 := propagate (add 41 (c264 h st hn) (add 11 (c180 hn) (add 0 (c185 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c299 : Cut (flags t) 64 67117068 := propagate (add 41 (c264 h st hn) (add 34 (c276 h st hn) (add 9 (c296 h st hn) (add 27 (c297 h st) (add 20 (c34 h) (add 19 (c156 h) (add 17 (c84 h) (add 25 (c155 h) (add 33 (c233 h) (add 5 (c22 h) (add 18 (c43 h) (add 12 (c284 h st hn) (add 4 (c55 h) (add 10 (c69 h st) (add 1 (c179 h) (add 0 (c298 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c300 : Cut (flags t) 1088 67117060 := propagate (add 41 (c264 h st hn) (add 3 (c299 h st hn) (add 34 (c276 h st hn) (add 9 (c296 h st hn) (add 27 (c297 h st) (add 20 (c34 h) (add 19 (c156 h) (add 17 (c84 h) (add 25 (c155 h) (add 33 (c233 h) (add 5 (c22 h) (add 18 (c43 h) (add 12 (c284 h st hn) (add 4 (c55 h) (add 1 (c182 h) (add 11 (c186 h) (add 0 (c181 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c301 : Cut (flags t) 17214478952 8792187924 := propagate (add 41 (c264 h st hn) (add 1 (c183 hn) (add 0 (c184 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c302 : Cut (flags t) 64 67117060 := propagate (add 41 (c264 h st hn) (add 9 (c296 h st hn) (add 12 (c284 h st hn) (add 34 (c276 h st hn) (add 33 (c233 h) (add 4 (c55 h) (add 27 (c297 h st) (add 20 (c34 h) (add 18 (c43 h) (add 19 (c156 h) (add 17 (c84 h) (add 5 (c22 h) (add 25 (c155 h) (add 3 (c299 h st hn) (add 10 (c300 h st hn) (add 11 (c178 h) (add 0 (c301 h st hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c303 : Cut (flags t) 64 8196 := propagate (add 41 (c264 h st hn) (add 34 (c276 h st hn) (add 9 (c296 h st hn) (add 26 (c302 h st hn) (add 25 (c224 h) (add 27 (c232 h) (add 20 (c34 h) (add 17 (c7 h) (add 0 (c155 h) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c304 : Cut (flags t) 64 8192 := propagate (add 41 (c264 h st hn) (add 2 (c303 h st hn) (add 3 (c68 h st) (add 20 (c40 h) (add 27 (c47 h) (add 0 (c34 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c305 : Cut (flags t) 0 8256 := propagate (add 41 (c264 h st hn) (add 34 (c28 h) (add 27 (c27 h) (add 20 (c25 h) (add 26 (c232 h) (add 19 (c156 h) (add 0 (c122 h) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c306 : Cut (flags t) 0 8192 := propagate (add 6 (c304 h st hn) (add 0 (c305 h st hn) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c307 : Cut (flags t) 8 35259904 := propagate (add 18 (c6 h) (add 0 (c254 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c308 : Cut (flags t) 134217728 524352 := propagate (add 41 (c264 h st hn) (add 13 (c306 h st hn) (add 20 (c38 h) (add 34 (c31 h) (add 26 (c232 h) (add 12 (c124 h) (add 25 (c49 h) (add 33 (c233 h) (add 10 (c48 h) (add 5 (c22 h) (add 17 (c225 h) (add 3 (c9 h) (add 9 (c307 h st) (add 2 (c70 h st) (add 1 (c227 h) (add 18 (c5 h) (add 4 (c226 h) (add 0 (c228 h) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c309 : Cut (flags t) 134218248 68 := propagate (add 41 (c264 h st hn) (add 13 (c306 h st hn) (add 20 (c38 h) (add 34 (c31 h) (add 25 (c49 h) (add 11 (c56 h) (add 33 (c233 h) (add 19 (c308 h st hn) (add 18 (c154 h) (add 4 (c13 h) (add 5 (c61 h st) (add 26 (c232 h) (add 12 (c124 h) (add 1 (c229 h) (add 0 (c227 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c310 : Cut (flags t) 134217736 68 := propagate (add 41 (c264 h st hn) (add 13 (c306 h st hn) (add 20 (c38 h) (add 34 (c31 h) (add 25 (c49 h) (add 11 (c56 h) (add 33 (c233 h) (add 19 (c308 h st hn) (add 18 (c154 h) (add 4 (c13 h) (add 5 (c61 h st) (add 26 (c232 h) (add 12 (c124 h) (add 10 (c48 h) (add 9 (c309 h st hn) (add 17 (c2 h) (add 1 (c231 h) (add 0 (c230 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c311 : Cut (flags t) 134217728 68 := propagate (add 13 (c306 h st hn) (add 41 (c264 h st hn) (add 20 (c38 h) (add 34 (c31 h) (add 19 (c308 h st hn) (add 18 (c154 h) (add 26 (c232 h) (add 25 (c49 h) (add 10 (c48 h) (add 3 (c310 h st hn) (add 9 (c277 h st) (add 0 (c69 h st) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c312 : Cut (flags t) 134217728 64 := propagate (add 13 (c306 h st hn) (add 41 (c264 h st hn) (add 20 (c38 h) (add 10 (c48 h) (add 34 (c31 h) (add 25 (c49 h) (add 26 (c232 h) (add 19 (c308 h st hn) (add 2 (c311 h st hn) (add 3 (c68 h st) (add 9 (c70 h st) (add 0 (c77 h st) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c313 : Cut (flags t) 20 67109952 := propagate (add 41 (c264 h st hn) (add 13 (c306 h st hn) (add 27 (c312 h st hn) (add 34 (c32 h) (add 20 (c30 h) (add 19 (c156 h) (add 17 (c84 h) (add 25 (c155 h) (add 33 (c233 h) (add 5 (c22 h) (add 3 (c68 h st) (add 12 (c98 h) (add 11 (c56 h) (add 1 (c190 h) (add 0 (c189 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c314 : Cut (flags t) 17214476332 8792182352 := propagate (add 13 (c306 h st hn) (add 41 (c264 h st hn) (add 1 (c187 hn) (add 0 (c188 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c315 : Cut (flags t) 4 67109952 := propagate (add 13 (c306 h st hn) (add 41 (c264 h st hn) (add 27 (c312 h st hn) (add 34 (c32 h) (add 20 (c30 h) (add 19 (c156 h) (add 17 (c84 h) (add 25 (c155 h) (add 33 (c233 h) (add 5 (c22 h) (add 3 (c68 h st) (add 12 (c98 h) (add 9 (c41 h) (add 18 (c43 h) (add 11 (c56 h) (add 4 (c313 h st hn) (add 0 (c314 h st hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c316 : Cut (flags t) 4 67108928 := propagate (add 41 (c264 h st hn) (add 13 (c306 h st hn) (add 3 (c68 h st) (add 27 (c312 h st hn) (add 20 (c30 h) (add 34 (c32 h) (add 19 (c156 h) (add 12 (c98 h) (add 9 (c41 h) (add 18 (c43 h) (add 11 (c56 h) (add 33 (c233 h) (add 17 (c84 h) (add 5 (c22 h) (add 25 (c155 h) (add 10 (c315 h st hn) (add 1 (c192 h) (add 4 (c193 h) (add 0 (c191 hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c317 : Cut (flags t) 4 64 := propagate (add 41 (c264 h st hn) (add 13 (c306 h st hn) (add 27 (c312 h st hn) (add 20 (c30 h) (add 34 (c32 h) (add 19 (c156 h) (add 12 (c98 h) (add 18 (c43 h) (add 11 (c56 h) (add 33 (c233 h) (add 3 (c68 h st) (add 26 (c316 h st hn) (add 25 (c224 h) (add 17 (c155 h) (add 4 (c13 h) (add 5 (c61 h st) (add 0 (c223 h) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c318 : Cut (flags t) 17248161818 0 := propagate (add 13 (c306 h st hn) (add 5 (c222 h) (add 0 (c61 h st) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c319 : Cut (flags t) 0 134217792 := propagate (add 13 (c306 h st hn) (add 41 (c264 h st hn) (add 34 (c32 h) (add 20 (c30 h) (add 33 (c233 h) (add 11 (c56 h) (add 18 (c43 h) (add 9 (c41 h) (add 19 (c156 h) (add 12 (c98 h) (add 2 (c317 h st hn) (add 1 (c221 h) (add 26 (c294 h st hn) (add 17 (c1 h) (add 25 (c224 h) (add 3 (c220 h) (add 4 (c13 h) (add 0 (c318 h st hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c320 : Cut (flags t) 0 64 := propagate (add 27 (c312 h st hn) (add 0 (c319 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c321 : Cut (flags t) 17248026624 0 := propagate (add 6 (c320 h st hn) (add 13 (c306 h st hn) (add 4 (c55 h) (add 33 (c233 h) (add 11 (c56 h) (add 18 (c43 h) (add 25 (c224 h) (add 0 (c13 h) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c322 : Cut (flags t) 1048576 17213425680 := propagate (add 13 (c306 h st hn) (add 33 (c16 h) (add 18 (c100 h) (add 0 (c144 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c323 : Cut (flags t) 68419592 33554448 := propagate (add 41 (c264 h st hn) (add 13 (c306 h st hn) (add 6 (c320 h st hn) (add 34 (c321 h st hn) (add 11 (c322 h st hn) (add 27 (c38 h) (add 17 (c97 h) (add 19 (c8 h) (add 12 (c98 h) (add 5 (c65 h st) (add 0 (c99 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c324 : Cut (flags t) 68157448 33554448 := propagate (add 6 (c320 h st hn) (add 34 (c321 h st hn) (add 2 (c40 h) (add 18 (c323 h st hn) (add 33 (c17 h) (add 17 (c96 h) (add 5 (c143 h) (add 19 (c145 h) (add 0 (c107 h) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c325 : Cut (flags t) 102238248 0 := propagate (add 13 (c306 h st hn) (add 6 (c320 h st hn) (add 10 (c116 h) (add 12 (c57 h) (add 1 (c115 h) (add 0 (c114 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c326 : Cut (flags t) 102242312 25904416308 := propagate (add 6 (c320 h st hn) (add 13 (c306 h st hn) (add 41 (c264 h st hn) (add 1 (c117 hn) (add 0 (c118 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c327 : Cut (flags t) 68157448 393232 := propagate (add 6 (c320 h st hn) (add 13 (c306 h st hn) (add 25 (c324 h st hn) (add 33 (c53 h) (add 34 (c321 h st hn) (add 11 (c15 h) (add 10 (c116 h) (add 2 (c40 h) (add 9 (c41 h) (add 27 (c38 h) (add 19 (c1 h) (add 5 (c325 h st hn) (add 12 (c63 h st) (add 0 (c326 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c328 : Cut (flags t) 68157448 262160 := propagate (add 6 (c320 h st hn) (add 13 (c306 h st hn) (add 41 (c264 h st hn) (add 25 (c324 h st hn) (add 33 (c53 h) (add 34 (c321 h st hn) (add 11 (c15 h) (add 17 (c327 h st hn) (add 19 (c119 h) (add 12 (c102 h) (add 0 (c98 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c329 : Cut (flags t) 68157448 16 := propagate (add 41 (c264 h st hn) (add 13 (c306 h st hn) (add 6 (c320 h st hn) (add 34 (c321 h st hn) (add 2 (c40 h) (add 9 (c41 h) (add 27 (c38 h) (add 25 (c324 h st hn) (add 33 (c53 h) (add 18 (c328 h st hn) (add 17 (c111 h) (add 19 (c8 h) (add 12 (c98 h) (add 5 (c107 h) (add 10 (c109 h) (add 11 (c65 h st) (add 1 (c105 h) (add 0 (c104 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c330 : Cut (flags t) 24 0 := propagate (add 6 (c320 h st hn) (add 5 (c61 h st) (add 0 (c81 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c331 : Cut (flags t) 34869288 25971788310 := propagate (add 6 (c320 h st hn) (add 13 (c306 h st hn) (add 41 (c264 h st hn) (add 10 (c85 hn) (add 0 (c88 hn) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c332 : Cut (flags t) 34869288 25971786262 := propagate (add 6 (c320 h st hn) (add 13 (c306 h st hn) (add 41 (c264 h st hn) (add 11 (c331 h st hn) (add 10 (c116 h) (add 0 (c90 hn) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c333 : Cut (flags t) 34865192 0 := propagate (add 41 (c264 h st hn) (add 13 (c306 h st hn) (add 6 (c320 h st hn) (add 4 (c330 h st hn) (add 26 (c329 h st hn) (add 2 (c40 h) (add 9 (c41 h) (add 27 (c38 h) (add 33 (c144 h) (add 17 (c111 h) (add 19 (c8 h) (add 34 (c43 h) (add 12 (c98 h) (add 1 (c86 h) (add 0 (c332 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c334 : Cut (flags t) 1048576 67502080 := propagate (add 13 (c306 h st hn) (add 6 (c320 h st hn) (add 2 (c40 h) (add 9 (c41 h) (add 27 (c38 h) (add 19 (c91 h) (add 0 (c1 h) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c335 : Cut (flags t) 1179688 0 := propagate (add 41 (c264 h st hn) (add 6 (c320 h st hn) (add 4 (c330 h st hn) (add 26 (c329 h st hn) (add 19 (c84 h) (add 0 (c94 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c336 : Cut (flags t) 1048616 0 := propagate (add 13 (c306 h st hn) (add 4 (c330 h st hn) (add 26 (c329 h st hn) (add 27 (c38 h) (add 17 (c335 h st hn) (add 18 (c334 h st hn) (add 25 (c97 h) (add 0 (c333 h st hn) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c337 : Cut (flags t) 1048584 0 := propagate (add 41 (c264 h st hn) (add 13 (c306 h st hn) (add 6 (c320 h st hn) (add 27 (c38 h) (add 4 (c330 h st hn) (add 26 (c329 h st hn) (add 5 (c336 h st hn) (add 33 (c143 h) (add 12 (c21 h) (add 19 (c22 h) (add 34 (c156 h) (add 17 (c91 h) (add 18 (c8 h) (add 11 (c100 h) (add 25 (c17 h) (add 0 (c95 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c338 : Cut (flags t) 1048576 67108896 := propagate (add 6 (c320 h st hn) (add 41 (c264 h st hn) (add 13 (c306 h st hn) (add 3 (c337 h st hn) (add 2 (c40 h) (add 9 (c41 h) (add 27 (c38 h) (add 4 (c61 h st) (add 33 (c143 h) (add 12 (c21 h) (add 19 (c22 h) (add 34 (c156 h) (add 17 (c91 h) (add 18 (c8 h) (add 11 (c100 h) (add 10 (c82 h) (add 0 (c80 h st) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c339 : Cut (flags t) 35260448 25971398172 := propagate (add 6 (c320 h st hn) (add 13 (c306 h st hn) (add 41 (c264 h st hn) (add 1 (c92 hn) (add 0 (c93 hn) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c340 : Cut (flags t) 1048576 67371008 := propagate (add 41 (c264 h st hn) (add 6 (c320 h st hn) (add 13 (c306 h st hn) (add 5 (c338 h st hn) (add 3 (c337 h st hn) (add 2 (c40 h) (add 9 (c41 h) (add 27 (c38 h) (add 17 (c334 h st hn) (add 19 (c84 h) (add 10 (c82 h) (add 33 (c145 h) (add 34 (c156 h) (add 12 (c57 h) (add 25 (c79 h st) (add 11 (c100 h) (add 4 (c62 h st) (add 0 (c339 h st hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c341 : Cut (flags t) 34870304 25971788302 := propagate (add 6 (c320 h st hn) (add 13 (c306 h st hn) (add 41 (c264 h st hn) (add 4 (c87 hn) (add 0 (c89 hn) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c342 : Cut (flags t) 1048576 67108864 := propagate (add 41 (c264 h st hn) (add 13 (c306 h st hn) (add 6 (c320 h st hn) (add 3 (c337 h st hn) (add 2 (c40 h) (add 9 (c41 h) (add 27 (c38 h) (add 5 (c338 h st hn) (add 18 (c340 h st hn) (add 33 (c144 h) (add 10 (c78 h st) (add 19 (c8 h) (add 34 (c43 h) (add 17 (c82 h) (add 12 (c168 h) (add 11 (c83 h) (add 25 (c10 h) (add 1 (c86 h) (add 0 (c341 h st hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c343 : Cut (flags t) 101978144 25904680462 := propagate (add 6 (c320 h st hn) (add 13 (c306 h st hn) (add 41 (c264 h st hn) (add 4 (c106 hn) (add 0 (c108 hn) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c344 : Cut (flags t) 101978144 25904678414 := propagate (add 6 (c320 h st hn) (add 13 (c306 h st hn) (add 41 (c264 h st hn) (add 11 (c343 h st hn) (add 4 (c51 h) (add 0 (c110 hn) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c345 : Cut (flags t) 1310752 0 := propagate (add 41 (c264 h st hn) (add 13 (c306 h st hn) (add 6 (c320 h st hn) (add 26 (c342 h st hn) (add 34 (c321 h st hn) (add 3 (c337 h st hn) (add 2 (c40 h) (add 9 (c41 h) (add 27 (c38 h) (add 33 (c144 h) (add 19 (c8 h) (add 12 (c98 h) (add 10 (c109 h) (add 1 (c86 h) (add 25 (c71 h st) (add 17 (c111 h) (add 0 (c344 h st hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c346 : Cut (flags t) 1048608 131072 := propagate (add 41 (c264 h st hn) (add 13 (c306 h st hn) (add 6 (c320 h st hn) (add 26 (c342 h st hn) (add 34 (c321 h st hn) (add 18 (c345 h st hn) (add 11 (c100 h) (add 3 (c337 h st hn) (add 2 (c40 h) (add 9 (c41 h) (add 27 (c38 h) (add 19 (c1 h) (add 33 (c145 h) (add 12 (c57 h) (add 4 (c62 h st) (add 25 (c17 h) (add 10 (c116 h) (add 1 (c113 h) (add 0 (c112 hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c347 : Cut (flags t) 1048608 0 := propagate (add 41 (c264 h st hn) (add 13 (c306 h st hn) (add 6 (c320 h st hn) (add 26 (c342 h st hn) (add 34 (c321 h st hn) (add 3 (c337 h st hn) (add 2 (c40 h) (add 9 (c41 h) (add 27 (c38 h) (add 18 (c345 h st hn) (add 11 (c100 h) (add 17 (c346 h st hn) (add 19 (c119 h) (add 10 (c82 h) (add 25 (c96 h) (add 12 (c98 h) (add 33 (c53 h) (add 4 (c51 h) (add 1 (c86 h) (add 0 (c103 hn) (nil (flags t)))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c348 : Cut (flags t) 1048576 0 := propagate (add 3 (c337 h st hn) (add 26 (c342 h st hn) (add 34 (c321 h st hn) (add 5 (c347 h st hn) (add 4 (c61 h st) (add 33 (c143 h) (add 25 (c101 h) (add 11 (c322 h st hn) (add 18 (c17 h) (add 12 (c63 h st) (add 19 (c8 h) (add 0 (c65 h st) (nil (flags t)))))))))))))) (by decide +kernel)
include h st in
private theorem c349 : Cut (flags t) 262144 33555468 := propagate (add 9 (c71 h st) (add 0 (c69 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c350 : Cut (flags t) 67371008 40 := propagate (add 13 (c306 h st hn) (add 20 (c348 h st hn) (add 41 (c264 h st hn) (add 4 (c61 h st) (add 25 (c101 h) (add 33 (c143 h) (add 2 (c68 h st) (add 10 (c349 h st) (add 27 (c48 h) (add 12 (c109 h) (add 34 (c37 h) (add 19 (c20 h) (add 0 (c154 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c351 : Cut (flags t) 0 8623751184 := propagate (add 13 (c306 h st hn) (add 34 (c17 h) (add 11 (c13 h) (add 0 (c56 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c352 : Cut (flags t) 67108864 40 := propagate (add 4 (c61 h st) (add 33 (c143 h) (add 25 (c101 h) (add 18 (c350 h st hn) (add 0 (c351 h st hn) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c353 : Cut (flags t) 67108896 8623751168 := propagate (add 20 (c348 h st hn) (add 41 (c264 h st hn) (add 13 (c306 h st hn) (add 6 (c320 h st hn) (add 4 (c351 h st hn) (add 34 (c55 h) (add 27 (c37 h) (add 11 (c18 h) (add 12 (c58 h) (add 0 (c62 h st) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c354 : Cut (flags t) 67108864 33816584 := propagate (add 41 (c264 h st hn) (add 20 (c348 h st hn) (add 13 (c306 h st hn) (add 6 (c320 h st hn) (add 5 (c352 h st hn) (add 2 (c68 h st) (add 33 (c353 h st hn) (add 4 (c52 h) (add 34 (c233 h) (add 27 (c37 h) (add 11 (c14 h) (add 10 (c48 h) (add 9 (c69 h st) (add 19 (c4 h) (add 17 (c2 h) (add 0 (c147 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c355 : Cut (flags t) 100663296 0 := propagate (add 41 (c264 h st hn) (add 20 (c348 h st hn) (add 27 (c12 h) (add 34 (c224 h) (add 0 (c37 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c356 : Cut (flags t) 67108864 8 := propagate (add 20 (c348 h st hn) (add 41 (c264 h st hn) (add 13 (c306 h st hn) (add 6 (c320 h st hn) (add 25 (c355 h st hn) (add 2 (c68 h st) (add 5 (c352 h st hn) (add 18 (c354 h st hn) (add 10 (c349 h st) (add 9 (c0 h) (add 27 (c48 h) (add 12 (c109 h) (add 34 (c37 h) (add 4 (c55 h) (add 33 (c233 h) (add 11 (c56 h) (add 17 (c148 h) (add 19 (c154 h) (add 1 (c151 h) (add 0 (c196 hn) (nil (flags t)))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c357 : Cut (flags t) 17247372328 8758237716 := propagate (add 6 (c320 h st hn) (add 13 (c306 h st hn) (add 41 (c264 h st hn) (add 20 (c348 h st hn) (add 1 (c197 hn) (add 0 (c198 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c358 : Cut (flags t) 67109920 4 := propagate (add 6 (c320 h st hn) (add 41 (c264 h st hn) (add 20 (c348 h st hn) (add 13 (c306 h st hn) (add 3 (c356 h st hn) (add 27 (c47 h) (add 34 (c37 h) (add 25 (c355 h st hn) (add 4 (c330 h st hn) (add 33 (c233 h) (add 18 (c351 h st hn) (add 19 (c154 h) (add 17 (c148 h) (add 11 (c56 h) (add 9 (c0 h) (add 12 (c45 h) (add 0 (c357 h st hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c359 : Cut (flags t) 67108896 4612 := propagate (add 20 (c348 h st hn) (add 41 (c264 h st hn) (add 13 (c306 h st hn) (add 6 (c320 h st hn) (add 10 (c358 h st hn) (add 3 (c356 h st hn) (add 27 (c47 h) (add 34 (c37 h) (add 25 (c355 h st hn) (add 4 (c330 h st hn) (add 33 (c233 h) (add 18 (c351 h st hn) (add 19 (c154 h) (add 17 (c148 h) (add 11 (c56 h) (add 1 (c114 h) (add 0 (c194 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c360 : Cut (flags t) 67108896 516 := propagate (add 20 (c348 h st hn) (add 41 (c264 h st hn) (add 13 (c306 h st hn) (add 6 (c320 h st hn) (add 10 (c358 h st hn) (add 3 (c356 h st hn) (add 27 (c47 h) (add 34 (c37 h) (add 25 (c355 h st hn) (add 4 (c330 h st hn) (add 33 (c233 h) (add 18 (c351 h st hn) (add 19 (c154 h) (add 17 (c148 h) (add 11 (c56 h) (add 12 (c359 h st hn) (add 1 (c86 h) (add 0 (c202 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c361 : Cut (flags t) 67108896 4 := propagate (add 41 (c264 h st hn) (add 20 (c348 h st hn) (add 13 (c306 h st hn) (add 6 (c320 h st hn) (add 25 (c355 h st hn) (add 3 (c356 h st hn) (add 27 (c47 h) (add 34 (c37 h) (add 4 (c330 h st hn) (add 33 (c233 h) (add 18 (c351 h st hn) (add 17 (c148 h) (add 10 (c358 h st hn) (add 9 (c360 h st hn) (add 12 (c203 h) (add 1 (c195 h) (add 0 (c114 h) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c362 : Cut (flags t) 67108896 0 := propagate (add 41 (c264 h st hn) (add 20 (c348 h st hn) (add 13 (c306 h st hn) (add 6 (c320 h st hn) (add 25 (c355 h st hn) (add 3 (c356 h st hn) (add 27 (c47 h) (add 34 (c37 h) (add 4 (c330 h st hn) (add 33 (c233 h) (add 18 (c351 h st hn) (add 17 (c148 h) (add 2 (c361 h st hn) (add 9 (c39 h) (add 10 (c73 h st) (add 0 (c199 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c363 : Cut (flags t) 17247375368 8758234676 := propagate (add 6 (c320 h st hn) (add 13 (c306 h st hn) (add 41 (c264 h st hn) (add 20 (c348 h st hn) (add 1 (c200 hn) (add 0 (c201 hn) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c364 : Cut (flags t) 67108864 0 := propagate (add 20 (c348 h st hn) (add 41 (c264 h st hn) (add 13 (c306 h st hn) (add 6 (c320 h st hn) (add 25 (c355 h st hn) (add 3 (c356 h st hn) (add 27 (c47 h) (add 4 (c330 h st hn) (add 34 (c37 h) (add 33 (c233 h) (add 11 (c56 h) (add 18 (c351 h st hn) (add 17 (c148 h) (add 19 (c154 h) (add 5 (c362 h st hn) (add 12 (c66 h st) (add 10 (c109 h) (add 9 (c203 h) (add 2 (c73 h st) (add 0 (c363 h st hn) (nil (flags t)))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c365 : Cut (flags t) 17180266536 8758234134 := propagate (add 6 (c320 h st hn) (add 13 (c306 h st hn) (add 41 (c264 h st hn) (add 26 (c364 h st hn) (add 20 (c348 h st hn) (add 9 (c149 hn) (add 0 (c150 hn) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c366 : Cut (flags t) 17180266536 8758233110 := propagate (add 6 (c320 h st hn) (add 13 (c306 h st hn) (add 41 (c264 h st hn) (add 26 (c364 h st hn) (add 20 (c348 h st hn) (add 10 (c365 h st hn) (add 9 (c0 h) (add 0 (c152 hn) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c367 : Cut (flags t) 17180266536 8758233106 := propagate (add 6 (c320 h st hn) (add 13 (c306 h st hn) (add 2 (c366 h st hn) (add 9 (c39 h) (add 10 (c73 h st) (add 0 (c153 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c368 : Cut (flags t) 17180131336 0 := propagate (add 41 (c264 h st hn) (add 26 (c364 h st hn) (add 13 (c306 h st hn) (add 6 (c320 h st hn) (add 33 (c233 h) (add 19 (c154 h) (add 5 (c22 h) (add 12 (c23 h) (add 1 (c86 h) (add 25 (c159 h) (add 11 (c56 h) (add 4 (c55 h) (add 27 (c47 h) (add 17 (c148 h) (add 0 (c367 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c369 : Cut (flags t) 17180131328 0 := propagate (add 41 (c264 h st hn) (add 13 (c306 h st hn) (add 6 (c320 h st hn) (add 26 (c364 h st hn) (add 20 (c348 h st hn) (add 33 (c233 h) (add 19 (c154 h) (add 12 (c23 h) (add 5 (c22 h) (add 25 (c159 h) (add 1 (c86 h) (add 3 (c368 h st hn) (add 2 (c68 h st) (add 17 (c253 h st) (add 10 (c151 h) (add 0 (c349 h st) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c370 : Cut (flags t) 17213558816 8724418078 := propagate (add 20 (c348 h st hn) (add 6 (c320 h st hn) (add 13 (c306 h st hn) (add 41 (c264 h st hn) (add 26 (c364 h st hn) (add 19 (c174 hn) (add 0 (c4 h) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c371 : Cut (flags t) 17179873312 8 := propagate (add 20 (c348 h st hn) (add 13 (c306 h st hn) (add 6 (c320 h st hn) (add 2 (c68 h st) (add 18 (c369 h st hn) (add 33 (c233 h) (add 4 (c55 h) (add 25 (c351 h st hn) (add 17 (c160 h) (add 27 (c49 h) (add 11 (c56 h) (add 1 (c86 h) (add 10 (c151 h) (add 9 (c69 h st) (add 0 (c370 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c372 : Cut (flags t) 17179869216 8 := propagate (add 20 (c348 h st hn) (add 26 (c364 h st hn) (add 41 (c264 h st hn) (add 13 (c306 h st hn) (add 6 (c320 h st hn) (add 2 (c68 h st) (add 18 (c369 h st hn) (add 33 (c233 h) (add 4 (c55 h) (add 25 (c351 h st hn) (add 17 (c160 h) (add 27 (c49 h) (add 11 (c56 h) (add 12 (c371 h st hn) (add 10 (c168 h) (add 19 (c23 h) (add 9 (c69 h st) (add 1 (c162 h) (add 0 (c161 hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c373 : Cut (flags t) 17179869184 10 := propagate (add 20 (c348 h st hn) (add 26 (c364 h st hn) (add 41 (c264 h st hn) (add 6 (c320 h st hn) (add 13 (c306 h st hn) (add 33 (c233 h) (add 5 (c372 h st hn) (add 19 (c22 h) (add 12 (c21 h) (add 2 (c68 h st) (add 18 (c369 h st hn) (add 4 (c55 h) (add 25 (c351 h st hn) (add 17 (c160 h) (add 27 (c49 h) (add 11 (c56 h) (add 10 (c151 h) (add 9 (c69 h st) (add 0 (c169 hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c374 : Cut (flags t) 17179869184 8 := propagate (add 26 (c364 h st hn) (add 41 (c264 h st hn) (add 13 (c306 h st hn) (add 20 (c348 h st hn) (add 6 (c320 h st hn) (add 18 (c369 h st hn) (add 33 (c233 h) (add 4 (c55 h) (add 25 (c351 h st hn) (add 17 (c160 h) (add 27 (c49 h) (add 2 (c68 h st) (add 5 (c372 h st hn) (add 12 (c21 h) (add 19 (c22 h) (add 1 (c373 h st hn) (add 10 (c177 h) (add 9 (c69 h st) (add 0 (c162 h) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c375 : Cut (flags t) 17179869186 32 := propagate (add 20 (c348 h st hn) (add 26 (c364 h st hn) (add 41 (c264 h st hn) (add 13 (c306 h st hn) (add 6 (c320 h st hn) (add 33 (c233 h) (add 4 (c55 h) (add 18 (c369 h st hn) (add 25 (c351 h st hn) (add 17 (c160 h) (add 3 (c374 h st hn) (add 12 (c21 h) (add 19 (c22 h) (add 9 (c176 h) (add 10 (c46 h) (add 27 (c49 h) (add 11 (c56 h) (add 2 (c173 h) (add 0 (c171 hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c376 : Cut (flags t) 17214083080 8724418098 := propagate (add 6 (c320 h st hn) (add 13 (c306 h st hn) (add 41 (c264 h st hn) (add 26 (c364 h st hn) (add 20 (c348 h st hn) (add 2 (c170 hn) (add 0 (c172 hn) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c377 : Cut (flags t) 17179869184 32 := propagate (add 20 (c348 h st hn) (add 26 (c364 h st hn) (add 41 (c264 h st hn) (add 13 (c306 h st hn) (add 6 (c320 h st hn) (add 33 (c233 h) (add 4 (c55 h) (add 18 (c369 h st hn) (add 25 (c351 h st hn) (add 3 (c374 h st hn) (add 10 (c46 h) (add 17 (c160 h) (add 27 (c49 h) (add 11 (c56 h) (add 12 (c21 h) (add 19 (c22 h) (add 9 (c176 h) (add 1 (c375 h st hn) (add 0 (c376 h st hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c378 : Cut (flags t) 17214083112 8724418066 := propagate (add 6 (c320 h st hn) (add 13 (c306 h st hn) (add 41 (c264 h st hn) (add 26 (c364 h st hn) (add 20 (c348 h st hn) (add 2 (c175 hn) (add 0 (c165 h) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c379 : Cut (flags t) 17213558824 8724418066 := propagate (add 41 (c264 h st hn) (add 6 (c320 h st hn) (add 26 (c364 h st hn) (add 20 (c348 h st hn) (add 19 (c378 h st hn) (add 2 (c4 h) (add 0 (c157 h) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c380 : Cut (flags t) 17213558824 8724417554 := propagate (add 6 (c320 h st hn) (add 13 (c306 h st hn) (add 41 (c264 h st hn) (add 26 (c364 h st hn) (add 20 (c348 h st hn) (add 9 (c379 h st hn) (add 2 (c70 h st) (add 19 (c176 h) (add 0 (c158 hn) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c381 : Cut (flags t) 17179873280 0 := propagate (add 20 (c348 h st hn) (add 13 (c306 h st hn) (add 6 (c320 h st hn) (add 5 (c377 h st hn) (add 33 (c233 h) (add 4 (c55 h) (add 18 (c369 h st hn) (add 25 (c351 h st hn) (add 3 (c374 h st hn) (add 10 (c46 h) (add 17 (c160 h) (add 27 (c49 h) (add 11 (c56 h) (add 1 (c86 h) (add 0 (c380 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c382 : Cut (flags t) 17214079016 8724421654 := propagate (add 6 (c320 h st hn) (add 13 (c306 h st hn) (add 41 (c264 h st hn) (add 26 (c364 h st hn) (add 20 (c348 h st hn) (add 9 (c163 hn) (add 0 (c166 hn) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c383 : Cut (flags t) 17214079018 8724421652 := propagate (add 6 (c320 h st hn) (add 13 (c306 h st hn) (add 41 (c264 h st hn) (add 26 (c364 h st hn) (add 20 (c348 h st hn) (add 9 (c164 hn) (add 0 (c167 h) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c384 : Cut (flags t) 17214079016 8724421652 := propagate (add 1 (c382 h st hn) (add 0 (c383 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c385 : Cut (flags t) 17179869184 0 := propagate (add 20 (c348 h st hn) (add 13 (c306 h st hn) (add 6 (c320 h st hn) (add 26 (c364 h st hn) (add 41 (c264 h st hn) (add 4 (c55 h) (add 33 (c233 h) (add 11 (c56 h) (add 18 (c369 h st hn) (add 25 (c351 h st hn) (add 27 (c49 h) (add 17 (c160 h) (add 3 (c374 h st hn) (add 10 (c46 h) (add 5 (c377 h st hn) (add 12 (c381 h st hn) (add 19 (c23 h) (add 2 (c165 h) (add 0 (c384 h st hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c386 : Cut (flags t) 0 134217728 := propagate (add 34 (c385 h st hn) (add 41 (c264 h st hn) (add 20 (c348 h st hn) (add 0 (c37 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c387 : Cut (flags t) 8 0 := propagate (add 27 (c386 h st hn) (add 6 (c320 h st hn) (add 0 (c47 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c388 : Cut (flags t) 1024 0 := propagate (add 27 (c386 h st hn) (add 13 (c306 h st hn) (add 0 (c48 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c389 : Cut (flags t) 0 4096 := propagate (add 27 (c386 h st hn) (add 41 (c264 h st hn) (add 13 (c306 h st hn) (add 26 (c364 h st hn) (add 0 (c124 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c390 : Cut (flags t) 4 0 := propagate (add 3 (c387 h st hn) (add 0 (c68 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c391 : Cut (flags t) 512 0 := propagate (add 10 (c388 h st hn) (add 2 (c390 h st hn) (add 3 (c387 h st hn) (add 0 (c69 h st) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c392 : Cut (flags t) 131104 16 := propagate (add 2 (c390 h st hn) (add 3 (c387 h st hn) (add 9 (c391 h st hn) (add 20 (c348 h st hn) (add 26 (c364 h st hn) (add 34 (c385 h st hn) (add 41 (c264 h st hn) (add 27 (c386 h st hn) (add 10 (c388 h st hn) (add 13 (c306 h st hn) (add 12 (c389 h st hn) (add 6 (c320 h st hn) (add 19 (c225 h) (add 25 (c74 h st) (add 33 (c146 h) (add 18 (c76 h st) (add 1 (c86 h) (add 11 (c15 h) (add 0 (c128 hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c393 : Cut (flags t) 131104 0 := propagate (add 2 (c390 h st hn) (add 3 (c387 h st hn) (add 9 (c391 h st hn) (add 10 (c388 h st hn) (add 20 (c348 h st hn) (add 26 (c364 h st hn) (add 34 (c385 h st hn) (add 41 (c264 h st hn) (add 27 (c386 h st hn) (add 12 (c389 h st hn) (add 13 (c306 h st hn) (add 6 (c320 h st hn) (add 1 (c86 h) (add 19 (c225 h) (add 25 (c74 h st) (add 18 (c76 h st) (add 33 (c146 h) (add 4 (c392 h st hn) (add 11 (c54 h) (add 0 (c125 hn) (nil (flags t)))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c394 : Cut (flags t) 0 131072 := propagate (add 20 (c348 h st hn) (add 26 (c364 h st hn) (add 10 (c388 h st hn) (add 9 (c391 h st hn) (add 3 (c387 h st hn) (add 2 (c390 h st hn) (add 18 (c2 h) (add 19 (c3 h) (add 0 (c76 h st) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c395 : Cut (flags t) 0 524288 := propagate (add 17 (c394 h st hn) (add 41 (c264 h st hn) (add 27 (c386 h st hn) (add 26 (c364 h st hn) (add 0 (c225 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c396 : Cut (flags t) 32 0 := propagate (add 17 (c394 h st hn) (add 0 (c393 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c397 : Cut (flags t) 0 33554432 := propagate (add 19 (c395 h st hn) (add 2 (c390 h st hn) (add 3 (c387 h st hn) (add 26 (c364 h st hn) (add 9 (c391 h st hn) (add 10 (c388 h st hn) (add 0 (c74 h st) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c398 : Cut (flags t) 262144 0 := propagate (add 19 (c395 h st hn) (add 2 (c390 h st hn) (add 3 (c387 h st hn) (add 9 (c391 h st hn) (add 10 (c388 h st hn) (add 26 (c364 h st hn) (add 0 (c76 h st) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c399 : Cut (flags t) 16 0 := propagate (add 5 (c396 h st hn) (add 0 (c61 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c400 : Cut (flags t) 8589934592 0 := propagate (add 5 (c396 h st hn) (add 4 (c399 h st hn) (add 0 (c143 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c401 : Cut (flags t) 0 2048 := propagate (add 4 (c399 h st hn) (add 34 (c385 h st hn) (add 18 (c398 h st hn) (add 33 (c400 h st hn) (add 0 (c15 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c402 : Cut (flags t) 2 0 := propagate (add 11 (c401 h st hn) (add 6 (c320 h st hn) (add 12 (c389 h st hn) (add 13 (c306 h st hn) (add 25 (c397 h st hn) (add 19 (c395 h st hn) (add 17 (c394 h st hn) (add 27 (c386 h st hn) (add 0 (c127 h) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c403 : Cut (flags t) 0 0 := propagate (add 11 (c401 h st hn) (add 1 (c402 h st hn) (add 6 (c320 h st hn) (add 13 (c306 h st hn) (add 18 (c398 h st hn) (add 12 (c389 h st hn) (add 25 (c397 h st hn) (add 27 (c386 h st hn) (add 41 (c264 h st hn) (add 34 (c385 h st hn) (add 17 (c394 h st hn) (add 26 (c364 h st hn) (add 20 (c348 h st hn) (add 19 (c395 h st hn) (add 33 (c400 h st hn) (add 10 (c388 h st hn) (add 9 (c391 h st hn) (add 5 (c396 h st hn) (add 4 (c399 h st hn) (add 3 (c387 h st hn) (add 2 (c390 h st hn) (add 0 (c126 hn) (nil (flags t)))))))))))))))))))))))) (by decide +kernel)
include h st in
theorem cover : Canon 3 t := by
  by_contra hn
  exact c403 (t := t) h st hn (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Orbit.K3
