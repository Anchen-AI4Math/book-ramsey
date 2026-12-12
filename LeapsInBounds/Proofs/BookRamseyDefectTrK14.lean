module
public import LeapsInBounds.Proofs.BookRamseyDefectTrTable
public import LeapsInBounds.Proofs.BookRamseyDefectTrLex
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Orbit.K14
open LeapsInBounds.Proofs.IncidenceCuts
open Model
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {t : Block} (h : Limited 14 t) (st : Stable 14 t) (hn : ¬ Canon 14 t)
include h in
private theorem c0 : Cut (flags t) 0 126 := h.rowCut 0 (by decide +kernel)
include h in
private theorem c1 : Cut (flags t) 84 0 := h.colCut 0 0 (by decide +kernel)
include h in
private theorem c2 : Cut (flags t) 0 15874 := h.rowCut 1 (by decide +kernel)
include h in
private theorem c3 : Cut (flags t) 12800 0 := h.colCut 1 1 (by decide +kernel)
include h in
private theorem c4 : Cut (flags t) 0 918020 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c5 : Cut (flags t) 0 1442308 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c6 : Cut (flags t) 0 1704452 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c7 : Cut (flags t) 0 1835524 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c8 : Cut (flags t) 0 1966084 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c9 : Cut (flags t) 1310724 0 := h.colCut 2 0 (by decide +kernel)
include h in
private theorem c10 : Cut (flags t) 1573376 0 := h.colCut 2 1 (by decide +kernel)
include h in
private theorem c11 : Cut (flags t) 234881024 0 := h.colCut 3 2 (by decide +kernel)
include h in
private theorem c12 : Cut (flags t) 0 8623753232 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c13 : Cut (flags t) 0 17213687824 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c14 : Cut (flags t) 0 25770067984 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c15 : Cut (flags t) 0 25803360272 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c16 : Cut (flags t) 0 25803620368 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c17 : Cut (flags t) 0 25803622400 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c18 : Cut (flags t) 17180131344 0 := h.colCut 4 0 (by decide +kernel)
include h in
private theorem c19 : Cut (flags t) 25803358208 0 := h.colCut 4 2 (by decide +kernel)
include h in
private theorem c20 : Cut (flags t) 0 8657571872 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c21 : Cut (flags t) 0 2199090892832 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c22 : Cut (flags t) 0 2207613718560 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c23 : Cut (flags t) 0 2207680303136 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c24 : Cut (flags t) 0 2207680827392 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c25 : Cut (flags t) 2199023783936 0 := h.colCut 5 1 (by decide +kernel)
include h in
private theorem c26 : Cut (flags t) 2207680299008 0 := h.colCut 5 2 (by decide +kernel)
include h in
private theorem c27 : Cut (flags t) 0 135274560 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c28 : Cut (flags t) 0 17180926016 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c29 : Cut (flags t) 0 2199024312384 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c30 : Cut (flags t) 0 17314095168 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c31 : Cut (flags t) 0 2199157481536 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c32 : Cut (flags t) 0 2216203132992 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c33 : Cut (flags t) 0 17315135552 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c34 : Cut (flags t) 0 2199158521920 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c35 : Cut (flags t) 0 2216204173376 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c36 : Cut (flags t) 0 2216337342528 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c37 : Cut (flags t) 0 17315143680 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c38 : Cut (flags t) 0 2199158530048 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c39 : Cut (flags t) 0 2216204181504 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c40 : Cut (flags t) 0 2216337350656 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c41 : Cut (flags t) 0 2216338391040 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c42 : Cut (flags t) 17180917824 0 := h.colCut 6 0 (by decide +kernel)
include h in
private theorem c43 : Cut (flags t) 2199024312320 0 := h.colCut 6 1 (by decide +kernel)
include h in
private theorem c44 : Cut (flags t) 2216337342464 0 := h.colCut 6 2 (by decide +kernel)
include h in
private theorem c45 : Cut (flags t) 100664378 0 := h.pairCut 0 3 (by decide +kernel)
include h in
private theorem c46 : Cut (flags t) 8589936690 0 := h.pairCut 0 4 (by decide +kernel)
include h in
private theorem c47 : Cut (flags t) 135266380 0 := h.pairCut 0 6 (by decide +kernel)
include h in
private theorem c48 : Cut (flags t) 396800 0 := h.pairCut 1 2 (by decide +kernel)
include h in
private theorem c49 : Cut (flags t) 33689098 0 := h.pairCut 1 3 (by decide +kernel)
include h in
private theorem c50 : Cut (flags t) 167783434 0 := h.pairCut 1 3 (by decide +kernel)
include h in
private theorem c51 : Cut (flags t) 2199090898466 0 := h.pairCut 1 5 (by decide +kernel)
include h in
private theorem c52 : Cut (flags t) 17214605844 0 := h.pairCut 2 4 (by decide +kernel)
include h in
private theorem c53 : Cut (flags t) 17180140100 0 := h.pairCut 2 6 (by decide +kernel)
include h in
private theorem c54 : Cut (flags t) 2199023788612 0 := h.pairCut 2 6 (by decide +kernel)
include h in
private theorem c55 : Cut (flags t) 1048644 0 := h.pairCut 2 6 (by decide +kernel)
include h in
private theorem c56 : Cut (flags t) 1057280 0 := h.pairCut 2 6 (by decide +kernel)
include h in
private theorem c57 : Cut (flags t) 135397376 0 := h.pairCut 2 6 (by decide +kernel)
include h in
private theorem c58 : Cut (flags t) 17181179904 0 := h.pairCut 2 6 (by decide +kernel)
include h in
private theorem c59 : Cut (flags t) 2199024828416 0 := h.pairCut 2 6 (by decide +kernel)
include h in
private theorem c60 : Cut (flags t) 25971133464 0 := h.pairCut 3 4 (by decide +kernel)
include h in
private theorem c61 : Cut (flags t) 25971526656 0 := h.pairCut 3 4 (by decide +kernel)
include h in
private theorem c62 : Cut (flags t) 33557528 0 := h.pairCut 3 4 (by decide +kernel)
include h in
private theorem c63 : Cut (flags t) 33950720 0 := h.pairCut 3 4 (by decide +kernel)
include h in
private theorem c64 : Cut (flags t) 8690600960 0 := h.pairCut 3 4 (by decide +kernel)
include h in
private theorem c65 : Cut (flags t) 67114024 0 := h.pairCut 3 5 (by decide +kernel)
include h in
private theorem c66 : Cut (flags t) 2216303797320 0 := h.pairCut 3 6 (by decide +kernel)
include h in
private theorem c67 : Cut (flags t) 134227016 0 := h.pairCut 3 6 (by decide +kernel)
include h in
private theorem c68 : Cut (flags t) 2216303794224 0 := h.pairCut 4 5 (by decide +kernel)
include h in
private theorem c69 : Cut (flags t) 8589940784 0 := h.pairCut 4 5 (by decide +kernel)
include h in
private theorem c70 : Cut (flags t) 1321040 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c71 : Cut (flags t) 167782480 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c72 : Cut (flags t) 2207613200464 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c73 : Cut (flags t) 169082960 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c74 : Cut (flags t) 2207780962384 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c75 : Cut (flags t) 169093120 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c76 : Cut (flags t) 17179869264 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c77 : Cut (flags t) 17179879424 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c78 : Cut (flags t) 17347641344 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c79 : Cut (flags t) 2224793059328 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c80 : Cut (flags t) 201338976 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c81 : Cut (flags t) 25769816160 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c82 : Cut (flags t) 25971130464 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c83 : Cut (flags t) 25971142656 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c84 : Cut (flags t) 2199023255648 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c85 : Cut (flags t) 2199023267840 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c86 : Cut (flags t) 2199224582144 0 := h.pairCut 5 6 (by decide +kernel)
include h st in
private theorem c87 : Cut (flags t) 2 8 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c88 : Cut (flags t) 4 24 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c89 : Cut (flags t) 512 33554462 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c90 : Cut (flags t) 522 33554452 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c91 : Cut (flags t) 532 33554442 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c92 : Cut (flags t) 2058 33685524 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c93 : Cut (flags t) 2048 33685534 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c94 : Cut (flags t) 2560 131102 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c95 : Cut (flags t) 2570 131092 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c96 : Cut (flags t) 2580 131082 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c97 : Cut (flags t) 6144 100663326 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c98 : Cut (flags t) 6154 100663316 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c99 : Cut (flags t) 4608 67239966 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c100 : Cut (flags t) 4618 67239956 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c101 : Cut (flags t) 4096 100794398 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c102 : Cut (flags t) 6656 67108894 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c103 : Cut (flags t) 10240 234881054 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c104 : Cut (flags t) 14336 167772190 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c105 : Cut (flags t) 12288 167903262 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c106 : Cut (flags t) 8714 201457684 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c107 : Cut (flags t) 665600 8690597918 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c108 : Cut (flags t) 666112 8657043486 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c109 : Cut (flags t) 532992 8657176606 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c110 : Cut (flags t) 536576 8623622174 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c111 : Cut (flags t) 657418 8824815636 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c112 : Cut (flags t) 657930 8791261204 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c113 : Cut (flags t) 1185802 25937575956 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c114 : Cut (flags t) 4 512 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c115 : Cut (flags t) 8 1536 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c116 : Cut (flags t) 12 1024 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c117 : Cut (flags t) 24 4608 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c118 : Cut (flags t) 16 5632 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c119 : Cut (flags t) 28 4096 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c120 : Cut (flags t) 20 5120 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c121 : Cut (flags t) 56 2560 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c122 : Cut (flags t) 48 3584 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c123 : Cut (flags t) 32 7680 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c124 : Cut (flags t) 40 6656 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c125 : Cut (flags t) 44 6144 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c126 : Cut (flags t) 88 10752 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c127 : Cut (flags t) 96 13824 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c128 : Cut (flags t) 72 14848 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c129 : Cut (flags t) 273512 528916 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c130 : Cut (flags t) 272480 529948 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c131 : Cut (flags t) 270400 532028 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c132 : Cut (flags t) 271432 530996 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c133 : Cut (flags t) 271948 530480 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c134 : Cut (flags t) 265256 537172 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c135 : Cut (flags t) 269368 533060 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c136 : Cut (flags t) 34351200 67114524 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c137 : Cut (flags t) 33564768 67900956 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c138 : Cut (flags t) 33565800 67899924 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c139 : Cut (flags t) 34349120 67116604 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c140 : Cut (flags t) 33557544 67908180 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c141 : Cut (flags t) 33560624 67905100 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c142 : Cut (flags t) 17179872812 2199124717648 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c143 : Cut (flags t) 17179874844 2199124715616 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c144 : Cut (flags t) 2 1024 := symCut h.toModel st (![3,1,5,0,4,2,6]) (![2,1,0]) (by decide +kernel)
include h st in
private theorem c145 : Cut (flags t) 16 100664320 := symCut h.toModel st (![3,1,5,0,4,2,6]) (![2,1,0]) (by decide +kernel)
include h st in
private theorem c146 : Cut (flags t) 18 100663296 := symCut h.toModel st (![3,1,5,0,4,2,6]) (![2,1,0]) (by decide +kernel)
include h st in
private theorem c147 : Cut (flags t) 32 100795392 := symCut h.toModel st (![3,1,5,0,4,2,6]) (![2,1,0]) (by decide +kernel)
include h st in
private theorem c148 : Cut (flags t) 48 67240960 := symCut h.toModel st (![3,1,5,0,4,2,6]) (![2,1,0]) (by decide +kernel)
include h st in
private theorem c149 : Cut (flags t) 50 67239936 := symCut h.toModel st (![3,1,5,0,4,2,6]) (![2,1,0]) (by decide +kernel)
include h st in
private theorem c150 : Cut (flags t) 560 201331712 := symCut h.toModel st (![3,1,5,0,4,2,6]) (![2,1,0]) (by decide +kernel)
include h st in
private theorem c151 : Cut (flags t) 562 201330688 := symCut h.toModel st (![3,1,5,0,4,2,6]) (![2,1,0]) (by decide +kernel)
include h st in
private theorem c152 : Cut (flags t) 8 5122 := symCut h.toModel st (![1,3,5,0,2,4,6]) (![1,2,0]) (by decide +kernel)
include h st in
private theorem c153 : Cut (flags t) 48 7170 := symCut h.toModel st (![1,3,5,0,2,4,6]) (![1,2,0]) (by decide +kernel)
include h st in
private theorem c154 : Cut (flags t) 112 13314 := symCut h.toModel st (![1,3,5,0,2,4,6]) (![1,2,0]) (by decide +kernel)
include h st in
private theorem c155 : Cut (flags t) 592 67116034 := symCut h.toModel st (![1,3,5,0,2,4,6]) (![1,2,0]) (by decide +kernel)
include h st in
private theorem c156 : Cut (flags t) 2144 67245578 := symCut h.toModel st (![1,3,5,0,2,4,6]) (![1,2,0]) (by decide +kernel)
include h st in
private theorem c157 : Cut (flags t) 2672 136202 := symCut h.toModel st (![1,3,5,0,2,4,6]) (![1,2,0]) (by decide +kernel)
include h st in
private theorem c158 : Cut (flags t) 3642 143360 := symCut h.toModel st (![1,3,5,0,2,4,6]) (![1,2,0]) (by decide +kernel)
include h st in
private theorem c159 : Cut (flags t) 48 33686536 := symCut h.toModel st (![3,0,4,1,5,2,6]) (![2,0,1]) (by decide +kernel)
include h st in
private theorem c160 : Cut (flags t) 666224 8623752206 := symCut h.toModel st (![3,0,4,1,5,2,6]) (![2,0,1]) (by decide +kernel)
include h in
private theorem c161 : Cut (flags t) 80 167772168 := h.momentCut {0,4,6} {0} (1) (by decide +kernel)
include h in
private theorem c162 : Cut (flags t) 1195128 0 := h.totalCut (by decide +kernel)
include h in
private theorem c163 : Cut (flags t) 1310720 2207613714432 := h.momentCut {2,4,6} {0} (1) (by decide +kernel)
include h in
private theorem c164 : Cut (flags t) 1585152 0 := h.momentCut {1,2,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c165 : Cut (flags t) 1572864 201457664 := h.momentCut {2,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c166 : Cut (flags t) 1977448 0 := h.totalCut (by decide +kernel)
include h in
private theorem c167 : Cut (flags t) 12288 25769805824 := h.momentCut {1,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c168 : Cut (flags t) 12288 201327616 := h.momentCut {1,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c169 : Cut (flags t) 33557504 26 := h.momentCut {1,3,4} {2} (1) (by decide +kernel)
include h in
private theorem c170 : Cut (flags t) 34749544 0 := h.totalCut (by decide +kernel)
include h in
private theorem c171 : Cut (flags t) 34749552 0 := h.totalCut (by decide +kernel)
include h in
private theorem c172 : Cut (flags t) 1572864 25770065920 := h.momentCut {2,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c173 : Cut (flags t) 34996224 0 := h.momentCut {2,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c174 : Cut (flags t) 1310720 167903232 := h.momentCut {2,4,6} {0} (1) (by decide +kernel)
include h in
private theorem c175 : Cut (flags t) 68812800 0 := h.momentCut {2,3,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c176 : Cut (flags t) 1056768 17180133376 := h.momentCut {1,2,6} {1} (1) (by decide +kernel)
include hn in
private theorem c177 : Cut (flags t) 101853280 2224928069150 := reject hn (by decide +kernel)
include h in
private theorem c178 : Cut (flags t) 101854312 0 := h.totalCut (by decide +kernel)
include h in
private theorem c179 : Cut (flags t) 101854320 0 := h.totalCut (by decide +kernel)
include h in
private theorem c180 : Cut (flags t) 100663296 56 := h.momentCut {3,4,5} {2} (1) (by decide +kernel)
include h in
private theorem c181 : Cut (flags t) 80 2207613190176 := h.momentCut {0,4,6} {0} (1) (by decide +kernel)
include hn in
private theorem c182 : Cut (flags t) 101857376 2224928065054 := reject hn (by decide +kernel)
include h in
private theorem c183 : Cut (flags t) 101857392 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c184 : Cut (flags t) 102507592 2224927414838 := reject hn (by decide +kernel)
include h in
private theorem c185 : Cut (flags t) 1048640 134348808 := h.momentCut {0,2,6} {0} (1) (by decide +kernel)
include h in
private theorem c186 : Cut (flags t) 102509640 0 := h.totalCut (by decide +kernel)
include h in
private theorem c187 : Cut (flags t) 134228992 2207680303104 := h.momentCut {1,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c188 : Cut (flags t) 262160 33685512 := h.momentCut {0,2,4} {0} (1) (by decide +kernel)
include h in
private theorem c189 : Cut (flags t) 262160 2562 := h.momentCut {0,2,4} {0} (1) (by decide +kernel)
include hn in
private theorem c190 : Cut (flags t) 135274096 2224894648334 := reject hn (by decide +kernel)
include h in
private theorem c191 : Cut (flags t) 528384 38 := h.momentCut {1,2,5} {1} (1) (by decide +kernel)
include h in
private theorem c192 : Cut (flags t) 168165376 0 := h.momentCut {2,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c193 : Cut (flags t) 167772160 1441792 := h.momentCut {3,4,6} {2} (1) (by decide +kernel)
include h in
private theorem c194 : Cut (flags t) 167781376 2207680303104 := h.momentCut {1,3,4,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c195 : Cut (flags t) 168437856 2224861484574 := reject hn (by decide +kernel)
include hn in
private theorem c196 : Cut (flags t) 168441952 2224861480478 := reject hn (by decide +kernel)
include h in
private theorem c197 : Cut (flags t) 528384 67240960 := h.momentCut {1,2,5} {1} (1) (by decide +kernel)
include h in
private theorem c198 : Cut (flags t) 1049088 17180133376 := h.momentCut {1,2,6} {1} (1) (by decide +kernel)
include h in
private theorem c199 : Cut (flags t) 167772232 0 := h.momentCut {0,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c200 : Cut (flags t) 168828528 0 := h.totalCut (by decide +kernel)
include h in
private theorem c201 : Cut (flags t) 1310720 10752 := h.momentCut {2,4,6} {0} (1) (by decide +kernel)
include hn in
private theorem c202 : Cut (flags t) 201468528 2224828453902 := reject hn (by decide +kernel)
include h in
private theorem c203 : Cut (flags t) 201335808 0 := h.momentCut {1,3,5,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c204 : Cut (flags t) 201734208 2224828188222 := reject hn (by decide +kernel)
include h in
private theorem c205 : Cut (flags t) 201981952 0 := h.momentCut {2,3,5,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c206 : Cut (flags t) 202378864 2224827543566 := reject hn (by decide +kernel)
include h in
private theorem c207 : Cut (flags t) 202382960 0 := h.totalCut (by decide +kernel)
include h in
private theorem c208 : Cut (flags t) 1048640 8706 := h.momentCut {0,2,6} {0} (1) (by decide +kernel)
include hn in
private theorem c209 : Cut (flags t) 8591125608 2216438796822 := reject hn (by decide +kernel)
include h in
private theorem c210 : Cut (flags t) 8589948928 0 := h.momentCut {1,4,5,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c211 : Cut (flags t) 8591385696 2216438536734 := reject hn (by decide +kernel)
include h in
private theorem c212 : Cut (flags t) 1048640 2199023779872 := h.momentCut {0,2,6} {0} (1) (by decide +kernel)
include h in
private theorem c213 : Cut (flags t) 8591389792 0 := h.weightCut 1 (by decide +kernel)
include hn in
private theorem c214 : Cut (flags t) 8591649864 2216438272566 := reject hn (by decide +kernel)
include h in
private theorem c215 : Cut (flags t) 8591649896 0 := h.totalCut (by decide +kernel)
include h in
private theorem c216 : Cut (flags t) 8591769600 0 := h.momentCut {2,4,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c217 : Cut (flags t) 8624813160 0 := h.totalCut (by decide +kernel)
include h in
private theorem c218 : Cut (flags t) 8623489024 56 := h.momentCut {3,4,5} {2} (1) (by decide +kernel)
include hn in
private theorem c219 : Cut (flags t) 8625203296 2216404719134 := reject hn (by decide +kernel)
include h in
private theorem c220 : Cut (flags t) 8625204296 0 := h.totalCut (by decide +kernel)
include h in
private theorem c221 : Cut (flags t) 8625204304 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c222 : Cut (flags t) 8658233440 2216371688990 := reject hn (by decide +kernel)
include hn in
private theorem c223 : Cut (flags t) 8658234464 2216371687966 := reject hn (by decide +kernel)
include h in
private theorem c224 : Cut (flags t) 8658234472 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c225 : Cut (flags t) 8658494560 2216371427870 := reject hn (by decide +kernel)
include h in
private theorem c226 : Cut (flags t) 8658496608 0 := h.totalCut (by decide +kernel)
include h in
private theorem c227 : Cut (flags t) 8658497632 0 := h.weightCut 1 (by decide +kernel)
include hn in
private theorem c228 : Cut (flags t) 8658627656 2216371294774 := reject hn (by decide +kernel)
include h in
private theorem c229 : Cut (flags t) 8658627688 0 := h.totalCut (by decide +kernel)
include h in
private theorem c230 : Cut (flags t) 8691787872 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c231 : Cut (flags t) 8589934704 0 := h.momentCut {0,4,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c232 : Cut (flags t) 134226944 17213425664 := h.momentCut {1,3,6} {1} (1) (by decide +kernel)
include h in
private theorem c233 : Cut (flags t) 134358016 2199090892800 := h.momentCut {1,2,3,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c234 : Cut (flags t) 8724557888 2216305364542 := reject hn (by decide +kernel)
include hn in
private theorem c235 : Cut (flags t) 8724557920 2216305364510 := reject hn (by decide +kernel)
include h in
private theorem c236 : Cut (flags t) 524800 38 := h.momentCut {1,2,5} {1} (1) (by decide +kernel)
include hn in
private theorem c237 : Cut (flags t) 8724817984 2216305104446 := reject hn (by decide +kernel)
include hn in
private theorem c238 : Cut (flags t) 8724818016 2216305104414 := reject hn (by decide +kernel)
include hn in
private theorem c239 : Cut (flags t) 8724819008 2216305103422 := reject hn (by decide +kernel)
include hn in
private theorem c240 : Cut (flags t) 8724819024 2216305103406 := reject hn (by decide +kernel)
include hn in
private theorem c241 : Cut (flags t) 8724819040 2216305103390 := reject hn (by decide +kernel)
include h in
private theorem c242 : Cut (flags t) 8590721024 6656 := h.momentCut {2,4,5} {2} (1) (by decide +kernel)
include h in
private theorem c243 : Cut (flags t) 8590721024 52 := h.momentCut {2,4,5} {2} (1) (by decide +kernel)
include hn in
private theorem c244 : Cut (flags t) 8725080160 2216304842270 := reject hn (by decide +kernel)
include h in
private theorem c245 : Cut (flags t) 8725081168 0 := h.totalCut (by decide +kernel)
include h in
private theorem c246 : Cut (flags t) 8725081184 0 := h.totalCut (by decide +kernel)
include h in
private theorem c247 : Cut (flags t) 8725082208 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c248 : Cut (flags t) 135266376 17213685776 := h.momentCut {0,2,3,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c249 : Cut (flags t) 8725464680 2216304457750 := reject hn (by decide +kernel)
include h in
private theorem c250 : Cut (flags t) 8725466728 0 := h.totalCut (by decide +kernel)
include h in
private theorem c251 : Cut (flags t) 8725468776 0 := h.totalCut (by decide +kernel)
include h in
private theorem c252 : Cut (flags t) 1056768 70 := h.momentCut {1,2,6} {1} (1) (by decide +kernel)
include hn in
private theorem c253 : Cut (flags t) 8725736528 2216304185902 := reject hn (by decide +kernel)
include h in
private theorem c254 : Cut (flags t) 8623489024 7168 := h.momentCut {3,4,5} {2} (1) (by decide +kernel)
include hn in
private theorem c255 : Cut (flags t) 8757848672 2216272073758 := reject hn (by decide +kernel)
include h in
private theorem c256 : Cut (flags t) 134227456 2199090892800 := h.momentCut {1,2,3,6} ∅ (1) (by decide +kernel)
include h in
private theorem c257 : Cut (flags t) 8758371408 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c258 : Cut (flags t) 8758371424 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c259 : Cut (flags t) 8758372448 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c260 : Cut (flags t) 8758374496 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c261 : Cut (flags t) 8758503008 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c262 : Cut (flags t) 8759019104 2216270903326 := reject hn (by decide +kernel)
include h in
private theorem c263 : Cut (flags t) 8759026784 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c264 : Cut (flags t) 8759029856 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c265 : Cut (flags t) 8657043456 7168 := h.momentCut {3,4,5} {2} (1) (by decide +kernel)
include hn in
private theorem c266 : Cut (flags t) 8791403088 2216238519342 := reject hn (by decide +kernel)
include h in
private theorem c267 : Cut (flags t) 8657043456 56 := h.momentCut {3,4,5} {2} (1) (by decide +kernel)
include h in
private theorem c268 : Cut (flags t) 8792573544 0 := h.totalCut (by decide +kernel)
include h in
private theorem c269 : Cut (flags t) 8792576616 0 := h.totalCut (by decide +kernel)
include h in
private theorem c270 : Cut (flags t) 17180131328 2207613714432 := h.momentCut {2,4,6} {0} (1) (by decide +kernel)
include h in
private theorem c271 : Cut (flags t) 17180131328 167903232 := h.momentCut {2,4,6} {0} (1) (by decide +kernel)
include h in
private theorem c272 : Cut (flags t) 17179869248 167772168 := h.momentCut {0,4,6} {0} (1) (by decide +kernel)
include h in
private theorem c273 : Cut (flags t) 17180796520 0 := h.totalCut (by decide +kernel)
include h in
private theorem c274 : Cut (flags t) 17180800104 0 := h.totalCut (by decide +kernel)
include h in
private theorem c275 : Cut (flags t) 17213423616 1441792 := h.momentCut {3,4,6} {2} (1) (by decide +kernel)
include h in
private theorem c276 : Cut (flags t) 524800 8590198784 := h.momentCut {1,2,5} {1} (1) (by decide +kernel)
include hn in
private theorem c277 : Cut (flags t) 17214088288 2207815834142 := reject hn (by decide +kernel)
include h in
private theorem c278 : Cut (flags t) 528384 8590198784 := h.momentCut {1,2,5} {1} (1) (by decide +kernel)
include hn in
private theorem c279 : Cut (flags t) 17214219360 2207815703070 := reject hn (by decide +kernel)
include h in
private theorem c280 : Cut (flags t) 17214219880 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c281 : Cut (flags t) 17214223456 2207815698974 := reject hn (by decide +kernel)
include h in
private theorem c282 : Cut (flags t) 17214223464 0 := h.totalCut (by decide +kernel)
include h in
private theorem c283 : Cut (flags t) 17213816832 0 := h.momentCut {2,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c284 : Cut (flags t) 17179869248 2207613190176 := h.momentCut {0,4,6} {0} (1) (by decide +kernel)
include h in
private theorem c285 : Cut (flags t) 17248171034 0 := h.totalCut (by decide +kernel)
include h in
private theorem c286 : Cut (flags t) 100663296 7168 := h.momentCut {3,4,5} {2} (1) (by decide +kernel)
include h in
private theorem c287 : Cut (flags t) 132608 14 := h.momentCut {1,2,3} {1} (1) (by decide +kernel)
include h in
private theorem c288 : Cut (flags t) 17280673384 0 := h.totalCut (by decide +kernel)
include h in
private theorem c289 : Cut (flags t) 17281197152 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c290 : Cut (flags t) 17281328224 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c291 : Cut (flags t) 17281331296 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c292 : Cut (flags t) 1572864 100 := h.momentCut {2,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c293 : Cut (flags t) 17314086984 0 := h.momentCut {0,3,4,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c294 : Cut (flags t) 17314745440 2207715176990 := reject hn (by decide +kernel)
include h in
private theorem c295 : Cut (flags t) 134226944 74 := h.momentCut {1,3,6} {2} (1) (by decide +kernel)
include h in
private theorem c296 : Cut (flags t) 17180131328 10752 := h.momentCut {2,4,6} {0} (1) (by decide +kernel)
include h in
private theorem c297 : Cut (flags t) 8704 70 := h.momentCut {1,2,6} {1} (1) (by decide +kernel)
include h in
private theorem c298 : Cut (flags t) 134231040 0 := h.momentCut {1,3,5,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c299 : Cut (flags t) 17315007584 2207714914846 := reject hn (by decide +kernel)
include h in
private theorem c300 : Cut (flags t) 17314096128 2207680303104 := h.momentCut {1,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c301 : Cut (flags t) 17314086912 88 := h.momentCut {3,4,6} {2} (1) (by decide +kernel)
include h in
private theorem c302 : Cut (flags t) 17315016800 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c303 : Cut (flags t) 17180917760 2207613714432 := h.momentCut {2,4,6} {0} (1) (by decide +kernel)
include h in
private theorem c304 : Cut (flags t) 17180917760 10752 := h.momentCut {2,4,6} {0} (1) (by decide +kernel)
include hn in
private theorem c305 : Cut (flags t) 17315662888 2207714259542 := reject hn (by decide +kernel)
include hn in
private theorem c306 : Cut (flags t) 17315662896 2207714259534 := reject hn (by decide +kernel)
include hn in
private theorem c307 : Cut (flags t) 17315666984 2207714255446 := reject hn (by decide +kernel)
include hn in
private theorem c308 : Cut (flags t) 17315666992 2207714255438 := reject hn (by decide +kernel)
include h in
private theorem c309 : Cut (flags t) 17315667000 0 := h.totalCut (by decide +kernel)
include h in
private theorem c310 : Cut (flags t) 17382771752 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c311 : Cut (flags t) 17382771760 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c312 : Cut (flags t) 25769803776 1835008 := h.momentCut {4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c313 : Cut (flags t) 25770206824 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c314 : Cut (flags t) 25770210376 2199259712054 := reject hn (by decide +kernel)
include hn in
private theorem c315 : Cut (flags t) 25770337868 2199259584562 := reject hn (by decide +kernel)
include hn in
private theorem c316 : Cut (flags t) 25770337896 2199259584534 := reject hn (by decide +kernel)
include hn in
private theorem c317 : Cut (flags t) 25770468424 2199259454006 := reject hn (by decide +kernel)
include h in
private theorem c318 : Cut (flags t) 9290 0 := h.momentCut {0,1,3,6} ∅ (1) (by decide +kernel)
include h in
private theorem c319 : Cut (flags t) 25770468940 0 := h.totalCut (by decide +kernel)
include h in
private theorem c320 : Cut (flags t) 25770468968 0 := h.totalCut (by decide +kernel)
include h in
private theorem c321 : Cut (flags t) 25769803776 112 := h.momentCut {4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c322 : Cut (flags t) 25770996778 0 := h.totalCut (by decide +kernel)
include h in
private theorem c323 : Cut (flags t) 25837315656 0 := h.totalCut (by decide +kernel)
include h in
private theorem c324 : Cut (flags t) 25837319240 0 := h.totalCut (by decide +kernel)
include h in
private theorem c325 : Cut (flags t) 25837446732 0 := h.totalCut (by decide +kernel)
include h in
private theorem c326 : Cut (flags t) 25837446760 0 := h.totalCut (by decide +kernel)
include h in
private theorem c327 : Cut (flags t) 25837577288 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c328 : Cut (flags t) 25904417888 0 := h.weightCut 2 (by decide +kernel)
include hn in
private theorem c329 : Cut (flags t) 25904427072 2199125495358 := reject hn (by decide +kernel)
include h in
private theorem c330 : Cut (flags t) 25769803776 14336 := h.momentCut {4,5,6} {2} (1) (by decide +kernel)
include hn in
private theorem c331 : Cut (flags t) 25904678976 2199125243454 := reject hn (by decide +kernel)
include hn in
private theorem c332 : Cut (flags t) 25904680000 2199125242430 := reject hn (by decide +kernel)
include h in
private theorem c333 : Cut (flags t) 25904680032 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c334 : Cut (flags t) 17314086912 11264 := h.momentCut {3,4,6} {2} (1) (by decide +kernel)
include h in
private theorem c335 : Cut (flags t) 25904682080 0 := h.weightCut 2 (by decide +kernel)
include hn in
private theorem c336 : Cut (flags t) 25904685120 2199125237310 := reject hn (by decide +kernel)
include hn in
private theorem c337 : Cut (flags t) 25904686144 2199125236286 := reject hn (by decide +kernel)
include h in
private theorem c338 : Cut (flags t) 25904686176 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c339 : Cut (flags t) 1049088 70 := h.momentCut {1,2,6} {1} (1) (by decide +kernel)
include h in
private theorem c340 : Cut (flags t) 25905075756 0 := h.totalCut (by decide +kernel)
include h in
private theorem c341 : Cut (flags t) 8725208604 0 := h.totalCut (by decide +kernel)
include h in
private theorem c342 : Cut (flags t) 25905597480 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c343 : Cut (flags t) 25905597488 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c344 : Cut (flags t) 8792313388 0 := h.totalCut (by decide +kernel)
include h in
private theorem c345 : Cut (flags t) 8792315418 0 := h.totalCut (by decide +kernel)
include h in
private theorem c346 : Cut (flags t) 8792315420 0 := h.totalCut (by decide +kernel)
include h in
private theorem c347 : Cut (flags t) 2199023779840 201457664 := h.momentCut {2,5,6} {1} (1) (by decide +kernel)
include hn in
private theorem c348 : Cut (flags t) 2199024184392 26005738038 := reject hn (by decide +kernel)
include h in
private theorem c349 : Cut (flags t) 2199024308736 0 := h.momentCut {1,2,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c350 : Cut (flags t) 2199023779840 25770065920 := h.momentCut {2,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c351 : Cut (flags t) 2199023263744 25769805824 := h.momentCut {1,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c352 : Cut (flags t) 2199023263744 201327616 := h.momentCut {1,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c353 : Cut (flags t) 2199090507352 0 := h.totalCut (by decide +kernel)
include h in
private theorem c354 : Cut (flags t) 272896 0 := h.momentCut {1,2,4,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c355 : Cut (flags t) 2199090767936 25939154494 := reject hn (by decide +kernel)
include hn in
private theorem c356 : Cut (flags t) 2199090768960 25939153470 := reject hn (by decide +kernel)
include hn in
private theorem c357 : Cut (flags t) 2199090768968 25939153462 := reject hn (by decide +kernel)
include hn in
private theorem c358 : Cut (flags t) 2199091162184 25938760246 := reject hn (by decide +kernel)
include h in
private theorem c359 : Cut (flags t) 2199091019776 0 := h.momentCut {2,3,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c360 : Cut (flags t) 2199024304128 25770065920 := h.momentCut {2,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c361 : Cut (flags t) 2199091809354 0 := h.totalCut (by decide +kernel)
include h in
private theorem c362 : Cut (flags t) 2199123930700 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c363 : Cut (flags t) 2199124060752 25905861678 := reject hn (by decide +kernel)
include h in
private theorem c364 : Cut (flags t) 2199124061768 0 := h.totalCut (by decide +kernel)
include h in
private theorem c365 : Cut (flags t) 2199124716616 0 := h.totalCut (by decide +kernel)
include h in
private theorem c366 : Cut (flags t) 2199124716624 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c367 : Cut (flags t) 2199125231176 25904691254 := reject hn (by decide +kernel)
include h in
private theorem c368 : Cut (flags t) 2199125231178 0 := h.totalCut (by decide +kernel)
include h in
private theorem c369 : Cut (flags t) 2199125232714 0 := h.totalCut (by decide +kernel)
include h in
private theorem c370 : Cut (flags t) 2199125233224 0 := h.totalCut (by decide +kernel)
include h in
private theorem c371 : Cut (flags t) 134217816 0 := h.momentCut {0,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c372 : Cut (flags t) 2199157473280 1703936 := h.momentCut {3,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c373 : Cut (flags t) 4608 38 := h.momentCut {1,2,5} {1} (1) (by decide +kernel)
include h in
private theorem c374 : Cut (flags t) 2199157473352 25803358224 := h.momentCut {0,3,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c375 : Cut (flags t) 262160 8590458912 := h.momentCut {0,2,4} {0} (1) (by decide +kernel)
include hn in
private theorem c376 : Cut (flags t) 2199157876768 25872045662 := reject hn (by decide +kernel)
include h in
private theorem c377 : Cut (flags t) 2199157482496 0 := h.momentCut {1,3,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c378 : Cut (flags t) 2199157473280 13312 := h.momentCut {3,5,6} {2} (1) (by decide +kernel)
include hn in
private theorem c379 : Cut (flags t) 2199158393920 25871528510 := reject hn (by decide +kernel)
include hn in
private theorem c380 : Cut (flags t) 2199158393936 25871528494 := reject hn (by decide +kernel)
include h in
private theorem c381 : Cut (flags t) 2199024304128 100 := h.momentCut {2,5,6} {1} (1) (by decide +kernel)
include hn in
private theorem c382 : Cut (flags t) 2199158791208 25871131222 := reject hn (by decide +kernel)
include hn in
private theorem c383 : Cut (flags t) 2199191815232 25838107198 := reject hn (by decide +kernel)
include h in
private theorem c384 : Cut (flags t) 2199191817296 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c385 : Cut (flags t) 167772160 88 := h.momentCut {3,4,6} {2} (1) (by decide +kernel)
include hn in
private theorem c386 : Cut (flags t) 2199191824448 25838097982 := reject hn (by decide +kernel)
include h in
private theorem c387 : Cut (flags t) 2199192340010 0 := h.totalCut (by decide +kernel)
include h in
private theorem c388 : Cut (flags t) 2199192341552 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c389 : Cut (flags t) 2199192345640 0 := h.totalCut (by decide +kernel)
include h in
private theorem c390 : Cut (flags t) 2207613190144 1835008 := h.momentCut {4,5,6} {2} (1) (by decide +kernel)
include hn in
private theorem c391 : Cut (flags t) 2207613462088 17416460342 := reject hn (by decide +kernel)
include hn in
private theorem c392 : Cut (flags t) 2207613462104 17416460326 := reject hn (by decide +kernel)
include hn in
private theorem c393 : Cut (flags t) 2207613592640 17416329790 := reject hn (by decide +kernel)
include hn in
private theorem c394 : Cut (flags t) 2207613593160 17416329270 := reject hn (by decide +kernel)
include h in
private theorem c395 : Cut (flags t) 2207613593176 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c396 : Cut (flags t) 2207613594696 17416327734 := reject hn (by decide +kernel)
include hn in
private theorem c397 : Cut (flags t) 2207613856840 17416065590 := reject hn (by decide +kernel)
include h in
private theorem c398 : Cut (flags t) 2199024304128 201457664 := h.momentCut {2,5,6} {1} (1) (by decide +kernel)
include hn in
private theorem c399 : Cut (flags t) 2207614372938 17415549492 := reject hn (by decide +kernel)
include hn in
private theorem c400 : Cut (flags t) 2207614373448 17415548982 := reject hn (by decide +kernel)
include h in
private theorem c401 : Cut (flags t) 2207614373464 0 := h.totalCut (by decide +kernel)
include h in
private theorem c402 : Cut (flags t) 2207614500864 0 := h.momentCut {2,4,5,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c403 : Cut (flags t) 2207647016520 17382905910 := reject hn (by decide +kernel)
include hn in
private theorem c404 : Cut (flags t) 2207647016528 17382905902 := reject hn (by decide +kernel)
include h in
private theorem c405 : Cut (flags t) 2207647016536 0 := h.totalCut (by decide +kernel)
include h in
private theorem c406 : Cut (flags t) 2207647147592 0 := h.totalCut (by decide +kernel)
include h in
private theorem c407 : Cut (flags t) 2207647409224 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c408 : Cut (flags t) 2207647409232 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c409 : Cut (flags t) 2207647926864 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c410 : Cut (flags t) 2207647927370 0 := h.totalCut (by decide +kernel)
include h in
private theorem c411 : Cut (flags t) 2207647927880 0 := h.totalCut (by decide +kernel)
include h in
private theorem c412 : Cut (flags t) 2207647929418 0 := h.totalCut (by decide +kernel)
include h in
private theorem c413 : Cut (flags t) 2207613190144 14336 := h.momentCut {4,5,6} {2} (1) (by decide +kernel)
include hn in
private theorem c414 : Cut (flags t) 2207747804224 17282118206 := reject hn (by decide +kernel)
include h in
private theorem c415 : Cut (flags t) 2207747804232 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c416 : Cut (flags t) 2207747804240 0 := h.weightCut 2 (by decide +kernel)
include hn in
private theorem c417 : Cut (flags t) 2207747805248 17282117182 := reject hn (by decide +kernel)
include hn in
private theorem c418 : Cut (flags t) 2207747806272 17282116158 := reject hn (by decide +kernel)
include h in
private theorem c419 : Cut (flags t) 2207747806280 0 := h.weightCut 2 (by decide +kernel)
include hn in
private theorem c420 : Cut (flags t) 2207747811360 17282111070 := reject hn (by decide +kernel)
include hn in
private theorem c421 : Cut (flags t) 2207747811392 17282111038 := reject hn (by decide +kernel)
include h in
private theorem c422 : Cut (flags t) 2207747935820 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c423 : Cut (flags t) 2207748066368 17281856062 := reject hn (by decide +kernel)
include h in
private theorem c424 : Cut (flags t) 2207748066376 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c425 : Cut (flags t) 2207748066384 0 := h.weightCut 2 (by decide +kernel)
include hn in
private theorem c426 : Cut (flags t) 2207748073504 17281848926 := reject hn (by decide +kernel)
include hn in
private theorem c427 : Cut (flags t) 2207748073536 17281848894 := reject hn (by decide +kernel)
include h in
private theorem c428 : Cut (flags t) 2207748335648 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c429 : Cut (flags t) 2207613190144 112 := h.momentCut {4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c430 : Cut (flags t) 2207748460076 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c431 : Cut (flags t) 2207748460112 17281462318 := reject hn (by decide +kernel)
include h in
private theorem c432 : Cut (flags t) 2216203124736 1835008 := h.momentCut {4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c433 : Cut (flags t) 2216203523660 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c434 : Cut (flags t) 2216203525192 8826397238 := reject hn (by decide +kernel)
include hn in
private theorem c435 : Cut (flags t) 2216203527200 8826395230 := reject hn (by decide +kernel)
include hn in
private theorem c436 : Cut (flags t) 2216203783240 8826139190 := reject hn (by decide +kernel)
include h in
private theorem c437 : Cut (flags t) 2216203783756 0 := h.totalCut (by decide +kernel)
include h in
private theorem c438 : Cut (flags t) 2199023779840 100 := h.momentCut {2,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c439 : Cut (flags t) 17179869200 167772168 := h.momentCut {0,4,6} {0} (1) (by decide +kernel)
include h in
private theorem c440 : Cut (flags t) 2216203911168 0 := h.momentCut {2,4,5,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c441 : Cut (flags t) 2216204306464 8825615966 := reject hn (by decide +kernel)
include hn in
private theorem c442 : Cut (flags t) 2216204307488 8825614942 := reject hn (by decide +kernel)
include hn in
private theorem c443 : Cut (flags t) 2216204307496 8825614934 := reject hn (by decide +kernel)
include hn in
private theorem c444 : Cut (flags t) 2216204307498 8825614932 := reject hn (by decide +kernel)
include h in
private theorem c445 : Cut (flags t) 2216204308012 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c446 : Cut (flags t) 2216204311592 8825610838 := reject hn (by decide +kernel)
include h in
private theorem c447 : Cut (flags t) 2216204311608 0 := h.totalCut (by decide +kernel)
include h in
private theorem c448 : Cut (flags t) 2216236947020 0 := h.totalCut (by decide +kernel)
include h in
private theorem c449 : Cut (flags t) 2216203124736 14336 := h.momentCut {4,5,6} {2} (1) (by decide +kernel)
include hn in
private theorem c450 : Cut (flags t) 2216237336640 8792585790 := reject hn (by decide +kernel)
include h in
private theorem c451 : Cut (flags t) 2216237337672 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c452 : Cut (flags t) 17213423616 88 := h.momentCut {3,4,6} {2} (1) (by decide +kernel)
include h in
private theorem c453 : Cut (flags t) 2216237343792 0 := h.weightCut 2 (by decide +kernel)
include hn in
private theorem c454 : Cut (flags t) 2216237343808 8792578622 := reject hn (by decide +kernel)
include h in
private theorem c455 : Cut (flags t) 2216237343816 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c456 : Cut (flags t) 2216237861936 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c457 : Cut (flags t) 2216237866024 0 := h.totalCut (by decide +kernel)
include h in
private theorem c458 : Cut (flags t) 2216270629960 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c459 : Cut (flags t) 2216203124736 112 := h.momentCut {4,5,6} {2} (1) (by decide +kernel)
include hn in
private theorem c460 : Cut (flags t) 2216270636064 8759286366 := reject hn (by decide +kernel)
include h in
private theorem c461 : Cut (flags t) 2216270636616 0 := h.totalCut (by decide +kernel)
include h in
private theorem c462 : Cut (flags t) 2216270761548 0 := h.totalCut (by decide +kernel)
include h in
private theorem c463 : Cut (flags t) 2216271285804 0 := h.totalCut (by decide +kernel)
include h in
private theorem c464 : Cut (flags t) 2199090364416 13312 := h.momentCut {3,5,6} {2} (1) (by decide +kernel)
include hn in
private theorem c465 : Cut (flags t) 2216271416352 8758506078 := reject hn (by decide +kernel)
include h in
private theorem c466 : Cut (flags t) 2216271416360 0 := h.weightCut 2 (by decide +kernel)
include hn in
private theorem c467 : Cut (flags t) 2216271419424 8758503006 := reject hn (by decide +kernel)
include h in
private theorem c468 : Cut (flags t) 2216271420448 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c469 : Cut (flags t) 2216304053832 0 := h.totalCut (by decide +kernel)
include h in
private theorem c470 : Cut (flags t) 17280800330 0 := h.totalCut (by decide +kernel)
include h in
private theorem c471 : Cut (flags t) 17280804394 0 := h.totalCut (by decide +kernel)
include h st in
private theorem c472 : Cut (flags t) 2216304971776 0 := propagate (add 13 (c43 h) (add 6 (c42 h) (add 9 (c349 h) (add 2 (c114 h st) (add 11 (c304 h) (add 5 (c381 h) (add 10 (c468 h) (add 4 (c68 h) (add 3 (c115 h st) (add 0 (c452 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st in
private theorem c473 : Cut (flags t) 2216304967712 0 := propagate (add 13 (c43 h) (add 12 (c472 h st) (add 11 (c449 h) (add 10 (c464 h) (add 6 (c42 h) (add 3 (c466 h) (add 4 (c456 h) (add 0 (c452 h) (nil (flags t)))))))))) (by decide +kernel)
include h st in
private theorem c474 : Cut (flags t) 17214605332 0 := propagate (add 9 (c52 h) (add 0 (c114 h st) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c475 : Cut (flags t) 2216304967680 0 := propagate (add 13 (c43 h) (add 6 (c42 h) (add 12 (c472 h st) (add 11 (c449 h) (add 5 (c473 h st) (add 4 (c459 h) (add 2 (c381 h) (add 0 (c474 h st) (nil (flags t)))))))))) (by decide +kernel)
include h st in
private theorem c476 : Cut (flags t) 2199024306196 131072 := propagate (add 9 (c114 h st) (add 12 (c349 h) (add 3 (c119 h st) (add 1 (c87 h st) (add 0 (c96 h st) (nil (flags t))))))) (by decide +kernel)
include h st in
private theorem c477 : Cut (flags t) 2216304838672 0 := propagate (add 17 (c475 h st) (add 18 (c58 h) (add 19 (c59 h) (add 13 (c43 h) (add 6 (c42 h) (add 2 (c476 h st) (add 5 (c381 h) (add 9 (c4 h) (add 12 (c68 h) (add 1 (c339 h) (add 10 (c464 h) (add 3 (c87 h st) (add 0 (c45 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st in
private theorem c478 : Cut (flags t) 1050632 917588 := propagate (add 9 (c4 h) (add 1 (c339 h) (add 0 (c95 h st) (nil (flags t))))) (by decide +kernel)
include h st in
private theorem c479 : Cut (flags t) 2216304838656 0 := propagate (add 17 (c475 h st) (add 18 (c58 h) (add 19 (c59 h) (add 6 (c42 h) (add 4 (c477 h st) (add 3 (c452 h) (add 5 (c459 h) (add 2 (c478 h st) (add 9 (c114 h st) (add 10 (c116 h st) (add 0 (c463 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st in
private theorem c480 : Cut (flags t) 2216304836608 0 := propagate (add 13 (c43 h) (add 11 (c479 h st) (add 12 (c449 h) (add 9 (c304 h) (add 0 (c349 h) (nil (flags t))))))) (by decide +kernel)
include h st in
private theorem c481 : Cut (flags t) 2216236945996 0 := propagate (add 10 (c448 h) (add 0 (c116 h st) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c482 : Cut (flags t) 2216303792640 0 := propagate (add 20 (c480 h st) (add 27 (c44 h) (add 13 (c3 h) (add 19 (c25 h) (add 6 (c27 h) (add 18 (c432 h) (add 5 (c84 h) (add 4 (c76 h) (add 3 (c180 h) (add 2 (c481 h st) (add 1 (c373 h) (add 10 (c144 h st) (add 0 (c470 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st in
private theorem c483 : Cut (flags t) 2216303797768 20 := propagate (add 20 (c480 h st) (add 6 (c66 h) (add 1 (c297 h) (add 5 (c459 h) (add 19 (c51 h) (add 18 (c471 h) (add 0 (c432 h) (nil (flags t))))))))) (by decide +kernel)
include h in
private theorem c484 : Cut (flags t) 2216303788032 24 := propagate (add 5 (c180 h) (add 6 (c452 h) (add 0 (c84 h) (nil (flags t))))) (by decide +kernel)
include h st in
private theorem c485 : Cut (flags t) 2216303788544 2064 := propagate (add 12 (c482 h st) (add 13 (c449 h) (add 10 (c286 h) (add 3 (c484 h) (add 6 (c66 h) (add 2 (c483 h st) (add 5 (c459 h) (add 0 (c125 h st) (nil (flags t)))))))))) (by decide +kernel)
include h st in
private theorem c486 : Cut (flags t) 2216303788544 2048 := propagate (add 20 (c480 h st) (add 33 (c79 h) (add 4 (c485 h st) (add 18 (c18 h) (add 19 (c432 h) (add 0 (c276 h) (nil (flags t)))))))) (by decide +kernel)
include h st in
private theorem c487 : Cut (flags t) 2216270233600 1311232 := propagate (add 2 (c114 h st) (add 17 (c5 h) (add 19 (c432 h) (add 0 (c359 h) (nil (flags t)))))) (by decide +kernel)
include h st in
private theorem c488 : Cut (flags t) 2216303788032 512 := propagate (add 20 (c480 h st) (add 2 (c114 h st) (add 18 (c487 h st) (add 19 (c440 h) (add 17 (c283 h) (add 0 (c6 h) (nil (flags t)))))))) (by decide +kernel)
include h st in
private theorem c489 : Cut (flags t) 2216303788032 0 := propagate (add 27 (c44 h) (add 20 (c480 h st) (add 9 (c488 h st) (add 12 (c482 h st) (add 11 (c486 h st) (add 13 (c77 h) (add 6 (c27 h) (add 10 (c464 h) (add 5 (c84 h) (add 4 (c76 h) (add 3 (c180 h) (add 18 (c469 h) (add 17 (c275 h) (add 19 (c432 h) (add 0 (c359 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st in
private theorem c490 : Cut (flags t) 2216270760512 0 := propagate (add 4 (c76 h) (add 5 (c84 h) (add 25 (c489 h st) (add 27 (c44 h) (add 3 (c272 h) (add 13 (c77 h) (add 12 (c25 h) (add 17 (c359 h) (add 10 (c464 h) (add 2 (c462 h) (add 1 (c95 h st) (add 0 (c236 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st in
private theorem c491 : Cut (flags t) 2216270236160 1048576 := propagate (add 13 (c77 h) (add 25 (c489 h st) (add 27 (c44 h) (add 6 (c27 h) (add 3 (c272 h) (add 5 (c84 h) (add 19 (c490 h st) (add 18 (c432 h) (add 17 (c271 h) (add 10 (c48 h) (add 2 (c116 h st) (add 1 (c144 h st) (add 12 (c464 h) (add 0 (c373 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st in
private theorem c492 : Cut (flags t) 2216271415304 4096 := propagate (add 13 (c77 h) (add 10 (c464 h) (add 6 (c42 h) (add 5 (c466 h) (add 4 (c459 h) (add 2 (c381 h) (add 0 (c119 h st) (nil (flags t))))))))) (by decide +kernel)
include h st in
private theorem c493 : Cut (flags t) 17180918272 167772168 := propagate (add 6 (c42 h) (add 1 (c87 h st) (add 4 (c439 h) (add 2 (c339 h) (add 0 (c88 h st) (nil (flags t))))))) (by decide +kernel)
include h st in
private theorem c494 : Cut (flags t) 2216270236164 0 := propagate (add 20 (c491 h st) (add 12 (c349 h) (add 27 (c44 h) (add 25 (c489 h st) (add 3 (c493 h st) (add 17 (c492 h st) (add 13 (c77 h) (add 10 (c464 h) (add 6 (c42 h) (add 4 (c476 h st) (add 5 (c463 h) (add 0 (c459 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st in
private theorem c495 : Cut (flags t) 2216270236160 0 := propagate (add 25 (c489 h st) (add 27 (c44 h) (add 13 (c77 h) (add 20 (c491 h st) (add 6 (c42 h) (add 19 (c59 h) (add 18 (c58 h) (add 12 (c349 h) (add 10 (c464 h) (add 3 (c493 h st) (add 17 (c492 h st) (add 2 (c494 h st) (add 4 (c478 h st) (add 1 (c339 h) (add 5 (c381 h) (add 0 (c158 h st) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h in
private theorem c496 : Cut (flags t) 2216204173824 2048 := propagate (add 13 (c43 h) (add 12 (c349 h) (add 0 (c449 h) (nil (flags t))))) (by decide +kernel)
include h in
private theorem c497 : Cut (flags t) 2216203125248 264192 := propagate (add 20 (c496 h) (add 33 (c79 h) (add 19 (c432 h) (add 0 (c276 h) (nil (flags t)))))) (by decide +kernel)
include h st in
private theorem c498 : Cut (flags t) 2216203125256 33560640 := propagate (add 13 (c449 h) (add 18 (c497 h) (add 4 (c18 h) (add 5 (c459 h) (add 2 (c125 h st) (add 1 (c90 h st) (add 0 (c297 h) (nil (flags t))))))))) (by decide +kernel)
include h st in
private theorem c499 : Cut (flags t) 2216270234120 4096 := propagate (add 11 (c495 h st) (add 13 (c449 h) (add 18 (c497 h) (add 4 (c18 h) (add 25 (c489 h st) (add 27 (c44 h) (add 17 (c271 h) (add 6 (c498 h st) (add 2 (c53 h) (add 10 (c461 h) (add 1 (c90 h st) (add 0 (c152 h st) (nil (flags t)))))))))))))) (by decide +kernel)
include h st in
private theorem c500 : Cut (flags t) 2216270234112 4096 := propagate (add 11 (c495 h st) (add 18 (c497 h) (add 4 (c18 h) (add 25 (c489 h st) (add 27 (c44 h) (add 13 (c449 h) (add 3 (c499 h st) (add 1 (c87 h st) (add 6 (c272 h) (add 2 (c88 h st) (add 0 (c297 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st in
private theorem c501 : Cut (flags t) 4616 33554484 := propagate (add 1 (c373 h) (add 0 (c90 h st) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c502 : Cut (flags t) 2216203522636 0 := propagate (add 10 (c433 h) (add 0 (c116 h st) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c503 : Cut (flags t) 2216270234112 0 := propagate (add 25 (c489 h st) (add 27 (c44 h) (add 11 (c495 h st) (add 20 (c496 h) (add 18 (c497 h) (add 17 (c271 h) (add 4 (c18 h) (add 12 (c500 h st) (add 13 (c3 h) (add 6 (c27 h) (add 3 (c272 h) (add 5 (c84 h) (add 2 (c501 h st) (add 0 (c502 h st) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st in
private theorem c504 : Cut (flags t) 2216270237768 0 := propagate (add 9 (c503 h st) (add 10 (c115 h st) (add 19 (c25 h) (add 13 (c85 h) (add 2 (c114 h st) (add 20 (c42 h) (add 18 (c487 h st) (add 17 (c6 h) (add 11 (c296 h) (add 0 (c458 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st in
private theorem c505 : Cut (flags t) 2216270237704 0 := propagate (add 13 (c85 h) (add 9 (c503 h st) (add 2 (c114 h st) (add 27 (c44 h) (add 10 (c115 h st) (add 5 (c65 h) (add 6 (c504 h st) (add 20 (c27 h) (add 0 (c381 h) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c506 : Cut (flags t) 2216270237696 0 := propagate (add 9 (c503 h st) (add 2 (c114 h st) (add 25 (c489 h st) (add 33 (c79 h) (add 27 (c44 h) (add 13 (c85 h) (add 19 (c25 h) (add 3 (c505 h st) (add 1 (c87 h st) (add 6 (c272 h) (add 4 (c439 h) (add 5 (c0 h) (add 20 (c27 h) (add 18 (c58 h) (add 11 (c304 h) (add 17 (c4 h) (add 10 (c468 h) (add 0 (c467 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c507 : Cut (flags t) 2216270233600 8200 := propagate (add 9 (c503 h st) (add 2 (c114 h st) (add 25 (c489 h st) (add 27 (c44 h) (add 4 (c439 h) (add 6 (c272 h) (add 1 (c87 h st) (add 5 (c0 h) (add 12 (c506 h st hn) (add 33 (c79 h) (add 11 (c449 h) (add 10 (c464 h) (add 20 (c27 h) (add 17 (c93 h st) (add 19 (c59 h) (add 18 (c58 h) (add 0 (c465 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c508 : Cut (flags t) 2216270233600 8 := propagate (add 12 (c506 h st hn) (add 9 (c503 h st) (add 2 (c114 h st) (add 25 (c489 h st) (add 33 (c79 h) (add 27 (c44 h) (add 1 (c87 h st) (add 6 (c272 h) (add 4 (c439 h) (add 5 (c0 h) (add 13 (c507 h st hn) (add 11 (c77 h) (add 20 (c252 h) (add 18 (c12 h) (add 10 (c123 h st) (add 17 (c271 h) (add 19 (c440 h) (add 0 (c460 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c509 : Cut (flags t) 2216270233600 64 := propagate (add 12 (c506 h st hn) (add 9 (c503 h st) (add 3 (c508 h st hn) (add 4 (c117 h st) (add 2 (c114 h st) (add 27 (c44 h) (add 5 (c459 h) (add 11 (c124 h st) (add 13 (c77 h) (add 20 (c27 h) (add 19 (c59 h) (add 18 (c58 h) (add 17 (c492 h st) (add 0 (c4 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c510 : Cut (flags t) 2216270233600 0 := propagate (add 27 (c44 h) (add 25 (c489 h st) (add 9 (c503 h st) (add 2 (c114 h st) (add 12 (c506 h st hn) (add 3 (c508 h st hn) (add 4 (c117 h st) (add 10 (c115 h st) (add 6 (c509 h st hn) (add 5 (c84 h) (add 20 (c42 h) (add 18 (c487 h st) (add 17 (c271 h) (add 19 (c440 h) (add 11 (c458 h) (add 13 (c132 h st) (add 0 (c296 h) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c511 : Cut (flags t) 2216203783240 8826139188 := propagate (add 1 (c436 hn) (add 0 (c111 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c512 : Cut (flags t) 2216203124808 12800 := propagate (add 26 (c510 h st hn) (add 33 (c79 h) (add 5 (c84 h) (add 19 (c20 h) (add 18 (c440 h) (add 27 (c44 h) (add 17 (c347 h) (add 20 (c42 h) (add 10 (c115 h st) (add 4 (c117 h st) (add 2 (c114 h st) (add 11 (c128 h st) (add 25 (c451 h) (add 0 (c511 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c513 : Cut (flags t) 2216203124808 4608 := propagate (add 10 (c115 h st) (add 4 (c117 h st) (add 26 (c510 h st hn) (add 33 (c79 h) (add 27 (c44 h) (add 5 (c84 h) (add 19 (c20 h) (add 17 (c347 h) (add 18 (c440 h) (add 13 (c512 h st hn) (add 11 (c77 h) (add 25 (c455 h) (add 0 (c12 h) (nil (flags t))))))))))))))) (by decide +kernel)
include hn in
private theorem c514 : Cut (flags t) 2216204307496 8825614932 := propagate (add 1 (c443 hn) (add 0 (c444 hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c515 : Cut (flags t) 2216203124744 4608 := propagate (add 2 (c114 h st) (add 26 (c510 h st hn) (add 33 (c79 h) (add 27 (c44 h) (add 4 (c117 h st) (add 10 (c115 h st) (add 6 (c513 h st hn) (add 5 (c459 h) (add 11 (c124 h st) (add 13 (c77 h) (add 20 (c27 h) (add 19 (c59 h) (add 18 (c58 h) (add 17 (c398 h) (add 25 (c140 h st) (add 0 (c514 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include hn in
private theorem c516 : Cut (flags t) 2216204306464 8825614942 := propagate (add 10 (c441 hn) (add 0 (c442 hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c517 : Cut (flags t) 2216203124736 12880 := propagate (add 26 (c510 h st hn) (add 27 (c44 h) (add 20 (c27 h) (add 17 (c398 h) (add 2 (c114 h st) (add 5 (c381 h) (add 18 (c58 h) (add 19 (c59 h) (add 11 (c449 h) (add 3 (c515 h st hn) (add 1 (c87 h st) (add 33 (c79 h) (add 25 (c452 h) (add 0 (c516 hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c518 : Cut (flags t) 2216203124736 12864 := propagate (add 3 (c515 h st hn) (add 2 (c114 h st) (add 26 (c510 h st hn) (add 27 (c44 h) (add 11 (c449 h) (add 20 (c27 h) (add 5 (c381 h) (add 17 (c398 h) (add 4 (c517 h st hn) (add 25 (c439 h) (add 10 (c118 h st) (add 0 (c456 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c519 : Cut (flags t) 2216203264048 1048584 := propagate (add 26 (c510 h st hn) (add 27 (c44 h) (add 10 (c352 h) (add 25 (c439 h) (add 18 (c18 h) (add 19 (c453 h) (add 0 (c432 h) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c520 : Cut (flags t) 2216203255840 4672 := propagate (add 26 (c510 h st hn) (add 27 (c44 h) (add 13 (c518 h st hn) (add 10 (c352 h) (add 3 (c515 h st hn) (add 1 (c87 h st) (add 2 (c114 h st) (add 20 (c252 h) (add 11 (c77 h) (add 33 (c79 h) (add 4 (c519 h st hn) (add 25 (c452 h) (add 18 (c12 h) (add 19 (c440 h) (add 0 (c435 hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c521 : Cut (flags t) 2216203124736 1180160 := propagate (add 2 (c114 h st) (add 26 (c510 h st hn) (add 27 (c44 h) (add 19 (c347 h) (add 0 (c6 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c522 : Cut (flags t) 2216203124736 4672 := propagate (add 3 (c515 h st hn) (add 1 (c87 h st) (add 2 (c114 h st) (add 26 (c510 h st hn) (add 33 (c79 h) (add 13 (c518 h st hn) (add 20 (c252 h) (add 17 (c521 h st hn) (add 5 (c520 h st hn) (add 19 (c20 h) (add 0 (c438 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c523 : Cut (flags t) 2216203132928 4608 := propagate (add 26 (c510 h st hn) (add 33 (c79 h) (add 6 (c522 h st hn) (add 5 (c84 h) (add 19 (c20 h) (add 18 (c440 h) (add 20 (c42 h) (add 17 (c521 h st hn) (add 4 (c76 h) (add 3 (c515 h st hn) (add 27 (c44 h) (add 25 (c272 h) (add 1 (c87 h st) (add 2 (c114 h st) (add 11 (c77 h) (add 10 (c352 h) (add 0 (c454 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c524 : Cut (flags t) 2216203124736 4608 := propagate (add 2 (c114 h st) (add 26 (c510 h st hn) (add 33 (c79 h) (add 27 (c44 h) (add 3 (c515 h st hn) (add 1 (c87 h st) (add 6 (c522 h st hn) (add 25 (c272 h) (add 5 (c84 h) (add 20 (c42 h) (add 4 (c76 h) (add 19 (c20 h) (add 17 (c521 h st hn) (add 18 (c440 h) (add 13 (c523 h st hn) (add 11 (c449 h) (add 10 (c169 h) (add 0 (c450 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c525 : Cut (flags t) 2216203525192 8826397236 := propagate (add 1 (c434 hn) (add 0 (c98 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c526 : Cut (flags t) 2216203124800 512 := propagate (add 12 (c524 h st hn) (add 19 (c25 h) (add 13 (c85 h) (add 2 (c114 h st) (add 26 (c510 h st hn) (add 33 (c79 h) (add 27 (c44 h) (add 5 (c84 h) (add 20 (c42 h) (add 4 (c76 h) (add 17 (c521 h st hn) (add 18 (c7 h) (add 25 (c283 h) (add 11 (c296 h) (add 3 (c272 h) (add 10 (c115 h st) (add 0 (c525 h st hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c527 : Cut (flags t) 2216204311592 8825610836 := propagate (add 1 (c446 hn) (add 0 (c98 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c528 : Cut (flags t) 2216203124744 512 := propagate (add 26 (c510 h st hn) (add 27 (c44 h) (add 12 (c524 h st hn) (add 13 (c85 h) (add 6 (c526 h st hn) (add 20 (c27 h) (add 17 (c398 h) (add 2 (c114 h st) (add 5 (c381 h) (add 11 (c304 h) (add 18 (c58 h) (add 19 (c25 h) (add 33 (c79 h) (add 10 (c115 h st) (add 25 (c457 h) (add 4 (c447 h) (add 0 (c527 h st hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st in
private theorem c529 : Cut (flags t) 17179875328 67108956 := propagate (add 1 (c87 h st) (add 25 (c452 h) (add 0 (c97 h st) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c530 : Cut (flags t) 2216203124736 512 := propagate (add 26 (c510 h st hn) (add 27 (c44 h) (add 2 (c114 h st) (add 12 (c524 h st hn) (add 13 (c85 h) (add 19 (c25 h) (add 6 (c526 h st hn) (add 20 (c27 h) (add 18 (c58 h) (add 11 (c304 h) (add 5 (c381 h) (add 17 (c398 h) (add 3 (c528 h st hn) (add 4 (c529 h st) (add 25 (c439 h) (add 10 (c141 h st) (add 0 (c456 h) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st in
private theorem c531 : Cut (flags t) 17180135936 67108916 := propagate (add 1 (c373 h) (add 3 (c87 h st) (add 17 (c100 h st) (add 25 (c90 h st) (add 0 (c283 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c532 : Cut (flags t) 2216203128832 0 := propagate (add 9 (c530 h st hn) (add 26 (c510 h st hn) (add 27 (c44 h) (add 13 (c3 h) (add 19 (c25 h) (add 20 (c349 h) (add 6 (c27 h) (add 18 (c432 h) (add 5 (c84 h) (add 4 (c76 h) (add 2 (c531 h st) (add 3 (c88 h st) (add 25 (c481 h st) (add 17 (c502 h st) (add 0 (c271 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c533 : Cut (flags t) 2216203124804 0 := propagate (add 12 (c532 h st hn) (add 26 (c510 h st hn) (add 33 (c79 h) (add 5 (c84 h) (add 19 (c20 h) (add 9 (c530 h st hn) (add 18 (c440 h) (add 11 (c276 h) (add 27 (c44 h) (add 17 (c347 h) (add 4 (c76 h) (add 3 (c88 h st) (add 10 (c116 h st) (add 0 (c437 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c534 : Cut (flags t) 2216203124800 0 := propagate (add 12 (c532 h st hn) (add 9 (c530 h st hn) (add 26 (c510 h st hn) (add 33 (c79 h) (add 27 (c44 h) (add 5 (c84 h) (add 4 (c76 h) (add 19 (c20 h) (add 17 (c347 h) (add 18 (c440 h) (add 11 (c276 h) (add 2 (c533 h st hn) (add 1 (c236 h) (add 3 (c87 h st) (add 0 (c112 h st) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c535 : Cut (flags t) 2216203649024 0 := propagate (add 6 (c534 h st hn) (add 9 (c530 h st hn) (add 33 (c79 h) (add 27 (c44 h) (add 20 (c10 h) (add 18 (c440 h) (add 13 (c27 h) (add 11 (c276 h) (add 0 (c77 h) (nil (flags t))))))))))) (by decide +kernel)
include h st in
private theorem c536 : Cut (flags t) 17180002824 134217812 := propagate (add 13 (c77 h) (add 20 (c27 h) (add 1 (c339 h) (add 10 (c144 h st) (add 25 (c49 h) (add 0 (c90 h st) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c537 : Cut (flags t) 2216203255816 20 := propagate (add 6 (c534 h st hn) (add 12 (c532 h st hn) (add 9 (c530 h st hn) (add 27 (c44 h) (add 11 (c536 h st) (add 18 (c497 h) (add 25 (c498 h st) (add 0 (c283 h) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c538 : Cut (flags t) 2216203124744 20 := propagate (add 6 (c534 h st hn) (add 9 (c530 h st hn) (add 26 (c510 h st hn) (add 27 (c44 h) (add 17 (c537 h st hn) (add 20 (c398 h) (add 13 (c27 h) (add 1 (c106 h st) (add 0 (c297 h) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c539 : Cut (flags t) 2216203124752 4 := propagate (add 12 (c532 h st hn) (add 26 (c510 h st hn) (add 33 (c79 h) (add 19 (c535 h st hn) (add 5 (c20 h) (add 6 (c534 h st hn) (add 9 (c530 h st hn) (add 27 (c44 h) (add 18 (c18 h) (add 1 (c151 h st) (add 20 (c432 h) (add 0 (c339 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c540 : Cut (flags t) 2216203124736 4 := propagate (add 6 (c534 h st hn) (add 9 (c530 h st hn) (add 4 (c539 h st hn) (add 3 (c538 h st hn) (add 1 (c87 h st) (add 25 (c452 h) (add 0 (c89 h st) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c541 : Cut (flags t) 2216203124736 8 := propagate (add 2 (c540 h st hn) (add 12 (c532 h st hn) (add 26 (c510 h st hn) (add 33 (c79 h) (add 19 (c535 h st hn) (add 5 (c20 h) (add 9 (c530 h st hn) (add 27 (c44 h) (add 4 (c88 h st) (add 25 (c439 h) (add 18 (c18 h) (add 10 (c150 h st) (add 20 (c432 h) (add 11 (c497 h) (add 17 (c398 h) (add 0 (c456 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c542 : Cut (flags t) 2216203124736 0 := propagate (add 27 (c44 h) (add 33 (c79 h) (add 26 (c510 h st hn) (add 9 (c530 h st hn) (add 12 (c532 h st hn) (add 6 (c534 h st hn) (add 19 (c535 h st hn) (add 5 (c20 h) (add 2 (c540 h st hn) (add 3 (c541 h st hn) (add 11 (c125 h st) (add 10 (c116 h st) (add 13 (c77 h) (add 20 (c27 h) (add 17 (c398 h) (add 0 (c445 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c543 : Cut (flags t) 2199024304132 134217728 := propagate (add 34 (c542 h st hn) (add 13 (c43 h) (add 6 (c55 h) (add 0 (c30 h) (nil (flags t)))))) (by decide +kernel)
include h st in
private theorem c544 : Cut (flags t) 270924 528416 := propagate (add 4 (c1 h) (add 10 (c116 h st) (add 11 (c354 h) (add 0 (c133 h st) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c545 : Cut (flags t) 2199023256076 134217728 := propagate (add 10 (c116 h st) (add 34 (c542 h st hn) (add 20 (c543 h st hn) (add 6 (c33 h) (add 13 (c37 h) (add 5 (c84 h) (add 4 (c1 h) (add 12 (c85 h) (add 19 (c54 h) (add 18 (c544 h st) (add 33 (c390 h) (add 11 (c351 h) (add 26 (c20 h) (add 25 (c16 h) (add 0 (c362 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c546 : Cut (flags t) 2199023258124 1048576 := propagate (add 27 (c545 h st hn) (add 10 (c116 h st) (add 13 (c377 h) (add 34 (c542 h st hn) (add 6 (c28 h) (add 4 (c1 h) (add 25 (c199 h) (add 33 (c374 h) (add 19 (c422 h) (add 17 (c372 h) (add 18 (c390 h) (add 0 (c48 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c547 : Cut (flags t) 2199023256076 1048576 := propagate (add 10 (c116 h st) (add 27 (c545 h st hn) (add 13 (c377 h) (add 34 (c542 h st hn) (add 6 (c28 h) (add 4 (c1 h) (add 25 (c199 h) (add 33 (c374 h) (add 11 (c546 h st hn) (add 12 (c413 h) (add 18 (c13 h) (add 19 (c25 h) (add 17 (c419 h) (add 0 (c372 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c548 : Cut (flags t) 2199023256076 0 := propagate (add 34 (c542 h st hn) (add 10 (c116 h st) (add 27 (c545 h st hn) (add 20 (c547 h st hn) (add 6 (c47 h) (add 12 (c349 h) (add 18 (c9 h) (add 4 (c119 h st) (add 33 (c360 h) (add 11 (c198 h) (add 5 (c429 h) (add 0 (c430 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c549 : Cut (flags t) 2199158522372 0 := propagate (add 3 (c548 h st hn) (add 4 (c88 h st) (add 34 (c542 h st hn) (add 18 (c9 h) (add 17 (c57 h) (add 11 (c198 h) (add 0 (c476 h st) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c550 : Cut (flags t) 2199157473796 0 := propagate (add 3 (c548 h st hn) (add 4 (c88 h st) (add 6 (c1 h) (add 1 (c87 h st) (add 34 (c542 h st hn) (add 20 (c549 h st hn) (add 13 (c28 h) (add 12 (c85 h) (add 10 (c295 h) (add 0 (c120 h st) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c551 : Cut (flags t) 2199023256068 0 := propagate (add 34 (c542 h st hn) (add 3 (c548 h st hn) (add 4 (c88 h st) (add 6 (c1 h) (add 27 (c550 h st hn) (add 20 (c543 h st hn) (add 0 (c33 h) (nil (flags t))))))))) (by decide +kernel)
include h hn in
private theorem c552 : Cut (flags t) 2199123929680 25905861678 := propagate (add 17 (c363 hn) (add 0 (c8 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c553 : Cut (flags t) 2199023256080 135267336 := propagate (add 2 (c551 h st hn) (add 34 (c542 h st hn) (add 6 (c33 h) (add 5 (c84 h) (add 1 (c87 h st) (add 19 (c236 h) (add 25 (c161 h) (add 13 (c37 h) (add 12 (c85 h) (add 26 (c352 h) (add 33 (c26 h) (add 11 (c286 h) (add 18 (c375 h) (add 0 (c552 h hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c554 : Cut (flags t) 2199023256080 135266312 := propagate (add 34 (c542 h st hn) (add 13 (c37 h) (add 12 (c85 h) (add 6 (c33 h) (add 5 (c84 h) (add 2 (c551 h st hn) (add 1 (c87 h st) (add 25 (c161 h) (add 19 (c236 h) (add 10 (c553 h st hn) (add 17 (c287 h) (add 18 (c8 h) (add 33 (c375 h) (add 11 (c354 h) (add 26 (c26 h) (add 0 (c404 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c555 : Cut (flags t) 2199023257104 135268352 := propagate (add 2 (c551 h st hn) (add 34 (c542 h st hn) (add 6 (c33 h) (add 5 (c84 h) (add 3 (c554 h st hn) (add 13 (c37 h) (add 1 (c318 h) (add 19 (c236 h) (add 12 (c85 h) (add 33 (c351 h) (add 26 (c26 h) (add 18 (c390 h) (add 25 (c405 h) (add 17 (c395 h) (add 0 (c392 hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c556 : Cut (flags t) 2199023257104 135266304 := propagate (add 3 (c554 h st hn) (add 34 (c542 h st hn) (add 13 (c37 h) (add 12 (c85 h) (add 6 (c33 h) (add 5 (c84 h) (add 2 (c551 h st hn) (add 1 (c318 h) (add 19 (c236 h) (add 11 (c555 h st hn) (add 18 (c354 h) (add 33 (c72 h) (add 17 (c8 h) (add 26 (c20 h) (add 0 (c353 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c557 : Cut (flags t) 2199023256080 135266304 := propagate (add 34 (c542 h st hn) (add 13 (c37 h) (add 12 (c85 h) (add 3 (c554 h st hn) (add 10 (c556 h st hn) (add 1 (c144 h st) (add 0 (c152 h st) (nil (flags t))))))))) (by decide +kernel)
include h st in
private theorem c558 : Cut (flags t) 8 5120 := propagate (add 1 (c144 h st) (add 0 (c152 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c559 : Cut (flags t) 2199023266376 1048592 := propagate (add 2 (c551 h st hn) (add 5 (c84 h) (add 12 (c85 h) (add 10 (c558 h st) (add 1 (c318 h) (add 19 (c236 h) (add 34 (c542 h st hn) (add 18 (c354 h) (add 17 (c8 h) (add 33 (c390 h) (add 26 (c20 h) (add 25 (c16 h) (add 0 (c364 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h hn in
private theorem c560 : Cut (flags t) 2207613593160 17382774838 := propagate (add 25 (c394 hn) (add 0 (c406 h) (nil (flags t)))) (by decide +kernel)
include hn in
private theorem c561 : Cut (flags t) 2207613462088 17382905910 := propagate (add 25 (c403 hn) (add 0 (c391 hn) (nil (flags t)))) (by decide +kernel)
include h hn in
private theorem c562 : Cut (flags t) 2207613462088 17382774838 := propagate (add 17 (c560 h hn) (add 0 (c561 hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c563 : Cut (flags t) 2199023256072 135266304 := propagate (add 4 (c557 h st hn) (add 34 (c542 h st hn) (add 13 (c37 h) (add 12 (c85 h) (add 6 (c33 h) (add 5 (c84 h) (add 2 (c551 h st hn) (add 10 (c558 h st) (add 1 (c318 h) (add 19 (c236 h) (add 11 (c559 h st hn) (add 33 (c351 h) (add 26 (c26 h) (add 18 (c390 h) (add 0 (c562 h hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c564 : Cut (flags t) 2199023256064 135266304 := propagate (add 2 (c551 h st hn) (add 34 (c542 h st hn) (add 6 (c33 h) (add 13 (c37 h) (add 5 (c84 h) (add 12 (c85 h) (add 4 (c557 h st hn) (add 3 (c563 h st hn) (add 1 (c87 h st) (add 25 (c89 h st) (add 19 (c236 h) (add 26 (c180 h) (add 33 (c218 h) (add 0 (c20 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st in
private theorem c565 : Cut (flags t) 8589935104 60 := propagate (add 1 (c87 h st) (add 25 (c89 h st) (add 0 (c218 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c566 : Cut (flags t) 2199023256064 134217736 := propagate (add 34 (c542 h st hn) (add 20 (c564 h st hn) (add 13 (c43 h) (add 6 (c30 h) (add 5 (c84 h) (add 12 (c349 h) (add 19 (c59 h) (add 2 (c551 h st hn) (add 1 (c87 h st) (add 17 (c185 h) (add 10 (c287 h) (add 26 (c464 h) (add 33 (c20 h) (add 11 (c413 h) (add 4 (c565 h st) (add 25 (c161 h) (add 0 (c409 h) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c567 : Cut (flags t) 2207613190672 134217728 := propagate (add 20 (c564 h st hn) (add 12 (c349 h) (add 3 (c566 h st hn) (add 10 (c558 h st) (add 34 (c542 h st hn) (add 13 (c43 h) (add 6 (c30 h) (add 26 (c26 h) (add 11 (c413 h) (add 17 (c398 h) (add 0 (c401 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c568 : Cut (flags t) 2199023256080 134217728 := propagate (add 34 (c542 h st hn) (add 20 (c564 h st hn) (add 13 (c43 h) (add 6 (c30 h) (add 5 (c84 h) (add 19 (c59 h) (add 33 (c567 h st hn) (add 18 (c360 h) (add 0 (c375 h) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c569 : Cut (flags t) 2199023258112 8724152320 := propagate (add 20 (c564 h st hn) (add 12 (c349 h) (add 19 (c59 h) (add 34 (c542 h st hn) (add 13 (c43 h) (add 6 (c30 h) (add 5 (c84 h) (add 26 (c20 h) (add 18 (c360 h) (add 3 (c566 h st hn) (add 10 (c558 h st) (add 17 (c48 h) (add 25 (c370 h) (add 0 (c174 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c570 : Cut (flags t) 2199023256064 8724152320 := propagate (add 4 (c568 h st hn) (add 20 (c564 h st hn) (add 12 (c349 h) (add 3 (c566 h st hn) (add 10 (c558 h st) (add 34 (c542 h st hn) (add 13 (c43 h) (add 6 (c30 h) (add 5 (c84 h) (add 19 (c59 h) (add 2 (c551 h st hn) (add 18 (c360 h) (add 26 (c20 h) (add 11 (c569 h st hn) (add 25 (c15 h) (add 1 (c368 h) (add 17 (c173 h) (add 0 (c367 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c571 : Cut (flags t) 2199023256064 134217728 := propagate (add 2 (c551 h st hn) (add 34 (c542 h st hn) (add 20 (c564 h st hn) (add 13 (c43 h) (add 19 (c59 h) (add 12 (c349 h) (add 6 (c30 h) (add 5 (c84 h) (add 3 (c566 h st hn) (add 10 (c558 h st) (add 4 (c568 h st hn) (add 33 (c570 h st hn) (add 26 (c26 h) (add 18 (c402 h) (add 11 (c413 h) (add 17 (c398 h) (add 25 (c411 h) (add 1 (c90 h st) (add 0 (c400 hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h in
private theorem c572 : Cut (flags t) 135266376 17180131328 := propagate (add 25 (c199 h) (add 4 (c371 h) (add 0 (c248 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c573 : Cut (flags t) 2207614239240 0 := propagate (add 12 (c349 h) (add 13 (c43 h) (add 11 (c413 h) (add 18 (c402 h) (add 27 (c571 h st hn) (add 17 (c57 h) (add 19 (c59 h) (add 2 (c551 h st hn) (add 34 (c542 h st hn) (add 6 (c572 h) (add 5 (c381 h) (add 1 (c339 h) (add 4 (c478 h st) (add 0 (c46 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c574 : Cut (flags t) 2207614239232 0 := propagate (add 27 (c571 h st hn) (add 26 (c86 h) (add 2 (c551 h st hn) (add 34 (c542 h st hn) (add 13 (c43 h) (add 19 (c59 h) (add 12 (c349 h) (add 17 (c57 h) (add 18 (c402 h) (add 11 (c413 h) (add 10 (c378 h) (add 3 (c573 h st hn) (add 1 (c87 h st) (add 6 (c339 h) (add 4 (c94 h st) (add 5 (c84 h) (add 25 (c74 h) (add 0 (c431 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c575 : Cut (flags t) 2199023780352 1048578 := propagate (add 2 (c551 h st hn) (add 34 (c542 h st hn) (add 5 (c236 h) (add 6 (c84 h) (add 13 (c28 h) (add 0 (c297 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c576 : Cut (flags t) 2207613714944 0 := propagate (add 20 (c574 h st hn) (add 27 (c571 h st hn) (add 2 (c551 h st hn) (add 34 (c542 h st hn) (add 12 (c25 h) (add 1 (c575 h st hn) (add 3 (c87 h st) (add 10 (c144 h st) (add 13 (c377 h) (add 6 (c28 h) (add 11 (c413 h) (add 25 (c199 h) (add 4 (c371 h) (add 17 (c424 h) (add 0 (c92 h st) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c577 : Cut (flags t) 2207613190728 0 := propagate (add 27 (c571 h st hn) (add 20 (c574 h st hn) (add 19 (c576 h st hn) (add 17 (c372 h) (add 18 (c390 h) (add 25 (c192 h) (add 2 (c551 h st hn) (add 5 (c84 h) (add 4 (c371 h) (add 1 (c90 h st) (add 12 (c501 h st) (add 10 (c152 h st) (add 13 (c377 h) (add 11 (c48 h) (add 0 (c413 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c578 : Cut (flags t) 2207613190664 0 := propagate (add 20 (c574 h st hn) (add 27 (c571 h st hn) (add 34 (c542 h st hn) (add 6 (c577 h st hn) (add 13 (c28 h) (add 12 (c85 h) (add 10 (c377 h) (add 0 (c558 h st) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c579 : Cut (flags t) 2207613190656 0 := propagate (add 27 (c571 h st hn) (add 26 (c86 h) (add 2 (c551 h st hn) (add 20 (c574 h st hn) (add 19 (c576 h st hn) (add 17 (c372 h) (add 18 (c390 h) (add 25 (c192 h) (add 3 (c578 h st hn) (add 1 (c87 h st) (add 10 (c287 h) (add 4 (c89 h st) (add 0 (c145 h st) (nil (flags t))))))))))))))) (by decide +kernel)
include h st in
private theorem c580 : Cut (flags t) 512 100664332 := propagate (add 1 (c87 h st) (add 4 (c89 h st) (add 0 (c145 h st) (nil (flags t))))) (by decide +kernel)
include h in
private theorem c581 : Cut (flags t) 512 17180917830 := propagate (add 13 (c28 h) (add 0 (c297 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c582 : Cut (flags t) 2199023256064 1048578 := propagate (add 33 (c579 h st hn) (add 27 (c571 h st hn) (add 26 (c86 h) (add 2 (c551 h st hn) (add 34 (c542 h st hn) (add 19 (c575 h st hn) (add 6 (c581 h) (add 5 (c84 h) (add 12 (c373 h) (add 0 (c20 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c583 : Cut (flags t) 2199023256064 2 := propagate (add 33 (c579 h st hn) (add 27 (c571 h st hn) (add 26 (c86 h) (add 2 (c551 h st hn) (add 20 (c582 h st hn) (add 19 (c59 h) (add 12 (c349 h) (add 6 (c339 h) (add 5 (c20 h) (add 0 (c84 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c584 : Cut (flags t) 2199024304640 0 := propagate (add 1 (c583 h st hn) (add 10 (c144 h st) (add 3 (c87 h st) (add 33 (c579 h st hn) (add 27 (c571 h st hn) (add 26 (c86 h) (add 2 (c551 h st hn) (add 34 (c542 h st hn) (add 19 (c59 h) (add 12 (c349 h) (add 17 (c57 h) (add 18 (c360 h) (add 5 (c20 h) (add 4 (c149 h st) (add 25 (c387 h) (add 0 (c90 h st) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c585 : Cut (flags t) 2199023256064 0 := propagate (add 34 (c542 h st hn) (add 27 (c571 h st hn) (add 33 (c579 h st hn) (add 1 (c583 h st hn) (add 3 (c87 h st) (add 10 (c144 h st) (add 13 (c377 h) (add 20 (c584 h st hn) (add 6 (c28 h) (add 25 (c199 h) (add 4 (c371 h) (add 0 (c374 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c586 : Cut (flags t) 2199157473288 8590983168 := propagate (add 9 (c585 h st hn) (add 10 (c115 h st) (add 34 (c542 h st hn) (add 13 (c377 h) (add 6 (c28 h) (add 25 (c199 h) (add 4 (c371 h) (add 0 (c374 h) (nil (flags t)))))))))) (by decide +kernel)
include h in
private theorem c587 : Cut (flags t) 1034 17315135488 := propagate (add 6 (c33 h) (add 13 (c37 h) (add 0 (c318 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c588 : Cut (flags t) 2199157473288 1572864 := propagate (add 34 (c542 h st hn) (add 9 (c585 h st hn) (add 10 (c115 h st) (add 13 (c377 h) (add 6 (c28 h) (add 33 (c586 h st hn) (add 17 (c372 h) (add 18 (c390 h) (add 12 (c419 h) (add 11 (c415 h) (add 0 (c128 h st) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c589 : Cut (flags t) 2199023255562 1048576 := propagate (add 9 (c585 h st hn) (add 10 (c115 h st) (add 2 (c114 h st) (add 34 (c542 h st hn) (add 27 (c587 h) (add 13 (c377 h) (add 33 (c586 h st hn) (add 6 (c28 h) (add 5 (c84 h) (add 25 (c199 h) (add 4 (c371 h) (add 19 (c588 h st hn) (add 18 (c243 h) (add 17 (c5 h) (add 11 (c13 h) (add 0 (c424 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c590 : Cut (flags t) 2207614372938 17415545396 := propagate (add 12 (c399 hn) (add 0 (c98 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c591 : Cut (flags t) 2207613192202 0 := propagate (add 34 (c542 h st hn) (add 20 (c589 h st hn) (add 13 (c43 h) (add 9 (c585 h st hn) (add 19 (c59 h) (add 2 (c114 h st) (add 18 (c402 h) (add 17 (c4 h) (add 27 (c57 h) (add 6 (c30 h) (add 5 (c84 h) (add 26 (c26 h) (add 10 (c115 h st) (add 25 (c410 h) (add 4 (c146 h st) (add 0 (c590 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c592 : Cut (flags t) 2207613190154 0 := propagate (add 20 (c589 h st hn) (add 19 (c59 h) (add 13 (c43 h) (add 9 (c585 h st hn) (add 10 (c115 h st) (add 2 (c114 h st) (add 34 (c542 h st hn) (add 18 (c402 h) (add 17 (c4 h) (add 27 (c57 h) (add 6 (c30 h) (add 11 (c591 h st hn) (add 12 (c413 h) (add 4 (c126 h st) (add 25 (c13 h) (add 0 (c412 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c593 : Cut (flags t) 2199023386634 134217728 := propagate (add 20 (c589 h st hn) (add 34 (c542 h st hn) (add 33 (c592 h st hn) (add 18 (c360 h) (add 19 (c59 h) (add 13 (c43 h) (add 6 (c30 h) (add 5 (c84 h) (add 4 (c375 h) (add 9 (c585 h st hn) (add 11 (c201 h) (add 10 (c115 h st) (add 2 (c114 h st) (add 25 (c173 h) (add 26 (c361 h) (add 12 (c113 h st) (add 0 (c20 h) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c594 : Cut (flags t) 2199023255562 134217728 := propagate (add 9 (c585 h st hn) (add 20 (c589 h st hn) (add 13 (c43 h) (add 34 (c542 h st hn) (add 33 (c592 h st hn) (add 18 (c360 h) (add 11 (c201 h) (add 10 (c115 h st) (add 6 (c30 h) (add 17 (c593 h st hn) (add 26 (c398 h) (add 25 (c174 h) (add 0 (c369 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c595 : Cut (flags t) 2199023255626 0 := propagate (add 27 (c594 h st hn) (add 33 (c592 h st hn) (add 34 (c542 h st hn) (add 25 (c199 h) (add 4 (c371 h) (add 0 (c374 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c596 : Cut (flags t) 2199023255562 0 := propagate (add 9 (c585 h st hn) (add 10 (c115 h st) (add 2 (c114 h st) (add 34 (c542 h st hn) (add 20 (c589 h st hn) (add 13 (c43 h) (add 19 (c59 h) (add 33 (c592 h st hn) (add 18 (c360 h) (add 11 (c201 h) (add 27 (c594 h st hn) (add 26 (c86 h) (add 17 (c57 h) (add 6 (c595 h st hn) (add 5 (c381 h) (add 4 (c149 h st) (add 25 (c92 h st) (add 12 (c134 h st) (add 0 (c389 h) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c597 : Cut (flags t) 2199191027720 64 := propagate (add 9 (c585 h st hn) (add 10 (c115 h st) (add 13 (c377 h) (add 34 (c542 h st hn) (add 20 (c28 h) (add 19 (c59 h) (add 2 (c114 h st) (add 17 (c57 h) (add 18 (c4 h) (add 11 (c201 h) (add 5 (c381 h) (add 12 (c389 h) (add 4 (c388 h) (add 0 (c134 h st) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c598 : Cut (flags t) 2199158787112 25871131222 := propagate (add 12 (c382 hn) (add 0 (c134 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c599 : Cut (flags t) 2199158787112 25871131206 := propagate (add 4 (c598 h st hn) (add 12 (c117 h st) (add 0 (c135 h st) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c600 : Cut (flags t) 2199157473288 64 := propagate (add 9 (c585 h st hn) (add 10 (c115 h st) (add 13 (c377 h) (add 26 (c86 h) (add 1 (c596 h st hn) (add 2 (c114 h st) (add 34 (c542 h st hn) (add 20 (c28 h) (add 19 (c59 h) (add 17 (c57 h) (add 5 (c381 h) (add 18 (c4 h) (add 11 (c201 h) (add 33 (c402 h) (add 25 (c597 h st hn) (add 0 (c599 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c601 : Cut (flags t) 2199157473288 0 := propagate (add 1 (c596 h st hn) (add 9 (c585 h st hn) (add 10 (c115 h st) (add 2 (c114 h st) (add 34 (c542 h st hn) (add 13 (c377 h) (add 6 (c600 h st hn) (add 5 (c84 h) (add 20 (c208 h) (add 25 (c199 h) (add 4 (c371 h) (add 33 (c586 h st hn) (add 19 (c588 h st hn) (add 18 (c243 h) (add 17 (c5 h) (add 11 (c13 h) (add 0 (c424 h) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c602 : Cut (flags t) 2199023255624 34865152 := propagate (add 9 (c585 h st hn) (add 27 (c601 h st hn) (add 34 (c542 h st hn) (add 13 (c37 h) (add 12 (c85 h) (add 4 (c117 h st) (add 5 (c84 h) (add 1 (c596 h st hn) (add 10 (c115 h st) (add 2 (c114 h st) (add 17 (c5 h) (add 19 (c7 h) (add 33 (c16 h) (add 11 (c13 h) (add 26 (c359 h) (add 0 (c397 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c603 : Cut (flags t) 2199023913032 34603008 := propagate (add 9 (c585 h st hn) (add 2 (c114 h st) (add 27 (c601 h st hn) (add 34 (c542 h st hn) (add 13 (c37 h) (add 12 (c85 h) (add 4 (c117 h st) (add 5 (c84 h) (add 18 (c602 h st hn) (add 33 (c243 h) (add 1 (c596 h st hn) (add 10 (c115 h st) (add 26 (c359 h) (add 0 (c348 hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c604 : Cut (flags t) 2199023781960 34603008 := propagate (add 18 (c602 h st hn) (add 9 (c585 h st hn) (add 27 (c601 h st hn) (add 34 (c542 h st hn) (add 13 (c37 h) (add 12 (c85 h) (add 4 (c117 h st) (add 5 (c84 h) (add 1 (c596 h st hn) (add 10 (c115 h st) (add 2 (c114 h st) (add 33 (c243 h) (add 17 (c603 h st hn) (add 26 (c347 h) (add 0 (c358 hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c605 : Cut (flags t) 2199023257672 8624537600 := propagate (add 9 (c585 h st hn) (add 2 (c114 h st) (add 19 (c604 h st hn) (add 17 (c6 h) (add 18 (c602 h st hn) (add 27 (c601 h st hn) (add 34 (c542 h st hn) (add 13 (c37 h) (add 12 (c85 h) (add 4 (c117 h st) (add 5 (c84 h) (add 1 (c596 h st hn) (add 10 (c115 h st) (add 26 (c20 h) (add 0 (c357 hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c606 : Cut (flags t) 2199023257672 34603008 := propagate (add 18 (c602 h st hn) (add 9 (c585 h st hn) (add 27 (c601 h st hn) (add 34 (c542 h st hn) (add 13 (c37 h) (add 12 (c85 h) (add 4 (c117 h st) (add 5 (c84 h) (add 1 (c596 h st hn) (add 10 (c115 h st) (add 2 (c114 h st) (add 19 (c604 h st hn) (add 17 (c6 h) (add 33 (c605 h st hn) (add 26 (c26 h) (add 0 (c396 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c607 : Cut (flags t) 2199023255624 34603008 := propagate (add 5 (c84 h) (add 27 (c601 h st hn) (add 9 (c585 h st hn) (add 10 (c115 h st) (add 2 (c114 h st) (add 34 (c542 h st hn) (add 13 (c37 h) (add 12 (c85 h) (add 4 (c117 h st) (add 18 (c602 h st hn) (add 11 (c606 h st hn) (add 33 (c351 h) (add 19 (c132 h st) (add 0 (c242 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c608 : Cut (flags t) 2199024304192 2 := propagate (add 9 (c585 h st hn) (add 13 (c43 h) (add 0 (c208 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c609 : Cut (flags t) 2199023517768 2048 := propagate (add 9 (c585 h st hn) (add 27 (c601 h st hn) (add 34 (c542 h st hn) (add 1 (c596 h st hn) (add 20 (c608 h st hn) (add 13 (c37 h) (add 12 (c85 h) (add 4 (c117 h st) (add 5 (c84 h) (add 10 (c115 h st) (add 2 (c114 h st) (add 33 (c351 h) (add 19 (c132 h st) (add 0 (c242 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c610 : Cut (flags t) 2199023517768 0 := propagate (add 1 (c596 h st hn) (add 20 (c608 h st hn) (add 25 (c607 h st hn) (add 27 (c601 h st hn) (add 34 (c542 h st hn) (add 13 (c37 h) (add 9 (c585 h st hn) (add 10 (c115 h st) (add 2 (c114 h st) (add 11 (c609 h st hn) (add 17 (c63 h) (add 19 (c6 h) (add 26 (c365 h) (add 0 (c347 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c611 : Cut (flags t) 2199023255624 0 := propagate (add 27 (c601 h st hn) (add 1 (c596 h st hn) (add 9 (c585 h st hn) (add 10 (c115 h st) (add 2 (c114 h st) (add 34 (c542 h st hn) (add 20 (c608 h st hn) (add 13 (c37 h) (add 25 (c607 h st hn) (add 18 (c610 h st hn) (add 17 (c5 h) (add 19 (c7 h) (add 33 (c350 h) (add 0 (c407 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c612 : Cut (flags t) 2199023255560 0 := propagate (add 34 (c542 h st hn) (add 27 (c601 h st hn) (add 6 (c611 h st hn) (add 20 (c33 h) (add 13 (c30 h) (add 0 (c43 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c613 : Cut (flags t) 2199023263744 262208 := propagate (add 9 (c585 h st hn) (add 12 (c85 h) (add 34 (c542 h st hn) (add 3 (c612 h st hn) (add 1 (c87 h st) (add 2 (c114 h st) (add 20 (c252 h) (add 27 (c33 h) (add 10 (c377 h) (add 4 (c118 h st) (add 5 (c0 h) (add 11 (c123 h st) (add 26 (c86 h) (add 25 (c385 h) (add 17 (c147 h st) (add 19 (c7 h) (add 33 (c16 h) (add 0 (c426 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c614 : Cut (flags t) 2199158267936 33554432 := propagate (add 9 (c585 h st hn) (add 12 (c85 h) (add 10 (c377 h) (add 11 (c123 h st) (add 26 (c86 h) (add 17 (c147 h st) (add 4 (c118 h st) (add 3 (c612 h st hn) (add 1 (c87 h st) (add 2 (c114 h st) (add 33 (c428 h) (add 0 (c107 h st) (nil (flags t)))))))))))))) (by decide +kernel)
include hn in
private theorem c615 : Cut (flags t) 2199157876768 17282111070 := propagate (add 33 (c420 hn) (add 0 (c376 hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c616 : Cut (flags t) 2199023263744 64 := propagate (add 3 (c612 h st hn) (add 1 (c87 h st) (add 9 (c585 h st hn) (add 2 (c114 h st) (add 34 (c542 h st hn) (add 12 (c85 h) (add 20 (c252 h) (add 27 (c33 h) (add 26 (c86 h) (add 10 (c377 h) (add 4 (c118 h st) (add 25 (c385 h) (add 5 (c0 h) (add 17 (c147 h st) (add 11 (c123 h st) (add 18 (c613 h st hn) (add 19 (c614 h st hn) (add 0 (c615 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c617 : Cut (flags t) 2199023255552 33554496 := propagate (add 9 (c585 h st hn) (add 34 (c542 h st hn) (add 13 (c616 h st hn) (add 20 (c28 h) (add 19 (c59 h) (add 2 (c114 h st) (add 27 (c30 h) (add 17 (c57 h) (add 18 (c4 h) (add 11 (c201 h) (add 3 (c612 h st hn) (add 1 (c87 h st) (add 4 (c188 h) (add 0 (c93 h st) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c618 : Cut (flags t) 2199023255552 64 := propagate (add 3 (c612 h st hn) (add 9 (c585 h st hn) (add 2 (c114 h st) (add 34 (c542 h st hn) (add 13 (c616 h st hn) (add 27 (c30 h) (add 20 (c28 h) (add 26 (c86 h) (add 19 (c59 h) (add 17 (c57 h) (add 5 (c381 h) (add 18 (c4 h) (add 11 (c201 h) (add 25 (c617 h st hn) (add 4 (c385 h) (add 10 (c388 h) (add 0 (c148 h st) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c619 : Cut (flags t) 2199057074192 131072 := propagate (add 3 (c612 h st hn) (add 1 (c87 h st) (add 6 (c618 h st hn) (add 20 (c608 h st hn) (add 9 (c585 h st hn) (add 2 (c114 h st) (add 19 (c6 h) (add 12 (c25 h) (add 34 (c542 h st hn) (add 10 (c118 h st) (add 27 (c384 h) (add 13 (c37 h) (add 26 (c347 h) (add 0 (c366 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c620 : Cut (flags t) 2199057074176 131072 := propagate (add 3 (c612 h st hn) (add 1 (c87 h st) (add 6 (c618 h st hn) (add 20 (c608 h st hn) (add 9 (c585 h st hn) (add 2 (c114 h st) (add 19 (c6 h) (add 12 (c25 h) (add 5 (c84 h) (add 34 (c542 h st hn) (add 4 (c619 h st hn) (add 10 (c169 h) (add 33 (c218 h) (add 26 (c180 h) (add 27 (c347 h) (add 13 (c378 h) (add 0 (c386 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h hn in
private theorem c621 : Cut (flags t) 2199191814208 25838107198 := propagate (add 10 (c383 hn) (add 0 (c378 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c622 : Cut (flags t) 2199057072128 131072 := propagate (add 3 (c612 h st hn) (add 1 (c87 h st) (add 6 (c618 h st hn) (add 20 (c608 h st hn) (add 5 (c84 h) (add 9 (c585 h st hn) (add 2 (c114 h st) (add 34 (c542 h st hn) (add 19 (c6 h) (add 12 (c25 h) (add 11 (c620 h st hn) (add 4 (c189 h) (add 33 (c242 h) (add 26 (c180 h) (add 13 (c351 h) (add 27 (c347 h) (add 0 (c621 h hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c623 : Cut (flags t) 2199057072128 2048 := propagate (add 3 (c612 h st hn) (add 1 (c87 h st) (add 6 (c618 h st hn) (add 20 (c608 h st hn) (add 34 (c542 h st hn) (add 17 (c622 h st hn) (add 27 (c192 h) (add 13 (c37 h) (add 5 (c84 h) (add 9 (c585 h st hn) (add 4 (c189 h) (add 33 (c351 h) (add 0 (c218 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c624 : Cut (flags t) 2199057072128 0 := propagate (add 3 (c612 h st hn) (add 1 (c87 h st) (add 6 (c618 h st hn) (add 20 (c608 h st hn) (add 5 (c84 h) (add 9 (c585 h st hn) (add 34 (c542 h st hn) (add 17 (c622 h st hn) (add 27 (c192 h) (add 13 (c37 h) (add 12 (c85 h) (add 11 (c623 h st hn) (add 10 (c63 h) (add 4 (c118 h st) (add 26 (c352 h) (add 0 (c180 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include hn in
private theorem c625 : Cut (flags t) 2199090767936 25939153470 := propagate (add 10 (c356 hn) (add 0 (c355 hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c626 : Cut (flags t) 2199023527936 134217744 := propagate (add 12 (c85 h) (add 3 (c612 h st hn) (add 1 (c87 h st) (add 25 (c624 h st hn) (add 9 (c585 h st hn) (add 2 (c114 h st) (add 17 (c93 h st) (add 6 (c618 h st hn) (add 20 (c608 h st hn) (add 5 (c84 h) (add 34 (c542 h st hn) (add 26 (c103 h st) (add 33 (c267 h) (add 19 (c359 h) (add 0 (c625 hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c627 : Cut (flags t) 2199023265792 8690597904 := propagate (add 12 (c85 h) (add 3 (c612 h st hn) (add 1 (c87 h st) (add 9 (c585 h st hn) (add 2 (c114 h st) (add 17 (c93 h st) (add 6 (c618 h st hn) (add 5 (c84 h) (add 19 (c20 h) (add 0 (c107 h st) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c628 : Cut (flags t) 2199023527936 16 := propagate (add 3 (c612 h st hn) (add 1 (c87 h st) (add 25 (c624 h st hn) (add 9 (c585 h st hn) (add 2 (c114 h st) (add 17 (c93 h st) (add 6 (c618 h st hn) (add 20 (c608 h st hn) (add 5 (c84 h) (add 34 (c542 h st hn) (add 12 (c85 h) (add 27 (c626 h st hn) (add 26 (c86 h) (add 10 (c377 h) (add 33 (c627 h st hn) (add 19 (c243 h) (add 0 (c421 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c629 : Cut (flags t) 2207613454336 16 := propagate (add 3 (c612 h st hn) (add 1 (c87 h st) (add 6 (c618 h st hn) (add 20 (c608 h st hn) (add 34 (c542 h st hn) (add 13 (c628 h st hn) (add 27 (c37 h) (add 9 (c585 h st hn) (add 2 (c114 h st) (add 25 (c624 h st hn) (add 26 (c86 h) (add 12 (c97 h st) (add 10 (c378 h) (add 17 (c93 h st) (add 5 (c84 h) (add 19 (c243 h) (add 0 (c414 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c630 : Cut (flags t) 2199023519744 16 := propagate (add 25 (c624 h st hn) (add 3 (c612 h st hn) (add 1 (c87 h st) (add 6 (c618 h st hn) (add 20 (c608 h st hn) (add 5 (c84 h) (add 9 (c585 h st hn) (add 2 (c114 h st) (add 34 (c542 h st hn) (add 17 (c93 h st) (add 13 (c628 h st hn) (add 27 (c37 h) (add 26 (c86 h) (add 12 (c97 h st) (add 10 (c378 h) (add 33 (c629 h st hn) (add 19 (c20 h) (add 0 (c379 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c631 : Cut (flags t) 2199023519744 0 := propagate (add 25 (c624 h st hn) (add 3 (c612 h st hn) (add 1 (c87 h st) (add 6 (c618 h st hn) (add 20 (c608 h st hn) (add 5 (c84 h) (add 9 (c585 h st hn) (add 2 (c114 h st) (add 34 (c542 h st hn) (add 4 (c630 h st hn) (add 27 (c161 h) (add 17 (c188 h) (add 26 (c86 h) (add 10 (c145 h st) (add 13 (c377 h) (add 33 (c416 h) (add 19 (c375 h) (add 12 (c25 h) (add 0 (c380 hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include hn in
private theorem c632 : Cut (flags t) 2207747805248 17282116158 := propagate (add 10 (c417 hn) (add 0 (c418 hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c633 : Cut (flags t) 2199023517696 8192 := propagate (add 3 (c612 h st hn) (add 1 (c87 h st) (add 6 (c618 h st hn) (add 20 (c608 h st hn) (add 9 (c585 h st hn) (add 2 (c114 h st) (add 11 (c631 h st hn) (add 4 (c189 h) (add 5 (c84 h) (add 25 (c624 h st hn) (add 34 (c542 h st hn) (add 33 (c15 h) (add 19 (c243 h) (add 17 (c6 h) (add 26 (c26 h) (add 27 (c37 h) (add 12 (c413 h) (add 0 (c632 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h hn in
private theorem c634 : Cut (flags t) 2207613592640 17282112062 := propagate (add 27 (c393 hn) (add 0 (c232 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c635 : Cut (flags t) 2199023517696 0 := propagate (add 3 (c612 h st hn) (add 1 (c87 h st) (add 6 (c618 h st hn) (add 20 (c608 h st hn) (add 5 (c84 h) (add 9 (c585 h st hn) (add 2 (c114 h st) (add 34 (c542 h st hn) (add 25 (c624 h st hn) (add 11 (c631 h st hn) (add 4 (c189 h) (add 33 (c15 h) (add 26 (c26 h) (add 19 (c243 h) (add 17 (c6 h) (add 13 (c633 h st hn) (add 12 (c85 h) (add 10 (c131 h st) (add 0 (c634 h hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c636 : Cut (flags t) 2199023255552 33556480 := propagate (add 18 (c635 h st hn) (add 34 (c542 h st hn) (add 3 (c612 h st hn) (add 1 (c87 h st) (add 6 (c618 h st hn) (add 20 (c608 h st hn) (add 9 (c585 h st hn) (add 2 (c114 h st) (add 19 (c7 h) (add 33 (c350 h) (add 12 (c25 h) (add 4 (c13 h) (add 13 (c413 h) (add 27 (c161 h) (add 10 (c118 h st) (add 0 (c377 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c637 : Cut (flags t) 2199023255568 33554432 := propagate (add 11 (c636 h st hn) (add 18 (c635 h st hn) (add 34 (c542 h st hn) (add 3 (c612 h st hn) (add 1 (c87 h st) (add 6 (c618 h st hn) (add 20 (c608 h st hn) (add 9 (c585 h st hn) (add 2 (c114 h st) (add 19 (c7 h) (add 33 (c350 h) (add 12 (c25 h) (add 17 (c5 h) (add 27 (c161 h) (add 10 (c118 h st) (add 0 (c425 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c638 : Cut (flags t) 2199157474304 33554432 := propagate (add 4 (c637 h st hn) (add 11 (c636 h st hn) (add 9 (c585 h st hn) (add 2 (c114 h st) (add 3 (c612 h st hn) (add 1 (c87 h st) (add 6 (c618 h st hn) (add 20 (c608 h st hn) (add 18 (c635 h st hn) (add 17 (c5 h) (add 19 (c7 h) (add 26 (c359 h) (add 34 (c542 h st hn) (add 33 (c350 h) (add 12 (c25 h) (add 5 (c84 h) (add 13 (c377 h) (add 0 (c423 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c639 : Cut (flags t) 2199023255552 167772160 := propagate (add 4 (c637 h st hn) (add 11 (c636 h st hn) (add 9 (c585 h st hn) (add 2 (c114 h st) (add 3 (c612 h st hn) (add 1 (c87 h st) (add 6 (c618 h st hn) (add 20 (c608 h st hn) (add 18 (c635 h st hn) (add 17 (c5 h) (add 19 (c7 h) (add 26 (c359 h) (add 34 (c542 h st hn) (add 13 (c37 h) (add 0 (c103 h st) (nil (flags t))))))))))))))))) (by decide +kernel)
include h hn in
private theorem c640 : Cut (flags t) 2207748065344 17281848894 := propagate (add 13 (c427 hn) (add 0 (c378 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c641 : Cut (flags t) 2199023255552 33554432 := propagate (add 9 (c585 h st hn) (add 2 (c114 h st) (add 3 (c612 h st hn) (add 1 (c87 h st) (add 6 (c618 h st hn) (add 20 (c608 h st hn) (add 18 (c635 h st hn) (add 17 (c5 h) (add 19 (c7 h) (add 26 (c359 h) (add 34 (c542 h st hn) (add 33 (c350 h) (add 12 (c25 h) (add 5 (c84 h) (add 11 (c636 h st hn) (add 4 (c637 h st hn) (add 27 (c639 h st hn) (add 10 (c638 h st hn) (add 0 (c640 h hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c642 : Cut (flags t) 2199023255552 0 := propagate (add 34 (c542 h st hn) (add 9 (c585 h st hn) (add 2 (c114 h st) (add 3 (c612 h st hn) (add 1 (c87 h st) (add 6 (c618 h st hn) (add 5 (c84 h) (add 20 (c608 h st hn) (add 18 (c635 h st hn) (add 17 (c5 h) (add 19 (c7 h) (add 12 (c25 h) (add 33 (c350 h) (add 25 (c641 h st hn) (add 4 (c218 h) (add 27 (c74 h) (add 10 (c118 h st) (add 13 (c37 h) (add 0 (c408 h) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c643 : Cut (flags t) 8624680016 0 := propagate (add 41 (c642 h st hn) (add 5 (c231 h) (add 19 (c221 h) (add 0 (c212 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c644 : Cut (flags t) 33557520 17314086920 := propagate (add 41 (c642 h st hn) (add 13 (c40 h) (add 6 (c36 h) (add 20 (c41 h) (add 18 (c70 h) (add 17 (c185 h) (add 33 (c643 h st hn) (add 5 (c181 h) (add 19 (c172 h) (add 12 (c171 h) (add 26 (c179 h) (add 0 (c24 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c645 : Cut (flags t) 33557520 134217736 := propagate (add 41 (c642 h st hn) (add 34 (c644 h st hn) (add 13 (c77 h) (add 6 (c76 h) (add 0 (c31 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c646 : Cut (flags t) 134218752 17179869256 := propagate (add 41 (c642 h st hn) (add 1 (c87 h st) (add 13 (c32 h) (add 0 (c295 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c647 : Cut (flags t) 33557520 8 := propagate (add 41 (c642 h st hn) (add 1 (c87 h st) (add 27 (c645 h st hn) (add 34 (c78 h) (add 26 (c11 h) (add 6 (c646 h st hn) (add 13 (c71 h) (add 20 (c39 h) (add 9 (c208 h) (add 19 (c10 h) (add 5 (c212 h) (add 33 (c231 h) (add 12 (c200 h) (add 0 (c24 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c648 : Cut (flags t) 167774288 8 := propagate (add 41 (c642 h st hn) (add 26 (c11 h) (add 34 (c78 h) (add 10 (c647 h st hn) (add 1 (c87 h st) (add 13 (c71 h) (add 20 (c39 h) (add 9 (c208 h) (add 17 (c57 h) (add 19 (c10 h) (add 5 (c148 h st) (add 0 (c212 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c649 : Cut (flags t) 167774224 8 := propagate (add 41 (c642 h st hn) (add 1 (c87 h st) (add 34 (c78 h) (add 6 (c648 h st hn) (add 13 (c32 h) (add 20 (c35 h) (add 9 (c56 h) (add 2 (c252 h) (add 0 (c114 h st) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c650 : Cut (flags t) 33556496 17179869192 := propagate (add 41 (c642 h st hn) (add 27 (c649 h st hn) (add 10 (c647 h st hn) (add 13 (c40 h) (add 6 (c36 h) (add 20 (c41 h) (add 9 (c56 h) (add 17 (c185 h) (add 12 (c118 h st) (add 19 (c164 h) (add 26 (c168 h) (add 5 (c212 h) (add 0 (c183 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c651 : Cut (flags t) 33556496 8 := propagate (add 41 (c642 h st hn) (add 27 (c649 h st hn) (add 34 (c650 h st hn) (add 13 (c77 h) (add 6 (c76 h) (add 0 (c31 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c652 : Cut (flags t) 0 134225920 := propagate (add 41 (c642 h st hn) (add 6 (c31 h) (add 20 (c38 h) (add 34 (c40 h) (add 0 (c42 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c653 : Cut (flags t) 33556504 0 := propagate (add 41 (c642 h st hn) (add 10 (c62 h) (add 9 (c115 h st) (add 12 (c558 h st) (add 13 (c3 h) (add 27 (c652 h st hn) (add 34 (c78 h) (add 6 (c199 h) (add 0 (c32 h) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c654 : Cut (flags t) 33556496 0 := propagate (add 3 (c651 h st hn) (add 0 (c653 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c655 : Cut (flags t) 167774216 0 := propagate (add 41 (c642 h st hn) (add 34 (c78 h) (add 6 (c199 h) (add 13 (c32 h) (add 20 (c35 h) (add 9 (c56 h) (add 2 (c114 h st) (add 10 (c115 h st) (add 1 (c252 h) (add 0 (c50 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c656 : Cut (flags t) 33560584 0 := propagate (add 41 (c642 h st hn) (add 27 (c655 h st hn) (add 13 (c652 h st hn) (add 34 (c77 h) (add 20 (c41 h) (add 9 (c56 h) (add 10 (c115 h st) (add 6 (c36 h) (add 2 (c55 h) (add 19 (c164 h) (add 33 (c210 h) (add 5 (c212 h) (add 18 (c163 h) (add 17 (c170 h) (add 0 (c4 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c657 : Cut (flags t) 33556488 524288 := propagate (add 41 (c642 h st hn) (add 12 (c656 h st hn) (add 27 (c655 h st hn) (add 13 (c652 h st hn) (add 34 (c77 h) (add 20 (c41 h) (add 9 (c56 h) (add 10 (c115 h st) (add 6 (c36 h) (add 2 (c55 h) (add 4 (c654 h st hn) (add 5 (c212 h) (add 18 (c129 h st) (add 17 (c4 h) (add 26 (c138 h st) (add 0 (c178 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c658 : Cut (flags t) 33687560 0 := propagate (add 41 (c642 h st hn) (add 19 (c657 h st hn) (add 27 (c655 h st hn) (add 13 (c652 h st hn) (add 34 (c77 h) (add 20 (c41 h) (add 9 (c56 h) (add 10 (c115 h st) (add 6 (c36 h) (add 18 (c173 h) (add 33 (c220 h) (add 0 (c172 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c659 : Cut (flags t) 33556488 0 := propagate (add 41 (c642 h st hn) (add 27 (c655 h st hn) (add 13 (c652 h st hn) (add 34 (c77 h) (add 6 (c36 h) (add 20 (c41 h) (add 9 (c56 h) (add 10 (c115 h st) (add 19 (c657 h st hn) (add 17 (c658 h st hn) (add 26 (c165 h) (add 33 (c64 h) (add 18 (c186 h) (add 0 (c172 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c660 : Cut (flags t) 35137600 131072 := propagate (add 12 (c164 h) (add 9 (c56 h) (add 34 (c77 h) (add 3 (c659 h st hn) (add 4 (c654 h st hn) (add 1 (c87 h st) (add 10 (c169 h) (add 27 (c185 h) (add 26 (c11 h) (add 18 (c75 h) (add 5 (c156 h st) (add 33 (c172 h) (add 0 (c218 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c661 : Cut (flags t) 35137600 0 := propagate (add 41 (c642 h st hn) (add 9 (c56 h) (add 34 (c77 h) (add 3 (c659 h st hn) (add 4 (c654 h st hn) (add 1 (c87 h st) (add 10 (c169 h) (add 2 (c88 h st) (add 12 (c164 h) (add 17 (c660 h st hn) (add 27 (c57 h) (add 18 (c173 h) (add 26 (c175 h) (add 33 (c172 h) (add 5 (c218 h) (add 0 (c219 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c662 : Cut (flags t) 8624678976 0 := propagate (add 41 (c642 h st hn) (add 18 (c173 h) (add 19 (c661 h st hn) (add 5 (c212 h) (add 9 (c56 h) (add 3 (c659 h st hn) (add 4 (c654 h st hn) (add 1 (c87 h st) (add 10 (c169 h) (add 2 (c88 h st) (add 12 (c210 h) (add 26 (c230 h) (add 0 (c137 h st) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c663 : Cut (flags t) 8192 8791786496 := propagate (add 41 (c642 h st hn) (add 12 (c24 h) (add 0 (c168 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c664 : Cut (flags t) 101853280 25904809502 := propagate (add 41 (c642 h st hn) (add 12 (c177 hn) (add 0 (c182 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c665 : Cut (flags t) 34744384 0 := propagate (add 41 (c642 h st hn) (add 19 (c661 h st hn) (add 5 (c212 h) (add 9 (c56 h) (add 34 (c77 h) (add 3 (c659 h st hn) (add 4 (c654 h st hn) (add 1 (c87 h st) (add 10 (c169 h) (add 2 (c88 h st) (add 27 (c57 h) (add 18 (c173 h) (add 33 (c662 h st hn) (add 26 (c663 h st hn) (add 0 (c664 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c666 : Cut (flags t) 34613312 0 := propagate (add 4 (c654 h st hn) (add 3 (c659 h st hn) (add 2 (c88 h st) (add 9 (c56 h) (add 19 (c661 h st hn) (add 17 (c665 h st hn) (add 27 (c185 h) (add 18 (c4 h) (add 0 (c75 h) (nil (flags t))))))))))) (by decide +kernel)
include h st in
private theorem c667 : Cut (flags t) 2048 1703960 := propagate (add 2 (c88 h st) (add 1 (c87 h st) (add 9 (c6 h) (add 0 (c94 h st) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c668 : Cut (flags t) 33564736 524288 := propagate (add 41 (c642 h st hn) (add 34 (c77 h) (add 20 (c666 h st hn) (add 27 (c41 h) (add 26 (c11 h) (add 3 (c659 h st hn) (add 4 (c654 h st hn) (add 1 (c87 h st) (add 10 (c169 h) (add 2 (c88 h st) (add 17 (c667 h st) (add 18 (c192 h) (add 9 (c7 h) (add 12 (c102 h st) (add 33 (c24 h) (add 5 (c21 h) (add 0 (c255 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c669 : Cut (flags t) 33696320 0 := propagate (add 41 (c642 h st hn) (add 19 (c668 h st hn) (add 34 (c77 h) (add 20 (c666 h st hn) (add 27 (c41 h) (add 26 (c11 h) (add 4 (c654 h st hn) (add 3 (c659 h st hn) (add 2 (c88 h st) (add 1 (c87 h st) (add 33 (c108 h st) (add 5 (c236 h) (add 0 (c259 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c670 : Cut (flags t) 8623630400 0 := propagate (add 41 (c642 h st hn) (add 19 (c668 h st hn) (add 34 (c77 h) (add 20 (c666 h st hn) (add 27 (c41 h) (add 3 (c659 h st hn) (add 4 (c654 h st hn) (add 5 (c218 h) (add 0 (c259 h) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c671 : Cut (flags t) 168437856 25838224926 := propagate (add 41 (c642 h st hn) (add 12 (c196 hn) (add 0 (c195 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c672 : Cut (flags t) 168437824 25838224926 := propagate (add 41 (c642 h st hn) (add 5 (c671 h st hn) (add 12 (c23 h) (add 0 (c191 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c673 : Cut (flags t) 33695808 0 := propagate (add 41 (c642 h st hn) (add 19 (c668 h st hn) (add 34 (c77 h) (add 20 (c666 h st hn) (add 27 (c41 h) (add 26 (c11 h) (add 3 (c659 h st hn) (add 4 (c654 h st hn) (add 1 (c87 h st) (add 10 (c169 h) (add 2 (c88 h st) (add 18 (c192 h) (add 9 (c669 h st hn) (add 33 (c670 h st hn) (add 0 (c672 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c674 : Cut (flags t) 34351168 67114524 := propagate (add 41 (c642 h st hn) (add 5 (c136 h st) (add 33 (c23 h) (add 0 (c218 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c675 : Cut (flags t) 33564736 0 := propagate (add 41 (c642 h st hn) (add 3 (c659 h st hn) (add 4 (c654 h st hn) (add 1 (c87 h st) (add 10 (c169 h) (add 2 (c88 h st) (add 34 (c77 h) (add 20 (c666 h st hn) (add 27 (c41 h) (add 26 (c11 h) (add 19 (c668 h st hn) (add 17 (c673 h st hn) (add 18 (c193 h) (add 9 (c94 h st) (add 12 (c197 h) (add 0 (c674 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c676 : Cut (flags t) 33556544 0 := propagate (add 41 (c642 h st hn) (add 4 (c654 h st hn) (add 3 (c659 h st hn) (add 2 (c88 h st) (add 1 (c87 h st) (add 13 (c675 h st hn) (add 27 (c652 h st hn) (add 34 (c78 h) (add 20 (c39 h) (add 9 (c208 h) (add 17 (c57 h) (add 0 (c94 h st) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c677 : Cut (flags t) 33554432 88 := propagate (add 41 (c642 h st hn) (add 34 (c452 h) (add 27 (c385 h) (add 0 (c36 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c678 : Cut (flags t) 33556480 0 := propagate (add 4 (c654 h st hn) (add 3 (c659 h st hn) (add 6 (c676 h st hn) (add 0 (c677 h st hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c679 : Cut (flags t) 0 134217794 := propagate (add 41 (c642 h st hn) (add 13 (c652 h st hn) (add 20 (c34 h) (add 9 (c56 h) (add 2 (c252 h) (add 0 (c114 h st) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c680 : Cut (flags t) 33554432 66 := propagate (add 41 (c642 h st hn) (add 27 (c679 h st hn) (add 34 (c78 h) (add 13 (c32 h) (add 20 (c35 h) (add 9 (c56 h) (add 2 (c252 h) (add 0 (c114 h st) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c681 : Cut (flags t) 169353216 512 := propagate (add 41 (c642 h st hn) (add 11 (c678 h st hn) (add 34 (c78 h) (add 18 (c176 h) (add 26 (c11 h) (add 12 (c164 h) (add 33 (c216 h) (add 5 (c23 h) (add 10 (c194 h) (add 0 (c123 h st) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c682 : Cut (flags t) 168828992 512 := propagate (add 41 (c642 h st hn) (add 34 (c78 h) (add 11 (c678 h st hn) (add 18 (c176 h) (add 19 (c681 h st hn) (add 5 (c212 h) (add 33 (c163 h) (add 10 (c263 h) (add 12 (c264 h) (add 0 (c254 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st in
private theorem c683 : Cut (flags t) 167772160 1573376 := propagate (add 2 (c114 h st) (add 17 (c6 h) (add 18 (c7 h) (add 0 (c192 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c684 : Cut (flags t) 34349056 67241480 := propagate (add 1 (c87 h st) (add 11 (c678 h st hn) (add 4 (c189 h) (add 2 (c114 h st) (add 6 (c680 h st hn) (add 12 (c197 h) (add 5 (c123 h st) (add 0 (c139 h st) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c685 : Cut (flags t) 168042496 520 := propagate (add 41 (c642 h st hn) (add 1 (c87 h st) (add 6 (c680 h st hn) (add 20 (c682 h st hn) (add 19 (c683 h st) (add 26 (c11 h) (add 11 (c678 h st hn) (add 17 (c192 h) (add 10 (c684 h st hn) (add 12 (c298 h) (add 33 (c194 h) (add 0 (c242 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c686 : Cut (flags t) 167781376 520 := propagate (add 41 (c642 h st hn) (add 1 (c87 h st) (add 6 (c680 h st hn) (add 20 (c682 h st hn) (add 18 (c685 h st hn) (add 17 (c193 h) (add 19 (c683 h st) (add 26 (c11 h) (add 12 (c298 h) (add 33 (c194 h) (add 4 (c257 h) (add 5 (c258 h) (add 0 (c218 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c687 : Cut (flags t) 33554432 17180136960 := propagate (add 11 (c678 h st hn) (add 4 (c118 h st) (add 33 (c254 h) (add 0 (c14 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c688 : Cut (flags t) 167780352 520 := propagate (add 34 (c78 h) (add 1 (c87 h st) (add 6 (c680 h st hn) (add 11 (c678 h st hn) (add 2 (c114 h st) (add 20 (c682 h st hn) (add 19 (c683 h st) (add 18 (c685 h st hn) (add 17 (c193 h) (add 10 (c686 h st hn) (add 12 (c687 h st hn) (add 33 (c167 h) (add 5 (c191 h) (add 0 (c260 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c689 : Cut (flags t) 167780352 1032 := propagate (add 41 (c642 h st hn) (add 9 (c688 h st hn) (add 12 (c3 h) (add 26 (c11 h) (add 34 (c78 h) (add 1 (c87 h st) (add 6 (c680 h st hn) (add 11 (c678 h st hn) (add 4 (c155 h st) (add 33 (c254 h) (add 2 (c88 h st) (add 18 (c14 h) (add 19 (c24 h) (add 17 (c192 h) (add 0 (c109 h st) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c690 : Cut (flags t) 8624013824 40 := propagate (add 1 (c87 h st) (add 6 (c680 h st hn) (add 2 (c236 h) (add 4 (c218 h) (add 0 (c1 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c691 : Cut (flags t) 167780352 8 := propagate (add 41 (c642 h st hn) (add 26 (c11 h) (add 1 (c87 h st) (add 6 (c680 h st hn) (add 9 (c688 h st hn) (add 20 (c56 h) (add 12 (c3 h) (add 10 (c689 h st hn) (add 33 (c194 h) (add 19 (c256 h) (add 5 (c690 h st hn) (add 18 (c261 h) (add 17 (c258 h) (add 0 (c193 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c692 : Cut (flags t) 8759018080 17247647774 := propagate (add 41 (c642 h st hn) (add 10 (c262 hn) (add 0 (c254 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c693 : Cut (flags t) 167772160 8 := propagate (add 41 (c642 h st hn) (add 1 (c87 h st) (add 6 (c680 h st hn) (add 11 (c678 h st hn) (add 34 (c78 h) (add 26 (c11 h) (add 13 (c691 h st hn) (add 20 (c39 h) (add 9 (c208 h) (add 2 (c55 h) (add 19 (c10 h) (add 17 (c57 h) (add 18 (c198 h) (add 5 (c212 h) (add 33 (c163 h) (add 4 (c73 h) (add 12 (c99 h st) (add 0 (c692 h st hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c694 : Cut (flags t) 33817088 8 := propagate (add 41 (c642 h st hn) (add 1 (c87 h st) (add 6 (c680 h st hn) (add 27 (c693 h st hn) (add 13 (c652 h st hn) (add 20 (c56 h) (add 34 (c41 h) (add 4 (c76 h) (add 2 (c88 h st) (add 33 (c19 h) (add 5 (c284 h) (add 12 (c3 h) (add 11 (c678 h st hn) (add 19 (c270 h) (add 17 (c283 h) (add 26 (c109 h st) (add 10 (c286 h) (add 0 (c290 h) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c695 : Cut (flags t) 33554944 8 := propagate (add 41 (c642 h st hn) (add 27 (c693 h st hn) (add 13 (c652 h st hn) (add 1 (c87 h st) (add 6 (c680 h st hn) (add 11 (c678 h st hn) (add 20 (c56 h) (add 12 (c3 h) (add 34 (c41 h) (add 33 (c19 h) (add 4 (c76 h) (add 2 (c88 h st) (add 18 (c694 h st hn) (add 19 (c276 h) (add 17 (c275 h) (add 26 (c24 h) (add 10 (c287 h) (add 0 (c286 h) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h in
private theorem c696 : Cut (flags t) 1056832 264192 := propagate (add 34 (c42 h) (add 0 (c176 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c697 : Cut (flags t) 17214088288 8725469726 := propagate (add 41 (c642 h st hn) (add 26 (c277 hn) (add 0 (c289 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c698 : Cut (flags t) 33554432 8590200840 := propagate (add 41 (c642 h st hn) (add 9 (c695 h st hn) (add 2 (c114 h st) (add 27 (c693 h st hn) (add 13 (c652 h st hn) (add 1 (c87 h st) (add 6 (c680 h st hn) (add 11 (c678 h st hn) (add 20 (c696 h) (add 34 (c41 h) (add 19 (c7 h) (add 17 (c5 h) (add 4 (c76 h) (add 5 (c284 h) (add 10 (c123 h st) (add 0 (c697 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c699 : Cut (flags t) 17214219360 8725338654 := propagate (add 41 (c642 h st hn) (add 26 (c279 hn) (add 0 (c290 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c700 : Cut (flags t) 17213947904 8589938696 := propagate (add 41 (c642 h st hn) (add 1 (c87 h st) (add 9 (c695 h st hn) (add 11 (c678 h st hn) (add 18 (c698 h st hn) (add 4 (c189 h) (add 2 (c114 h st) (add 27 (c693 h st hn) (add 13 (c652 h st hn) (add 6 (c680 h st hn) (add 5 (c284 h) (add 20 (c42 h) (add 17 (c283 h) (add 10 (c123 h st) (add 0 (c699 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c701 : Cut (flags t) 34865152 8 := propagate (add 27 (c693 h st hn) (add 1 (c87 h st) (add 6 (c680 h st hn) (add 17 (c185 h) (add 0 (c173 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c702 : Cut (flags t) 33554432 8589938696 := propagate (add 41 (c642 h st hn) (add 27 (c693 h st hn) (add 18 (c698 h st hn) (add 20 (c701 h st hn) (add 34 (c41 h) (add 19 (c270 h) (add 0 (c700 h st hn) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c703 : Cut (flags t) 33554432 17179869192 := propagate (add 41 (c642 h st hn) (add 27 (c693 h st hn) (add 13 (c652 h st hn) (add 1 (c87 h st) (add 6 (c680 h st hn) (add 11 (c678 h st hn) (add 20 (c41 h) (add 18 (c176 h) (add 17 (c185 h) (add 0 (c173 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c704 : Cut (flags t) 33816576 8 := propagate (add 41 (c642 h st hn) (add 34 (c703 h st hn) (add 33 (c19 h) (add 12 (c702 h st hn) (add 1 (c87 h st) (add 6 (c680 h st hn) (add 20 (c42 h) (add 5 (c284 h) (add 4 (c76 h) (add 9 (c695 h st hn) (add 2 (c114 h st) (add 27 (c693 h st hn) (add 13 (c652 h st hn) (add 11 (c678 h st hn) (add 19 (c270 h) (add 17 (c283 h) (add 26 (c291 h) (add 10 (c197 h) (add 0 (c281 hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c705 : Cut (flags t) 33554432 8 := propagate (add 11 (c678 h st hn) (add 1 (c87 h st) (add 6 (c680 h st hn) (add 9 (c695 h st hn) (add 2 (c114 h st) (add 34 (c703 h st hn) (add 33 (c19 h) (add 20 (c42 h) (add 12 (c702 h st hn) (add 18 (c704 h st hn) (add 19 (c278 h) (add 0 (c7 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st in
private theorem c706 : Cut (flags t) 12288 8591247360 := propagate (add 9 (c3 h) (add 19 (c278 h) (add 2 (c114 h st) (add 0 (c7 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c707 : Cut (flags t) 17213423616 1310720 := propagate (add 41 (c642 h st hn) (add 27 (c78 h) (add 13 (c652 h st hn) (add 33 (c19 h) (add 3 (c705 h st hn) (add 11 (c678 h st hn) (add 6 (c34 h) (add 17 (c275 h) (add 5 (c284 h) (add 12 (c706 h st) (add 10 (c558 h st) (add 9 (c124 h st) (add 26 (c288 h) (add 19 (c276 h) (add 0 (c24 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c708 : Cut (flags t) 17213423616 262144 := propagate (add 41 (c642 h st hn) (add 3 (c705 h st hn) (add 11 (c678 h st hn) (add 33 (c19 h) (add 27 (c78 h) (add 13 (c652 h st hn) (add 20 (c707 h st hn) (add 6 (c42 h) (add 9 (c56 h) (add 19 (c303 h) (add 2 (c114 h st) (add 5 (c292 h) (add 12 (c164 h) (add 0 (c124 h st) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c709 : Cut (flags t) 33554432 17179877376 := propagate (add 41 (c642 h st hn) (add 3 (c705 h st hn) (add 27 (c652 h st hn) (add 6 (c32 h) (add 0 (c199 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c710 : Cut (flags t) 33554432 262144 := propagate (add 41 (c642 h st hn) (add 3 (c705 h st hn) (add 11 (c678 h st hn) (add 34 (c708 h st hn) (add 13 (c709 h st hn) (add 20 (c176 h) (add 6 (c35 h) (add 27 (c41 h) (add 0 (c199 h) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c711 : Cut (flags t) 33554432 17180917760 := propagate (add 41 (c642 h st hn) (add 3 (c705 h st hn) (add 6 (c35 h) (add 27 (c41 h) (add 0 (c199 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c712 : Cut (flags t) 167772160 17179869184 := propagate (add 41 (c642 h st hn) (add 3 (c705 h st hn) (add 13 (c709 h st hn) (add 20 (c711 h st hn) (add 9 (c56 h) (add 10 (c115 h st) (add 11 (c678 h st hn) (add 26 (c11 h) (add 19 (c681 h st hn) (add 12 (c298 h) (add 5 (c21 h) (add 0 (c124 h st) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c713 : Cut (flags t) 35398728 25904159286 := propagate (add 41 (c642 h st hn) (add 26 (c184 hn) (add 0 (c165 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c714 : Cut (flags t) 33554432 17179873280 := propagate (add 41 (c642 h st hn) (add 13 (c709 h st hn) (add 20 (c711 h st hn) (add 9 (c56 h) (add 18 (c710 h st hn) (add 11 (c678 h st hn) (add 3 (c705 h st hn) (add 10 (c115 h st) (add 27 (c712 h st hn) (add 6 (c36 h) (add 1 (c318 h) (add 4 (c189 h) (add 2 (c9 h) (add 17 (c173 h) (add 5 (c124 h st) (add 19 (c212 h) (add 33 (c243 h) (add 0 (c713 h st hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c715 : Cut (flags t) 33554432 17179869184 := propagate (add 41 (c642 h st hn) (add 18 (c710 h st hn) (add 3 (c705 h st hn) (add 11 (c678 h st hn) (add 13 (c709 h st hn) (add 20 (c711 h st hn) (add 9 (c56 h) (add 10 (c115 h st) (add 27 (c712 h st hn) (add 6 (c36 h) (add 12 (c714 h st hn) (add 19 (c164 h) (add 33 (c167 h) (add 5 (c212 h) (add 0 (c217 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c716 : Cut (flags t) 33558528 0 := propagate (add 41 (c642 h st hn) (add 34 (c715 h st hn) (add 33 (c19 h) (add 18 (c710 h st hn) (add 20 (c58 h) (add 27 (c78 h) (add 6 (c34 h) (add 5 (c284 h) (add 13 (c652 h st hn) (add 19 (c270 h) (add 3 (c705 h st hn) (add 9 (c3 h) (add 10 (c282 h) (add 0 (c115 h st) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c717 : Cut (flags t) 33554432 0 := propagate (add 41 (c642 h st hn) (add 11 (c678 h st hn) (add 3 (c705 h st hn) (add 18 (c710 h st hn) (add 34 (c715 h st hn) (add 33 (c19 h) (add 27 (c78 h) (add 20 (c58 h) (add 19 (c270 h) (add 13 (c652 h st hn) (add 6 (c34 h) (add 5 (c284 h) (add 12 (c716 h st hn) (add 10 (c558 h st) (add 9 (c124 h st) (add 0 (c280 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c718 : Cut (flags t) 17180665448 0 := propagate (add 25 (c717 h st hn) (add 27 (c293 h) (add 17 (c271 h) (add 0 (c273 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c719 : Cut (flags t) 17180402280 4096 := propagate (add 25 (c717 h st hn) (add 41 (c642 h st hn) (add 11 (c77 h) (add 2 (c125 h st) (add 20 (c56 h) (add 10 (c558 h st) (add 27 (c293 h) (add 4 (c76 h) (add 1 (c318 h) (add 18 (c718 h st hn) (add 33 (c12 h) (add 26 (c326 h) (add 17 (c320 h) (add 0 (c316 hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c720 : Cut (flags t) 17180402216 4096 := propagate (add 41 (c642 h st hn) (add 25 (c717 h st hn) (add 20 (c56 h) (add 10 (c558 h st) (add 11 (c77 h) (add 2 (c125 h st) (add 6 (c719 h st hn) (add 27 (c34 h) (add 1 (c297 h) (add 26 (c203 h) (add 4 (c146 h st) (add 0 (c90 h st) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c721 : Cut (flags t) 17180402184 4160 := propagate (add 41 (c642 h st hn) (add 25 (c717 h st hn) (add 5 (c720 h st hn) (add 20 (c56 h) (add 10 (c558 h st) (add 27 (c34 h) (add 26 (c203 h) (add 33 (c300 h) (add 4 (c321 h) (add 1 (c146 h st) (add 2 (c119 h st) (add 0 (c236 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c722 : Cut (flags t) 17180402184 4096 := propagate (add 25 (c717 h st hn) (add 41 (c642 h st hn) (add 10 (c558 h st) (add 11 (c77 h) (add 20 (c56 h) (add 5 (c720 h st hn) (add 6 (c721 h st hn) (add 27 (c293 h) (add 4 (c76 h) (add 33 (c284 h) (add 1 (c318 h) (add 2 (c236 h) (add 18 (c53 h) (add 17 (c319 h) (add 26 (c325 h) (add 0 (c315 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c723 : Cut (flags t) 25770468424 135535158 := propagate (add 41 (c642 h st hn) (add 25 (c717 h st hn) (add 26 (c317 hn) (add 0 (c327 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c724 : Cut (flags t) 17180401736 4096 := propagate (add 41 (c642 h st hn) (add 9 (c722 h st hn) (add 4 (c117 h st) (add 11 (c77 h) (add 5 (c124 h st) (add 2 (c114 h st) (add 10 (c558 h st) (add 27 (c293 h) (add 33 (c284 h) (add 20 (c42 h) (add 1 (c318 h) (add 18 (c242 h) (add 17 (c5 h) (add 0 (c723 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c725 : Cut (flags t) 17314096128 8589938688 := propagate (add 41 (c642 h st hn) (add 26 (c300 h) (add 0 (c203 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c726 : Cut (flags t) 17180401672 4096 := propagate (add 41 (c642 h st hn) (add 10 (c558 h st) (add 11 (c77 h) (add 9 (c722 h st hn) (add 2 (c114 h st) (add 5 (c124 h st) (add 4 (c117 h st) (add 6 (c724 h st hn) (add 20 (c292 h) (add 33 (c321 h) (add 27 (c34 h) (add 0 (c725 h st hn) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c727 : Cut (flags t) 134225928 530432 := propagate (add 41 (c642 h st hn) (add 10 (c558 h st) (add 26 (c203 h) (add 9 (c256 h) (add 5 (c21 h) (add 0 (c124 h st) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c728 : Cut (flags t) 17179877384 4608 := propagate (add 41 (c642 h st hn) (add 19 (c726 h st hn) (add 10 (c558 h st) (add 11 (c77 h) (add 2 (c114 h st) (add 5 (c124 h st) (add 4 (c117 h st) (add 33 (c22 h) (add 6 (c321 h) (add 20 (c42 h) (add 18 (c132 h st) (add 0 (c7 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c729 : Cut (flags t) 17179877384 4128 := propagate (add 41 (c642 h st hn) (add 25 (c717 h st hn) (add 11 (c77 h) (add 19 (c726 h st hn) (add 27 (c727 h st hn) (add 9 (c728 h st hn) (add 20 (c56 h) (add 6 (c34 h) (add 10 (c558 h st) (add 26 (c21 h) (add 33 (c22 h) (add 18 (c312 h) (add 17 (c271 h) (add 0 (c323 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c730 : Cut (flags t) 25769811976 4096 := propagate (add 41 (c642 h st hn) (add 25 (c717 h st hn) (add 5 (c729 h st hn) (add 11 (c77 h) (add 19 (c726 h st hn) (add 27 (c727 h st hn) (add 9 (c728 h st hn) (add 20 (c56 h) (add 6 (c34 h) (add 10 (c558 h st) (add 18 (c312 h) (add 17 (c271 h) (add 0 (c313 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c731 : Cut (flags t) 17179877384 4096 := propagate (add 25 (c717 h st hn) (add 41 (c642 h st hn) (add 11 (c77 h) (add 19 (c726 h st hn) (add 27 (c727 h st hn) (add 9 (c728 h st hn) (add 20 (c56 h) (add 6 (c34 h) (add 4 (c76 h) (add 33 (c730 h st hn) (add 18 (c12 h) (add 0 (c270 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c732 : Cut (flags t) 17179869184 8590459392 := propagate (add 41 (c642 h st hn) (add 2 (c114 h st) (add 18 (c270 h) (add 20 (c303 h) (add 0 (c7 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c733 : Cut (flags t) 25770210376 135793206 := propagate (add 41 (c642 h st hn) (add 25 (c717 h st hn) (add 26 (c314 hn) (add 0 (c324 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c734 : Cut (flags t) 17179877384 1572864 := propagate (add 41 (c642 h st hn) (add 12 (c731 h st hn) (add 9 (c3 h) (add 33 (c732 h st hn) (add 10 (c115 h st) (add 27 (c298 h) (add 2 (c114 h st) (add 11 (c77 h) (add 6 (c34 h) (add 18 (c7 h) (add 17 (c6 h) (add 4 (c76 h) (add 1 (c318 h) (add 5 (c81 h) (add 0 (c733 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c735 : Cut (flags t) 17179877384 524288 := propagate (add 25 (c717 h st hn) (add 12 (c731 h st hn) (add 9 (c3 h) (add 10 (c115 h st) (add 2 (c114 h st) (add 33 (c732 h st hn) (add 20 (c734 h st hn) (add 6 (c42 h) (add 18 (c58 h) (add 1 (c252 h) (add 17 (c4 h) (add 5 (c322 h) (add 4 (c321 h) (add 26 (c146 h st) (add 0 (c285 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c736 : Cut (flags t) 17179877384 0 := propagate (add 41 (c642 h st hn) (add 25 (c717 h st hn) (add 11 (c77 h) (add 12 (c731 h st hn) (add 9 (c3 h) (add 2 (c114 h st) (add 10 (c115 h st) (add 27 (c298 h) (add 19 (c735 h st hn) (add 20 (c164 h) (add 6 (c34 h) (add 1 (c318 h) (add 5 (c191 h) (add 33 (c81 h) (add 18 (c278 h) (add 17 (c271 h) (add 0 (c274 h) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c737 : Cut (flags t) 17315666984 8657445460 := propagate (add 25 (c717 h st hn) (add 41 (c642 h st hn) (add 1 (c307 hn) (add 0 (c98 h st) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c738 : Cut (flags t) 17180397576 0 := propagate (add 41 (c642 h st hn) (add 13 (c736 h st hn) (add 27 (c652 h st hn) (add 6 (c293 h) (add 20 (c29 h) (add 17 (c57 h) (add 18 (c58 h) (add 9 (c10 h) (add 2 (c114 h st) (add 10 (c115 h st) (add 11 (c304 h) (add 5 (c292 h) (add 26 (c310 h) (add 33 (c342 h) (add 4 (c309 h) (add 0 (c737 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st in
private theorem c739 : Cut (flags t) 0 918016 := propagate (add 2 (c114 h st) (add 0 (c4 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c740 : Cut (flags t) 8725206554 0 := propagate (add 25 (c717 h st hn) (add 26 (c345 h) (add 0 (c146 h st) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c741 : Cut (flags t) 8725205512 68 := propagate (add 25 (c717 h st hn) (add 1 (c339 h) (add 10 (c144 h st) (add 4 (c90 h st) (add 0 (c740 h st hn) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c742 : Cut (flags t) 17179873288 0 := propagate (add 25 (c717 h st hn) (add 41 (c642 h st hn) (add 13 (c736 h st hn) (add 27 (c652 h st hn) (add 6 (c293 h) (add 20 (c29 h) (add 17 (c57 h) (add 18 (c58 h) (add 19 (c738 h st hn) (add 33 (c303 h) (add 9 (c739 h st) (add 2 (c741 h st hn) (add 10 (c116 h st) (add 5 (c340 h) (add 4 (c321 h) (add 11 (c341 h) (add 26 (c346 h) (add 0 (c143 h st) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c743 : Cut (flags t) 17179869208 524288 := propagate (add 41 (c642 h st hn) (add 25 (c717 h st hn) (add 12 (c742 h st hn) (add 13 (c736 h st hn) (add 27 (c652 h st hn) (add 6 (c293 h) (add 20 (c29 h) (add 33 (c303 h) (add 11 (c330 h) (add 18 (c58 h) (add 17 (c57 h) (add 9 (c739 h st) (add 10 (c558 h st) (add 2 (c119 h st) (add 26 (c60 h) (add 1 (c339 h) (add 0 (c146 h st) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c744 : Cut (flags t) 17179869192 524288 := propagate (add 25 (c717 h st hn) (add 41 (c642 h st hn) (add 12 (c742 h st hn) (add 10 (c558 h st) (add 13 (c736 h st hn) (add 27 (c652 h st hn) (add 6 (c293 h) (add 20 (c29 h) (add 17 (c57 h) (add 18 (c58 h) (add 33 (c303 h) (add 9 (c739 h st) (add 11 (c330 h) (add 4 (c743 h st hn) (add 5 (c321 h) (add 2 (c478 h st) (add 26 (c142 h st) (add 0 (c344 h) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c745 : Cut (flags t) 17179869192 0 := propagate (add 41 (c642 h st hn) (add 25 (c717 h st hn) (add 13 (c736 h st hn) (add 27 (c652 h st hn) (add 6 (c293 h) (add 20 (c29 h) (add 18 (c58 h) (add 17 (c57 h) (add 12 (c742 h st hn) (add 10 (c558 h st) (add 19 (c744 h st hn) (add 9 (c10 h) (add 2 (c114 h st) (add 4 (c117 h st) (add 11 (c304 h) (add 5 (c292 h) (add 1 (c92 h st) (add 33 (c342 h) (add 26 (c310 h) (add 0 (c305 hn) (nil (flags t)))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c746 : Cut (flags t) 17181442048 4608 := propagate (add 25 (c717 h st hn) (add 41 (c642 h st hn) (add 2 (c114 h st) (add 3 (c745 h st hn) (add 1 (c87 h st) (add 6 (c42 h) (add 18 (c58 h) (add 13 (c252 h) (add 11 (c304 h) (add 27 (c679 h st hn) (add 5 (c292 h) (add 4 (c301 h) (add 17 (c57 h) (add 10 (c118 h st) (add 33 (c343 h) (add 26 (c311 h) (add 0 (c306 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c747 : Cut (flags t) 17314086912 8590987840 := propagate (add 41 (c642 h st hn) (add 3 (c745 h st hn) (add 13 (c29 h) (add 4 (c301 h) (add 10 (c725 h st hn) (add 0 (c118 h st) (nil (flags t)))))))) (by decide +kernel)
include h st in
private theorem c748 : Cut (flags t) 17179869280 5632 := propagate (add 11 (c123 h st) (add 13 (c127 h st) (add 0 (c77 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c749 : Cut (flags t) 17314745440 8658104862 := propagate (add 41 (c642 h st hn) (add 25 (c717 h st hn) (add 18 (c299 hn) (add 0 (c294 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c750 : Cut (flags t) 17314613248 8589939200 := propagate (add 41 (c642 h st hn) (add 25 (c717 h st hn) (add 20 (c746 h st hn) (add 6 (c747 h st hn) (add 5 (c284 h) (add 10 (c748 h st) (add 13 (c725 h st hn) (add 4 (c76 h) (add 2 (c114 h st) (add 3 (c745 h st hn) (add 1 (c87 h st) (add 17 (c93 h st) (add 26 (c205 h) (add 0 (c749 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c751 : Cut (flags t) 17314611200 8589939200 := propagate (add 41 (c642 h st hn) (add 25 (c717 h st hn) (add 20 (c746 h st hn) (add 6 (c747 h st hn) (add 4 (c76 h) (add 5 (c284 h) (add 10 (c748 h st) (add 13 (c725 h st hn) (add 11 (c750 h st hn) (add 18 (c296 h) (add 0 (c12 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c752 : Cut (flags t) 25904680000 68170302 := propagate (add 41 (c642 h st hn) (add 25 (c717 h st hn) (add 18 (c332 hn) (add 0 (c243 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c753 : Cut (flags t) 17314612288 12800 := propagate (add 25 (c717 h st hn) (add 4 (c76 h) (add 33 (c751 h st hn) (add 20 (c746 h st hn) (add 2 (c114 h st) (add 3 (c745 h st hn) (add 1 (c87 h st) (add 11 (c330 h) (add 17 (c93 h st) (add 26 (c205 h) (add 5 (c333 h) (add 0 (c752 h st hn) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c754 : Cut (flags t) 25904686144 68426270 := propagate (add 41 (c642 h st hn) (add 25 (c717 h st hn) (add 5 (c337 hn) (add 0 (c338 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c755 : Cut (flags t) 17314612288 4608 := propagate (add 4 (c76 h) (add 33 (c751 h st hn) (add 20 (c746 h st hn) (add 2 (c114 h st) (add 3 (c745 h st hn) (add 1 (c87 h st) (add 13 (c753 h st hn) (add 11 (c77 h) (add 26 (c203 h) (add 18 (c242 h) (add 17 (c5 h) (add 0 (c754 h st hn) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c756 : Cut (flags t) 17314619456 4608 := propagate (add 25 (c717 h st hn) (add 41 (c642 h st hn) (add 20 (c746 h st hn) (add 2 (c114 h st) (add 33 (c751 h st hn) (add 4 (c76 h) (add 10 (c755 h st hn) (add 5 (c748 h st) (add 18 (c243 h) (add 17 (c5 h) (add 3 (c745 h st hn) (add 26 (c267 h) (add 1 (c87 h st) (add 11 (c77 h) (add 0 (c336 hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c757 : Cut (flags t) 17314611264 4608 := propagate (add 25 (c717 h st hn) (add 41 (c642 h st hn) (add 33 (c751 h st hn) (add 20 (c746 h st hn) (add 2 (c114 h st) (add 3 (c745 h st hn) (add 1 (c87 h st) (add 4 (c76 h) (add 10 (c755 h st hn) (add 5 (c748 h st) (add 26 (c267 h) (add 18 (c243 h) (add 17 (c5 h) (add 13 (c756 h st hn) (add 11 (c2 h) (add 0 (c331 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c758 : Cut (flags t) 17314611200 4608 := propagate (add 41 (c642 h st hn) (add 20 (c746 h st hn) (add 3 (c745 h st hn) (add 1 (c87 h st) (add 6 (c757 h st hn) (add 13 (c29 h) (add 4 (c301 h) (add 10 (c295 h) (add 0 (c118 h st) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c759 : Cut (flags t) 17179869184 134217728 := propagate (add 25 (c717 h st hn) (add 3 (c745 h st hn) (add 1 (c87 h st) (add 6 (c272 h) (add 0 (c679 h st hn) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c760 : Cut (flags t) 17179869184 786944 := propagate (add 33 (c732 h st hn) (add 2 (c114 h st) (add 27 (c759 h st hn) (add 20 (c312 h) (add 17 (c4 h) (add 0 (c57 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c761 : Cut (flags t) 17179872256 4608 := propagate (add 41 (c642 h st hn) (add 27 (c759 h st hn) (add 19 (c758 h st hn) (add 2 (c114 h st) (add 18 (c760 h st hn) (add 20 (c58 h) (add 17 (c6 h) (add 3 (c745 h st hn) (add 4 (c18 h) (add 6 (c301 h) (add 33 (c732 h st hn) (add 5 (c328 h) (add 26 (c61 h) (add 0 (c21 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c762 : Cut (flags t) 17179870208 4608 := propagate (add 41 (c642 h st hn) (add 27 (c759 h st hn) (add 19 (c758 h st hn) (add 2 (c114 h st) (add 18 (c760 h st hn) (add 20 (c58 h) (add 17 (c6 h) (add 11 (c761 h st hn) (add 13 (c296 h) (add 26 (c203 h) (add 0 (c233 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c763 : Cut (flags t) 17179869184 4608 := propagate (add 41 (c642 h st hn) (add 27 (c759 h st hn) (add 3 (c745 h st hn) (add 19 (c758 h st hn) (add 33 (c732 h st hn) (add 18 (c760 h st hn) (add 4 (c18 h) (add 6 (c301 h) (add 10 (c762 h st hn) (add 5 (c748 h st) (add 26 (c21 h) (add 0 (c267 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c764 : Cut (flags t) 512 26 := propagate (add 25 (c717 h st hn) (add 2 (c89 h st) (add 0 (c88 h st) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c765 : Cut (flags t) 512 70 := propagate (add 41 (c642 h st hn) (add 20 (c339 h) (add 13 (c297 h) (add 0 (c29 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c766 : Cut (flags t) 17179869696 0 := propagate (add 25 (c717 h st hn) (add 3 (c745 h st hn) (add 1 (c87 h st) (add 4 (c764 h st hn) (add 6 (c76 h) (add 2 (c91 h st) (add 0 (c765 h st hn) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c767 : Cut (flags t) 17315666992 8590336590 := propagate (add 41 (c642 h st hn) (add 25 (c717 h st hn) (add 26 (c308 hn) (add 0 (c311 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c768 : Cut (flags t) 17179869184 8256 := propagate (add 41 (c642 h st hn) (add 25 (c717 h st hn) (add 3 (c745 h st hn) (add 1 (c87 h st) (add 9 (c766 h st hn) (add 12 (c763 h st hn) (add 2 (c114 h st) (add 27 (c759 h st hn) (add 4 (c301 h) (add 18 (c18 h) (add 19 (c760 h st hn) (add 5 (c191 h) (add 20 (c29 h) (add 11 (c304 h) (add 17 (c57 h) (add 33 (c69 h) (add 10 (c159 h st) (add 0 (c767 h st hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c769 : Cut (flags t) 17179869184 64 := propagate (add 9 (c766 h st hn) (add 12 (c763 h st hn) (add 2 (c114 h st) (add 27 (c759 h st hn) (add 3 (c745 h st hn) (add 1 (c87 h st) (add 4 (c301 h) (add 18 (c18 h) (add 19 (c760 h st hn) (add 5 (c191 h) (add 13 (c768 h st hn) (add 11 (c77 h) (add 10 (c295 h) (add 0 (c122 h st) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c770 : Cut (flags t) 17180401664 0 := propagate (add 25 (c717 h st hn) (add 11 (c77 h) (add 6 (c769 h st hn) (add 20 (c42 h) (add 4 (c76 h) (add 9 (c766 h st hn) (add 12 (c763 h st hn) (add 2 (c114 h st) (add 27 (c759 h st hn) (add 3 (c745 h st hn) (add 1 (c87 h st) (add 5 (c191 h) (add 33 (c81 h) (add 18 (c706 h st) (add 17 (c110 h st) (add 0 (c302 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c771 : Cut (flags t) 17179877376 0 := propagate (add 25 (c717 h st hn) (add 41 (c642 h st hn) (add 6 (c769 h st hn) (add 20 (c42 h) (add 4 (c76 h) (add 9 (c766 h st hn) (add 12 (c763 h st hn) (add 2 (c114 h st) (add 27 (c759 h st hn) (add 3 (c745 h st hn) (add 1 (c87 h st) (add 11 (c77 h) (add 10 (c298 h) (add 19 (c770 h st hn) (add 33 (c732 h st hn) (add 18 (c760 h st hn) (add 17 (c6 h) (add 26 (c83 h) (add 5 (c81 h) (add 0 (c329 hn) (nil (flags t)))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c772 : Cut (flags t) 17179869184 524288 := propagate (add 25 (c717 h st hn) (add 13 (c771 h st hn) (add 6 (c769 h st hn) (add 4 (c76 h) (add 9 (c766 h st hn) (add 12 (c763 h st hn) (add 2 (c114 h st) (add 27 (c759 h st hn) (add 3 (c745 h st hn) (add 1 (c87 h st) (add 33 (c732 h st hn) (add 18 (c760 h st hn) (add 11 (c296 h) (add 26 (c97 h st) (add 5 (c267 h) (add 0 (c82 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c773 : Cut (flags t) 17179871232 0 := propagate (add 25 (c717 h st hn) (add 19 (c772 h st hn) (add 6 (c769 h st hn) (add 4 (c76 h) (add 9 (c766 h st hn) (add 12 (c763 h st hn) (add 2 (c114 h st) (add 27 (c759 h st hn) (add 3 (c745 h st hn) (add 1 (c87 h st) (add 17 (c93 h st) (add 26 (c97 h st) (add 0 (c205 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c774 : Cut (flags t) 17179869184 0 := propagate (add 25 (c717 h st hn) (add 3 (c745 h st hn) (add 1 (c87 h st) (add 27 (c759 h st hn) (add 9 (c766 h st hn) (add 2 (c114 h st) (add 12 (c763 h st hn) (add 6 (c769 h st hn) (add 4 (c76 h) (add 20 (c42 h) (add 13 (c771 h st hn) (add 19 (c772 h st hn) (add 5 (c191 h) (add 11 (c773 h st hn) (add 10 (c334 h) (add 18 (c296 h) (add 17 (c5 h) (add 33 (c12 h) (add 0 (c335 h) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c775 : Cut (flags t) 0 8706 := propagate (add 34 (c774 h st hn) (add 41 (c642 h st hn) (add 6 (c32 h) (add 20 (c39 h) (add 0 (c208 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c776 : Cut (flags t) 135270464 28 := propagate (add 41 (c642 h st hn) (add 25 (c717 h st hn) (add 1 (c87 h st) (add 9 (c764 h st hn) (add 13 (c775 h st hn) (add 19 (c164 h) (add 5 (c212 h) (add 17 (c57 h) (add 26 (c80 h) (add 0 (c101 h st) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c777 : Cut (flags t) 1052736 28 := propagate (add 41 (c642 h st hn) (add 25 (c717 h st hn) (add 34 (c774 h st hn) (add 1 (c87 h st) (add 9 (c764 h st hn) (add 13 (c775 h st hn) (add 19 (c164 h) (add 5 (c212 h) (add 27 (c776 h st hn) (add 17 (c105 h st) (add 11 (c104 h st) (add 18 (c13 h) (add 33 (c15 h) (add 26 (c227 h) (add 10 (c213 h) (add 0 (c168 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c778 : Cut (flags t) 8724557920 68161054 := propagate (add 41 (c642 h st hn) (add 34 (c774 h st hn) (add 25 (c717 h st hn) (add 19 (c235 hn) (add 0 (c247 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c779 : Cut (flags t) 8724557888 68161054 := propagate (add 41 (c642 h st hn) (add 34 (c774 h st hn) (add 25 (c717 h st hn) (add 5 (c778 h st hn) (add 19 (c191 h) (add 0 (c234 hn) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c780 : Cut (flags t) 4160 67108892 := propagate (add 41 (c642 h st hn) (add 25 (c717 h st hn) (add 34 (c774 h st hn) (add 1 (c87 h st) (add 9 (c764 h st hn) (add 13 (c775 h st hn) (add 20 (c777 h st hn) (add 27 (c41 h) (add 10 (c298 h) (add 11 (c97 h st) (add 17 (c101 h st) (add 18 (c13 h) (add 33 (c15 h) (add 0 (c779 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c781 : Cut (flags t) 4160 28 := propagate (add 25 (c717 h st hn) (add 34 (c774 h st hn) (add 41 (c642 h st hn) (add 1 (c87 h st) (add 9 (c764 h st hn) (add 13 (c775 h st hn) (add 20 (c777 h st hn) (add 27 (c41 h) (add 10 (c298 h) (add 26 (c780 h st hn) (add 5 (c80 h) (add 19 (c191 h) (add 33 (c267 h) (add 18 (c7 h) (add 17 (c6 h) (add 11 (c15 h) (add 0 (c204 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c782 : Cut (flags t) 4096 28 := propagate (add 34 (c774 h st hn) (add 41 (c642 h st hn) (add 1 (c87 h st) (add 9 (c764 h st hn) (add 13 (c775 h st hn) (add 6 (c781 h st hn) (add 20 (c35 h) (add 0 (c252 h) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c783 : Cut (flags t) 8192 70 := propagate (add 34 (c774 h st hn) (add 41 (c642 h st hn) (add 20 (c35 h) (add 0 (c252 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c784 : Cut (flags t) 12288 12 := propagate (add 25 (c717 h st hn) (add 41 (c642 h st hn) (add 4 (c782 h st hn) (add 1 (c87 h st) (add 9 (c3 h) (add 6 (c783 h st hn) (add 27 (c161 h) (add 10 (c298 h) (add 26 (c145 h st) (add 5 (c80 h) (add 19 (c191 h) (add 33 (c181 h) (add 20 (c212 h) (add 11 (c210 h) (add 18 (c7 h) (add 0 (c189 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c785 : Cut (flags t) 135274096 8590860302 := propagate (add 41 (c642 h st hn) (add 34 (c774 h st hn) (add 25 (c717 h st hn) (add 26 (c190 hn) (add 0 (c207 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c786 : Cut (flags t) 4096 12 := propagate (add 41 (c642 h st hn) (add 25 (c717 h st hn) (add 34 (c774 h st hn) (add 1 (c87 h st) (add 4 (c782 h st hn) (add 13 (c784 h st hn) (add 27 (c652 h st hn) (add 6 (c32 h) (add 20 (c39 h) (add 9 (c775 h st hn) (add 19 (c10 h) (add 17 (c57 h) (add 5 (c373 h) (add 18 (c188 h) (add 33 (c231 h) (add 10 (c159 h st) (add 11 (c198 h) (add 0 (c785 h st hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c787 : Cut (flags t) 0 8204 := propagate (add 25 (c717 h st hn) (add 34 (c774 h st hn) (add 41 (c642 h st hn) (add 12 (c786 h st hn) (add 1 (c87 h st) (add 27 (c652 h st hn) (add 6 (c32 h) (add 20 (c39 h) (add 9 (c775 h st hn) (add 19 (c10 h) (add 17 (c57 h) (add 4 (c764 h st hn) (add 5 (c212 h) (add 18 (c188 h) (add 33 (c231 h) (add 10 (c154 h st) (add 11 (c198 h) (add 26 (c24 h) (add 0 (c206 hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c788 : Cut (flags t) 1048592 12 := propagate (add 25 (c717 h st hn) (add 34 (c774 h st hn) (add 41 (c642 h st hn) (add 13 (c787 h st hn) (add 9 (c56 h) (add 1 (c87 h st) (add 6 (c783 h st hn) (add 12 (c786 h st hn) (add 10 (c118 h st) (add 27 (c161 h) (add 26 (c203 h) (add 11 (c232 h) (add 17 (c57 h) (add 33 (c187 h) (add 18 (c70 h) (add 5 (c231 h) (add 19 (c4 h) (add 0 (c253 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st in
private theorem c789 : Cut (flags t) 270400 531996 := propagate (add 5 (c131 h st) (add 0 (c123 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c790 : Cut (flags t) 135266304 12 := propagate (add 25 (c717 h st hn) (add 34 (c774 h st hn) (add 4 (c788 h st hn) (add 13 (c787 h st hn) (add 9 (c56 h) (add 1 (c87 h st) (add 6 (c783 h st hn) (add 12 (c786 h st hn) (add 17 (c57 h) (add 11 (c93 h st) (add 18 (c13 h) (add 33 (c15 h) (add 10 (c232 h) (add 19 (c242 h) (add 0 (c789 h st) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c791 : Cut (flags t) 8591385696 134748702 := propagate (add 41 (c642 h st hn) (add 34 (c774 h st hn) (add 25 (c717 h st hn) (add 26 (c211 hn) (add 0 (c225 hn) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c792 : Cut (flags t) 1310720 2060 := propagate (add 25 (c717 h st hn) (add 34 (c774 h st hn) (add 41 (c642 h st hn) (add 1 (c87 h st) (add 13 (c787 h st hn) (add 6 (c783 h st hn) (add 27 (c790 h st hn) (add 17 (c185 h) (add 4 (c788 h st hn) (add 9 (c56 h) (add 12 (c786 h st hn) (add 33 (c15 h) (add 19 (c216 h) (add 5 (c212 h) (add 10 (c789 h st) (add 0 (c791 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c793 : Cut (flags t) 1310720 12 := propagate (add 25 (c717 h st hn) (add 41 (c642 h st hn) (add 1 (c87 h st) (add 13 (c787 h st hn) (add 6 (c783 h st hn) (add 27 (c790 h st hn) (add 17 (c185 h) (add 4 (c788 h st hn) (add 9 (c56 h) (add 12 (c786 h st hn) (add 11 (c792 h st hn) (add 26 (c103 h st) (add 19 (c175 h) (add 5 (c212 h) (add 33 (c163 h) (add 10 (c130 h st) (add 0 (c226 h) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c794 : Cut (flags t) 8658233440 135008798 := propagate (add 41 (c642 h st hn) (add 25 (c717 h st hn) (add 34 (c774 h st hn) (add 10 (c222 hn) (add 0 (c223 hn) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c795 : Cut (flags t) 1048576 12 := propagate (add 34 (c774 h st hn) (add 25 (c717 h st hn) (add 1 (c87 h st) (add 13 (c787 h st hn) (add 6 (c783 h st hn) (add 12 (c786 h st hn) (add 9 (c56 h) (add 4 (c788 h st hn) (add 27 (c790 h st hn) (add 17 (c185 h) (add 18 (c793 h st hn) (add 33 (c16 h) (add 11 (c176 h) (add 26 (c103 h st) (add 19 (c175 h) (add 5 (c267 h) (add 0 (c794 h st hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c796 : Cut (flags t) 8724818016 68424222 := propagate (add 41 (c642 h st hn) (add 34 (c774 h st hn) (add 25 (c717 h st hn) (add 10 (c238 hn) (add 0 (c241 hn) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c797 : Cut (flags t) 8724817984 68424254 := propagate (add 41 (c642 h st hn) (add 34 (c774 h st hn) (add 25 (c717 h st hn) (add 10 (c239 hn) (add 0 (c237 hn) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c798 : Cut (flags t) 8724817984 68424222 := propagate (add 5 (c796 h st hn) (add 0 (c797 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c799 : Cut (flags t) 0 262172 := propagate (add 41 (c642 h st hn) (add 25 (c717 h st hn) (add 34 (c774 h st hn) (add 1 (c87 h st) (add 9 (c764 h st hn) (add 20 (c795 h st hn) (add 27 (c41 h) (add 13 (c787 h st hn) (add 6 (c783 h st hn) (add 12 (c786 h st hn) (add 33 (c16 h) (add 11 (c13 h) (add 19 (c7 h) (add 17 (c5 h) (add 26 (c205 h) (add 0 (c798 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c800 : Cut (flags t) 0 264208 := propagate (add 34 (c774 h st hn) (add 25 (c717 h st hn) (add 0 (c13 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c801 : Cut (flags t) 0 8589936656 := propagate (add 34 (c774 h st hn) (add 25 (c717 h st hn) (add 0 (c15 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c802 : Cut (flags t) 0 8590196752 := propagate (add 34 (c774 h st hn) (add 25 (c717 h st hn) (add 0 (c16 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c803 : Cut (flags t) 0 8590198784 := propagate (add 34 (c774 h st hn) (add 25 (c717 h st hn) (add 0 (c17 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c804 : Cut (flags t) 0 67637280 := propagate (add 41 (c642 h st hn) (add 0 (c21 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c805 : Cut (flags t) 0 8590463008 := propagate (add 41 (c642 h st hn) (add 0 (c22 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c806 : Cut (flags t) 0 8657047584 := propagate (add 41 (c642 h st hn) (add 0 (c23 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c807 : Cut (flags t) 0 8256 := propagate (add 41 (c642 h st hn) (add 34 (c774 h st hn) (add 0 (c32 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c808 : Cut (flags t) 0 1048640 := propagate (add 41 (c642 h st hn) (add 34 (c774 h st hn) (add 0 (c35 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c809 : Cut (flags t) 0 134217792 := propagate (add 41 (c642 h st hn) (add 34 (c774 h st hn) (add 0 (c36 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c810 : Cut (flags t) 0 1056768 := propagate (add 41 (c642 h st hn) (add 34 (c774 h st hn) (add 0 (c39 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c811 : Cut (flags t) 0 135266304 := propagate (add 41 (c642 h st hn) (add 34 (c774 h st hn) (add 0 (c41 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c812 : Cut (flags t) 522 20 := propagate (add 25 (c717 h st hn) (add 0 (c90 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c813 : Cut (flags t) 532 10 := propagate (add 25 (c717 h st hn) (add 0 (c91 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c814 : Cut (flags t) 2058 131092 := propagate (add 25 (c717 h st hn) (add 0 (c92 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c815 : Cut (flags t) 2048 131102 := propagate (add 25 (c717 h st hn) (add 0 (c93 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c816 : Cut (flags t) 665600 8657043486 := propagate (add 25 (c717 h st hn) (add 0 (c107 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c817 : Cut (flags t) 32 67240960 := propagate (add 25 (c717 h st hn) (add 0 (c147 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c818 : Cut (flags t) 666224 8590197774 := propagate (add 25 (c717 h st hn) (add 0 (c160 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c819 : Cut (flags t) 1310720 8590458880 := propagate (add 41 (c642 h st hn) (add 0 (c163 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c820 : Cut (flags t) 1310720 134348800 := propagate (add 25 (c717 h st hn) (add 0 (c174 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c821 : Cut (flags t) 80 8589934624 := propagate (add 41 (c642 h st hn) (add 0 (c181 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c822 : Cut (flags t) 134228992 8657047552 := propagate (add 41 (c642 h st hn) (add 0 (c187 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c823 : Cut (flags t) 262160 131080 := propagate (add 25 (c717 h st hn) (add 0 (c188 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c824 : Cut (flags t) 201468528 8591774734 := propagate (add 41 (c642 h st hn) (add 34 (c774 h st hn) (add 25 (c717 h st hn) (add 0 (c202 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c825 : Cut (flags t) 8591125608 202117654 := propagate (add 41 (c642 h st hn) (add 34 (c774 h st hn) (add 25 (c717 h st hn) (add 0 (c209 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c826 : Cut (flags t) 1048640 524320 := propagate (add 41 (c642 h st hn) (add 0 (c212 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c827 : Cut (flags t) 8591649864 201593398 := propagate (add 41 (c642 h st hn) (add 34 (c774 h st hn) (add 25 (c717 h st hn) (add 0 (c214 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c828 : Cut (flags t) 8658627656 134615606 := propagate (add 41 (c642 h st hn) (add 34 (c774 h st hn) (add 25 (c717 h st hn) (add 0 (c228 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c829 : Cut (flags t) 134226944 2048 := propagate (add 34 (c774 h st hn) (add 25 (c717 h st hn) (add 0 (c232 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c830 : Cut (flags t) 134358016 67637248 := propagate (add 41 (c642 h st hn) (add 0 (c233 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c831 : Cut (flags t) 8724819024 68424238 := propagate (add 41 (c642 h st hn) (add 34 (c774 h st hn) (add 25 (c717 h st hn) (add 0 (c240 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c832 : Cut (flags t) 8725080160 68163102 := propagate (add 41 (c642 h st hn) (add 34 (c774 h st hn) (add 25 (c717 h st hn) (add 0 (c244 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c833 : Cut (flags t) 8725464680 67778582 := propagate (add 41 (c642 h st hn) (add 34 (c774 h st hn) (add 25 (c717 h st hn) (add 0 (c249 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c834 : Cut (flags t) 8791403088 1840174 := propagate (add 41 (c642 h st hn) (add 25 (c717 h st hn) (add 34 (c774 h st hn) (add 0 (c266 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c835 : Cut (flags t) 135266376 262144 := propagate (add 34 (c774 h st hn) (add 0 (c572 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c836 : Cut (flags t) 512 67109900 := propagate (add 25 (c717 h st hn) (add 0 (c580 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c837 : Cut (flags t) 526336 28 := propagate (add 1 (c87 h st) (add 17 (c815 h st hn) (add 18 (c799 h st hn) (add 9 (c764 h st hn) (add 20 (c795 h st hn) (add 27 (c811 h st hn) (add 13 (c787 h st hn) (add 6 (c783 h st hn) (add 12 (c786 h st hn) (add 26 (c205 h) (add 33 (c816 h st hn) (add 5 (c243 h) (add 10 (c246 h) (add 0 (c832 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c838 : Cut (flags t) 2048 67108892 := propagate (add 19 (c837 h st hn) (add 1 (c87 h st) (add 17 (c815 h st hn) (add 18 (c799 h st hn) (add 9 (c764 h st hn) (add 20 (c795 h st hn) (add 27 (c811 h st hn) (add 13 (c787 h st hn) (add 6 (c783 h st hn) (add 12 (c786 h st hn) (add 10 (c830 h st hn) (add 5 (c804 h st hn) (add 0 (c130 h st) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c839 : Cut (flags t) 2048 28 := propagate (add 18 (c799 h st hn) (add 1 (c87 h st) (add 9 (c764 h st hn) (add 20 (c795 h st hn) (add 27 (c811 h st hn) (add 13 (c787 h st hn) (add 6 (c783 h st hn) (add 12 (c786 h st hn) (add 19 (c837 h st hn) (add 26 (c838 h st hn) (add 10 (c203 h) (add 5 (c130 h st) (add 33 (c267 h) (add 0 (c805 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c840 : Cut (flags t) 0 28 := propagate (add 20 (c795 h st hn) (add 27 (c811 h st hn) (add 1 (c87 h st) (add 13 (c787 h st hn) (add 6 (c783 h st hn) (add 12 (c786 h st hn) (add 9 (c764 h st hn) (add 18 (c799 h st hn) (add 11 (c839 h st hn) (add 33 (c801 h st hn) (add 10 (c829 h st hn) (add 19 (c242 h) (add 0 (c789 h st) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c841 : Cut (flags t) 263168 12 := propagate (add 12 (c786 h st hn) (add 20 (c795 h st hn) (add 27 (c811 h st hn) (add 13 (c787 h st hn) (add 26 (c203 h) (add 1 (c87 h st) (add 6 (c783 h st hn) (add 4 (c840 h st hn) (add 11 (c829 h st hn) (add 33 (c822 h st hn) (add 5 (c231 h) (add 19 (c804 h st hn) (add 17 (c245 h) (add 0 (c823 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c842 : Cut (flags t) 0 524 := propagate (add 4 (c840 h st hn) (add 20 (c795 h st hn) (add 27 (c811 h st hn) (add 1 (c87 h st) (add 13 (c787 h st hn) (add 6 (c783 h st hn) (add 12 (c786 h st hn) (add 10 (c118 h st) (add 26 (c203 h) (add 11 (c829 h st hn) (add 33 (c822 h st hn) (add 5 (c231 h) (add 19 (c804 h st hn) (add 18 (c841 h st hn) (add 17 (c5 h) (add 0 (c831 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c843 : Cut (flags t) 134228992 8589938688 := propagate (add 26 (c203 h) (add 0 (c822 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c844 : Cut (flags t) 526336 262156 := propagate (add 9 (c842 h st hn) (add 4 (c840 h st hn) (add 20 (c795 h st hn) (add 27 (c811 h st hn) (add 1 (c87 h st) (add 13 (c787 h st hn) (add 6 (c783 h st hn) (add 12 (c786 h st hn) (add 5 (c236 h) (add 33 (c231 h) (add 10 (c843 h st hn) (add 17 (c157 h st) (add 0 (c818 h st hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c845 : Cut (flags t) 2048 8590196748 := propagate (add 9 (c842 h st hn) (add 1 (c87 h st) (add 20 (c795 h st hn) (add 19 (c844 h st hn) (add 17 (c8 h) (add 10 (c287 h) (add 26 (c836 h st hn) (add 4 (c840 h st hn) (add 27 (c811 h st hn) (add 13 (c787 h st hn) (add 6 (c783 h st hn) (add 12 (c786 h st hn) (add 5 (c805 h st hn) (add 0 (c824 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c846 : Cut (flags t) 2048 262156 := propagate (add 9 (c842 h st hn) (add 4 (c840 h st hn) (add 20 (c795 h st hn) (add 27 (c811 h st hn) (add 1 (c87 h st) (add 13 (c787 h st hn) (add 6 (c783 h st hn) (add 12 (c786 h st hn) (add 19 (c844 h st hn) (add 17 (c8 h) (add 10 (c287 h) (add 26 (c836 h st hn) (add 33 (c845 h st hn) (add 5 (c231 h) (add 0 (c834 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c847 : Cut (flags t) 0 262156 := propagate (add 9 (c842 h st hn) (add 20 (c795 h st hn) (add 27 (c811 h st hn) (add 13 (c787 h st hn) (add 12 (c786 h st hn) (add 11 (c846 h st hn) (add 10 (c829 h st hn) (add 33 (c803 h st hn) (add 26 (c836 h st hn) (add 0 (c265 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c848 : Cut (flags t) 0 12 := propagate (add 1 (c87 h st) (add 12 (c786 h st hn) (add 13 (c787 h st hn) (add 6 (c783 h st hn) (add 4 (c840 h st hn) (add 9 (c842 h st hn) (add 18 (c847 h st hn) (add 11 (c354 h) (add 10 (c841 h st hn) (add 26 (c836 h st hn) (add 5 (c153 h st) (add 33 (c265 h) (add 0 (c821 h st hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c849 : Cut (flags t) 0 8 := propagate (add 1 (c87 h st) (add 2 (c848 h st hn) (add 9 (c114 h st) (add 4 (c88 h st) (add 0 (c813 h st hn) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c850 : Cut (flags t) 8196 0 := propagate (add 3 (c849 h st hn) (add 9 (c114 h st) (add 10 (c116 h st) (add 20 (c56 h) (add 6 (c808 h st hn) (add 27 (c811 h st hn) (add 0 (c67 h) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c851 : Cut (flags t) 9216 1048576 := propagate (add 3 (c849 h st hn) (add 6 (c808 h st hn) (add 27 (c811 h st hn) (add 0 (c67 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c852 : Cut (flags t) 9280 6144 := propagate (add 3 (c849 h st hn) (add 20 (c851 h st hn) (add 9 (c56 h) (add 4 (c117 h st) (add 2 (c850 h st hn) (add 5 (c124 h st) (add 18 (c800 h st hn) (add 33 (c801 h st hn) (add 19 (c243 h) (add 0 (c132 h st) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c853 : Cut (flags t) 8590206016 4096 := propagate (add 3 (c849 h st hn) (add 11 (c852 h st hn) (add 20 (c851 h st hn) (add 9 (c56 h) (add 4 (c117 h st) (add 2 (c850 h st hn) (add 19 (c216 h) (add 5 (c826 h st hn) (add 0 (c129 h st) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c854 : Cut (flags t) 8591125600 135008790 := propagate (add 3 (c849 h st hn) (add 26 (c825 h st hn) (add 0 (c224 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c855 : Cut (flags t) 8589943904 528384 := propagate (add 3 (c849 h st hn) (add 18 (c853 h st hn) (add 11 (c852 h st hn) (add 20 (c851 h st hn) (add 9 (c56 h) (add 4 (c117 h st) (add 1 (c318 h) (add 27 (c67 h) (add 2 (c850 h st hn) (add 17 (c739 h st) (add 0 (c854 h st hn) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c856 : Cut (flags t) 8589943904 4096 := propagate (add 3 (c849 h st hn) (add 11 (c852 h st hn) (add 27 (c67 h) (add 20 (c851 h st hn) (add 19 (c855 h st hn) (add 26 (c229 h) (add 17 (c215 h) (add 0 (c165 h) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c857 : Cut (flags t) 8589943872 135168 := propagate (add 3 (c849 h st hn) (add 20 (c851 h st hn) (add 5 (c856 h st hn) (add 19 (c826 h st hn) (add 18 (c853 h st hn) (add 11 (c852 h st hn) (add 9 (c56 h) (add 4 (c117 h st) (add 1 (c318 h) (add 27 (c67 h) (add 2 (c850 h st hn) (add 26 (c165 h) (add 0 (c828 h st hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c858 : Cut (flags t) 8591649856 134484534 := propagate (add 3 (c849 h st hn) (add 26 (c827 h st hn) (add 0 (c175 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c859 : Cut (flags t) 8589943872 4096 := propagate (add 3 (c849 h st hn) (add 11 (c852 h st hn) (add 20 (c851 h st hn) (add 9 (c56 h) (add 4 (c117 h st) (add 1 (c318 h) (add 27 (c67 h) (add 2 (c850 h st hn) (add 18 (c853 h st hn) (add 5 (c856 h st hn) (add 19 (c826 h st hn) (add 17 (c857 h st hn) (add 0 (c858 h st hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c860 : Cut (flags t) 9280 4096 := propagate (add 3 (c849 h st hn) (add 27 (c67 h) (add 20 (c851 h st hn) (add 9 (c56 h) (add 4 (c117 h st) (add 11 (c852 h st hn) (add 33 (c859 h st hn) (add 18 (c802 h st hn) (add 19 (c819 h st hn) (add 17 (c820 h st hn) (add 5 (c166 h) (add 26 (c175 h) (add 0 (c806 h st hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c861 : Cut (flags t) 11328 0 := propagate (add 3 (c849 h st hn) (add 20 (c851 h st hn) (add 12 (c860 h st hn) (add 19 (c164 h) (add 5 (c826 h st hn) (add 9 (c56 h) (add 33 (c210 h) (add 18 (c819 h st hn) (add 4 (c802 h st hn) (add 17 (c739 h st) (add 0 (c162 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c862 : Cut (flags t) 9280 0 := propagate (add 3 (c849 h st hn) (add 20 (c851 h st hn) (add 9 (c56 h) (add 27 (c67 h) (add 12 (c860 h st hn) (add 19 (c164 h) (add 5 (c826 h st hn) (add 11 (c861 h st hn) (add 4 (c121 h st) (add 18 (c800 h st hn) (add 33 (c801 h st hn) (add 17 (c820 h st hn) (add 0 (c213 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c863 : Cut (flags t) 9216 0 := propagate (add 3 (c849 h st hn) (add 2 (c850 h st hn) (add 20 (c851 h st hn) (add 9 (c56 h) (add 6 (c862 h st hn) (add 27 (c809 h st hn) (add 1 (c252 h) (add 12 (c298 h) (add 17 (c57 h) (add 11 (c829 h st hn) (add 4 (c117 h st) (add 0 (c814 h st hn) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c864 : Cut (flags t) 8192 0 := propagate (add 3 (c849 h st hn) (add 10 (c863 h st hn) (add 9 (c115 h st) (add 12 (c558 h st) (add 0 (c3 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c865 : Cut (flags t) 0 134217728 := propagate (add 13 (c864 h st hn) (add 0 (c652 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c866 : Cut (flags t) 0 64 := propagate (add 13 (c864 h st hn) (add 0 (c807 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c867 : Cut (flags t) 0 1048576 := propagate (add 13 (c864 h st hn) (add 0 (c810 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c868 : Cut (flags t) 131072 0 := propagate (add 27 (c865 h st hn) (add 20 (c867 h st hn) (add 0 (c57 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c869 : Cut (flags t) 0 262144 := propagate (add 6 (c866 h st hn) (add 27 (c865 h st hn) (add 3 (c849 h st hn) (add 20 (c867 h st hn) (add 0 (c835 h st hn) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c870 : Cut (flags t) 16 0 := propagate (add 6 (c866 h st hn) (add 27 (c865 h st hn) (add 3 (c849 h st hn) (add 0 (c371 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c871 : Cut (flags t) 4 0 := propagate (add 20 (c867 h st hn) (add 3 (c849 h st hn) (add 27 (c865 h st hn) (add 6 (c866 h st hn) (add 0 (c47 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c872 : Cut (flags t) 0 1024 := propagate (add 2 (c871 h st hn) (add 17 (c868 h st hn) (add 27 (c865 h st hn) (add 6 (c866 h st hn) (add 20 (c867 h st hn) (add 3 (c849 h st hn) (add 18 (c869 h st hn) (add 1 (c144 h st) (add 9 (c115 h st) (add 12 (c558 h st) (add 5 (c373 h) (add 19 (c10 h) (add 26 (c817 h st hn) (add 33 (c819 h st hn) (add 0 (c269 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c873 : Cut (flags t) 4608 2 := propagate (add 18 (c869 h st hn) (add 20 (c867 h st hn) (add 6 (c866 h st hn) (add 3 (c849 h st hn) (add 10 (c872 h st hn) (add 27 (c865 h st hn) (add 2 (c871 h st hn) (add 5 (c373 h) (add 19 (c10 h) (add 33 (c251 h) (add 0 (c819 h st hn) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c874 : Cut (flags t) 4096 2 := propagate (add 13 (c864 h st hn) (add 9 (c775 h st hn) (add 0 (c873 h st hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c875 : Cut (flags t) 2 0 := propagate (add 2 (c871 h st hn) (add 17 (c868 h st hn) (add 4 (c870 h st hn) (add 3 (c849 h st hn) (add 18 (c869 h st hn) (add 20 (c867 h st hn) (add 13 (c864 h st hn) (add 9 (c812 h st hn) (add 11 (c814 h st hn) (add 0 (c201 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c876 : Cut (flags t) 0 512 := propagate (add 1 (c875 h st hn) (add 13 (c864 h st hn) (add 0 (c775 h st hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c877 : Cut (flags t) 4096 0 := propagate (add 1 (c875 h st hn) (add 0 (c874 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c878 : Cut (flags t) 524288 0 := propagate (add 9 (c876 h st hn) (add 20 (c867 h st hn) (add 0 (c10 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c879 : Cut (flags t) 0 32 := propagate (add 19 (c878 h st hn) (add 6 (c866 h st hn) (add 20 (c867 h st hn) (add 0 (c826 h st hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c880 : Cut (flags t) 0 8589934592 := propagate (add 19 (c878 h st hn) (add 18 (c869 h st hn) (add 20 (c867 h st hn) (add 0 (c819 h st hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c881 : Cut (flags t) 67108864 0 := propagate (add 33 (c880 h st hn) (add 20 (c867 h st hn) (add 6 (c866 h st hn) (add 18 (c869 h st hn) (add 9 (c876 h st hn) (add 3 (c849 h st hn) (add 10 (c872 h st hn) (add 27 (c865 h st hn) (add 5 (c879 h st hn) (add 0 (c268 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c882 : Cut (flags t) 2048 0 := propagate (add 33 (c880 h st hn) (add 20 (c867 h st hn) (add 6 (c866 h st hn) (add 18 (c869 h st hn) (add 10 (c872 h st hn) (add 9 (c876 h st hn) (add 3 (c849 h st hn) (add 5 (c879 h st hn) (add 27 (c865 h st hn) (add 0 (c250 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c883 : Cut (flags t) 0 0 := propagate (add 26 (c881 h st hn) (add 11 (c882 h st hn) (add 6 (c866 h st hn) (add 9 (c876 h st hn) (add 10 (c872 h st hn) (add 18 (c869 h st hn) (add 3 (c849 h st hn) (add 27 (c865 h st hn) (add 33 (c880 h st hn) (add 20 (c867 h st hn) (add 19 (c878 h st hn) (add 5 (c879 h st hn) (add 13 (c864 h st hn) (add 17 (c868 h st hn) (add 12 (c877 h st hn) (add 1 (c875 h st hn) (add 4 (c870 h st hn) (add 2 (c871 h st hn) (add 0 (c833 h st hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st in
theorem cover : Canon 14 t := by
  by_contra hn
  exact c883 (t := t) h st hn (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Orbit.K14
