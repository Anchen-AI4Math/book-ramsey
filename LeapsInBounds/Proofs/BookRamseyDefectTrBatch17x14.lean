module
public import LeapsInBounds.Proofs.BookRamseyDefectTrColorCut
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch17x14
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {r d : Mat} (s : Layout r 17) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 2199090767936)
include s h in
private theorem c0 : Cut (present s) 0 15779788120757327783552185883139624980685597006697013687563645228283523017025337350193946001720172589691756816856395517331113065991450645065961011907445450742495545589502439497924901245307447317771512518742220492322652450509091677813397507001209067612588694263689602071722449165791536039359156444884731633555622233100423995322600085345002231198660242204749180692420803544595227633158427887768681312064379953801829431718423867521575475149031250219279789784988473081368241821694094170213901204392493529186913897403774625945276585790788917766660549265124034215739121465908490020273950426819644175394937086957420806144 := twoCut s h 0 0 1 (by decide +kernel)
include s h in
private theorem c1 : Cut (present s) 0 15779788120757327783552185883139624980685597006697013687563645228283523017025337350193946001720172589691756816856395517331113065991450645065961011907445450742495545589502439497924901245307447317771512518742220492322652450509091677813397507001209067612588694263689602071722449165791536039359156444884731633555622233100423995322600085345002231198660242204749180692420803544595227633158427887768681312064379953804337659973480426849292774554548889696795172570163720022643517099635257187981550108789671850933295299997055454161326871859416637524963082423724659373650728720906902764996753560932239568539919794307659202560 := twoCut s h 0 0 2 (by decide +kernel)
include s h in
private theorem c2 : Cut (present s) 0 (2^680 ||| 2^679 ||| 2^536 ||| 2^535 ||| 2^512 ||| 2^511 ||| 2^500 ||| 2^499 ||| 2^491 ||| 2^490) := twoCut s h 0 1 2 (by decide +kernel)
include s h in
private theorem c3 : Cut (present s) 0 15779788120757327783552185883139624980685597006697013687563645228283523017025337350193982200859876046202613670516925857940309467634033624367665496821000189686138509064103174119395191236445213213601340709753389805869503791993954499153886866946523438810547442192933362103085948956192101797166339568178190287935563036550807992651262513661876532079596009967426492698005766827495901023988578275492008729458527787797339333219759666890694462404295338251166165207937944710130495102273828832397196547899949620842428241596233346140515036641268766176636973390938396607428796299898952889676646232138463023665520209367754866688 := fullCut s h 2 0 (by decide +kernel)
include s h in
private theorem c4 : Cut (present s) 0 4417837447841865900066689543189578896986287084293146542598139064537288903714291130234725768672139304101941206953318266262391852701848091232306005724741015368345667770284902425217887446737117233630543898040447029793969251587120870836888769432161306630087251632496357501828748798183533716385054943699265204872580370421038060172625069369821149253207911457478916049308719449650097435856702077758571618221895759816286134843762998647120279196346757307556909988244846200427836307480981079078556675248936451864344322378025330851056463104671115117038976082386615840350979058966941471550187485672804274856594171559717377385951195109522835032427021334745245985691039456911321522512335445807034963731504656657600663969951907840 := fullCut s h 2 1 (by decide +kernel)
include s h in
private theorem c5 : Cut (present s) 0 36190922215573502700294640393785302323870007260453286720713173161241584635080439540705277124281672522872485721996480827114805821902475082684387778024737121207891462410327775701961496768245340760860943129517639051699688959793065839752531518946943381116605546153554107711424043436200700785635266742682920904704302863426310405512335328070687093015542447916415738210255441382965515569092015996703287926582497497991676775452662394948694274027115182867750593476314730952879191418966644428610432941791254204143638073490850679194964915452903374685414792795188310816247311387675797063561221076646882906693226415636684586996771015139309883230640018086953922962399326277090956750116622320903412745787245240400736681497944993562624 := fullCut s h 2 2 (by decide +kernel)
include s h eq in
private theorem c6 : Cut (present s) (2^405) 0 := oneCut s h eq 405 132 (by decide +kernel)
include s h eq in
private theorem c7 : Cut (present s) (2^426) 0 := oneCut s h eq 426 132 (by decide +kernel)
include s h eq in
private theorem c8 : Cut (present s) (2^441) 0 := oneCut s h eq 441 4712 (by decide +kernel)
include s h eq in
private theorem c9 : Cut (present s) (2^450) 0 := oneCut s h eq 450 132 (by decide +kernel)
include s h eq in
private theorem c10 : Cut (present s) (2^462) 0 := oneCut s h eq 462 4252 (by decide +kernel)
include s h eq in
private theorem c11 : Cut (present s) (2^489) 0 := oneCut s h eq 489 4124 (by decide +kernel)
include s h eq in
private theorem c12 : Cut (present s) (2^490) 0 := oneCut s h eq 490 4124 (by decide +kernel)
include s h eq in
private theorem c13 : Cut (present s) (2^491) 0 := oneCut s h eq 491 4124 (by decide +kernel)
include s h eq in
private theorem c14 : Cut (present s) (2^495) 0 := oneCut s h eq 495 132 (by decide +kernel)
include s h eq in
private theorem c15 : Cut (present s) (2^498) 0 := oneCut s h eq 498 132 (by decide +kernel)
include s h eq in
private theorem c16 : Cut (present s) (2^499) 0 := oneCut s h eq 499 132 (by decide +kernel)
include s h eq in
private theorem c17 : Cut (present s) (2^500) 0 := oneCut s h eq 500 132 (by decide +kernel)
include s h eq in
private theorem c18 : Cut (present s) (2^501) 0 := oneCut s h eq 501 132 (by decide +kernel)
include s h eq in
private theorem c19 : Cut (present s) (2^507) 0 := oneCut s h eq 507 5161 (by decide +kernel)
include s h eq in
private theorem c20 : Cut (present s) (2^510) 0 := oneCut s h eq 510 5224 (by decide +kernel)
include s h eq in
private theorem c21 : Cut (present s) (2^511) 0 := oneCut s h eq 511 5224 (by decide +kernel)
include s h eq in
private theorem c22 : Cut (present s) (2^512) 0 := oneCut s h eq 512 5224 (by decide +kernel)
include s h eq in
private theorem c23 : Cut (present s) (2^513) 0 := oneCut s h eq 513 5224 (by decide +kernel)
include s h eq in
private theorem c24 : Cut (present s) (2^516) 0 := oneCut s h eq 516 132 (by decide +kernel)
include s h eq in
private theorem c25 : Cut (present s) (2^522) 0 := oneCut s h eq 522 132 (by decide +kernel)
include s h eq in
private theorem c26 : Cut (present s) (2^540) 0 := oneCut s h eq 540 132 (by decide +kernel)
include s h eq in
private theorem c27 : Cut (present s) (2^546) 0 := oneCut s h eq 546 132 (by decide +kernel)
include s h eq in
private theorem c28 : Cut (present s) (2^552) 0 := oneCut s h eq 552 4252 (by decide +kernel)
include s h eq in
private theorem c29 : Cut (present s) (2^558) 0 := oneCut s h eq 558 4252 (by decide +kernel)
include s h eq in
private theorem c30 : Cut (present s) (2^585) 0 := oneCut s h eq 585 4124 (by decide +kernel)
include s h eq in
private theorem c31 : Cut (present s) (2^594) 0 := oneCut s h eq 594 132 (by decide +kernel)
include s h eq in
private theorem c32 : Cut (present s) (2^630) 0 := oneCut s h eq 630 5138 (by decide +kernel)
include s h eq in
private theorem c33 : Cut (present s) (2^675) 0 := oneCut s h eq 675 4124 (by decide +kernel)
include s h eq in
private theorem c34 : Cut (present s) (2^678) 0 := oneCut s h eq 678 4124 (by decide +kernel)
include s h eq in
private theorem c35 : Cut (present s) (2^679) 0 := oneCut s h eq 679 4124 (by decide +kernel)
include s h eq in
private theorem c36 : Cut (present s) (2^680) 0 := oneCut s h eq 680 4124 (by decide +kernel)
include s h eq in
private theorem c37 : Cut (present s) (2^681) 0 := oneCut s h eq 681 4124 (by decide +kernel)
include s h eq in
private theorem c38 : Cut (present s) (2^684) 0 := oneCut s h eq 684 96 (by decide +kernel)
include s h eq in
private theorem c39 : Cut (present s) (2^696) 0 := oneCut s h eq 696 96 (by decide +kernel)
include s h eq in
private theorem c40 : Cut (present s) (2^702) 0 := oneCut s h eq 702 96 (by decide +kernel)
include s h eq in
private theorem c41 : Cut (present s) (2^720) 0 := oneCut s h eq 720 96 (by decide +kernel)
include s h eq in
private theorem c42 : Cut (present s) (2^726) 0 := oneCut s h eq 726 96 (by decide +kernel)
include s h eq in
private theorem c43 : Cut (present s) (2^1575) 0 := oneCut s h eq 1575 4450 (by decide +kernel)
include s h eq in
private theorem c44 : Cut (present s) (2^1576) 0 := oneCut s h eq 1576 4450 (by decide +kernel)
include s h eq in
private theorem c45 : Cut (present s) (2^1577) 0 := oneCut s h eq 1577 4450 (by decide +kernel)
include s h eq in
private theorem c46 : Cut (present s) (2^1578) 0 := oneCut s h eq 1578 5148 (by decide +kernel)
include s h eq in
private theorem c47 : Cut (present s) (2^1579) 0 := oneCut s h eq 1579 5148 (by decide +kernel)
include s h eq in
private theorem c48 : Cut (present s) (2^1580) 0 := oneCut s h eq 1580 5148 (by decide +kernel)
include s h eq in
private theorem c49 : Cut (present s) (2^1581) 0 := oneCut s h eq 1581 5148 (by decide +kernel)
include s h eq in
private theorem c50 : Cut (present s) (2^1582) 0 := oneCut s h eq 1582 5148 (by decide +kernel)
include s h eq in
private theorem c51 : Cut (present s) (2^1583) 0 := oneCut s h eq 1583 5148 (by decide +kernel)
include s h eq in
private theorem c52 : Cut (present s) (2^1599) 0 := oneCut s h eq 1599 4450 (by decide +kernel)
include s h eq in
private theorem c53 : Cut (present s) (2^1600) 0 := oneCut s h eq 1600 4450 (by decide +kernel)
include s h eq in
private theorem c54 : Cut (present s) (2^1601) 0 := oneCut s h eq 1601 4450 (by decide +kernel)
include s h eq in
private theorem c55 : Cut (present s) (2^1602) 0 := oneCut s h eq 1602 1040 (by decide +kernel)
include s h eq in
private theorem c56 : Cut (present s) (2^1603) 0 := oneCut s h eq 1603 1040 (by decide +kernel)
include s h eq in
private theorem c57 : Cut (present s) (2^1604) 0 := oneCut s h eq 1604 1040 (by decide +kernel)
include s h eq in
private theorem c58 : Cut (present s) (2^1605) 0 := oneCut s h eq 1605 1040 (by decide +kernel)
include s h eq in
private theorem c59 : Cut (present s) (2^1606) 0 := oneCut s h eq 1606 1040 (by decide +kernel)
include s h eq in
private theorem c60 : Cut (present s) (2^1607) 0 := oneCut s h eq 1607 1040 (by decide +kernel)
include s h eq in
private theorem c61 : Cut (present s) (2^1613) 0 := oneCut s h eq 1613 4450 (by decide +kernel)
include s h eq in
private theorem c62 : Cut (present s) (2^1616) 0 := oneCut s h eq 1616 5148 (by decide +kernel)
include s h eq in
private theorem c63 : Cut (present s) (2^1622) 0 := oneCut s h eq 1622 4124 (by decide +kernel)
include s h eq in
private theorem c64 : Cut (present s) (2^1628) 0 := oneCut s h eq 1628 4124 (by decide +kernel)
include s h eq in
private theorem c65 : Cut (present s) (2^1641) 0 := oneCut s h eq 1641 4124 (by decide +kernel)
include s h eq in
private theorem c66 : Cut (present s) (2^1642) 0 := oneCut s h eq 1642 4124 (by decide +kernel)
include s h eq in
private theorem c67 : Cut (present s) (2^1643) 0 := oneCut s h eq 1643 4124 (by decide +kernel)
include s h eq in
private theorem c68 : Cut (present s) (2^1647) 0 := oneCut s h eq 1647 544 (by decide +kernel)
include s h eq in
private theorem c69 : Cut (present s) (2^1648) 0 := oneCut s h eq 1648 544 (by decide +kernel)
include s h eq in
private theorem c70 : Cut (present s) (2^1649) 0 := oneCut s h eq 1649 544 (by decide +kernel)
include s h eq in
private theorem c71 : Cut (present s) (2^1650) 0 := oneCut s h eq 1650 544 (by decide +kernel)
include s h eq in
private theorem c72 : Cut (present s) (2^1651) 0 := oneCut s h eq 1651 544 (by decide +kernel)
include s h eq in
private theorem c73 : Cut (present s) (2^1652) 0 := oneCut s h eq 1652 544 (by decide +kernel)
include s h eq in
private theorem c74 : Cut (present s) (2^1653) 0 := oneCut s h eq 1653 544 (by decide +kernel)
include s h eq in
private theorem c75 : Cut (present s) (2^1654) 0 := oneCut s h eq 1654 544 (by decide +kernel)
include s h eq in
private theorem c76 : Cut (present s) (2^1655) 0 := oneCut s h eq 1655 544 (by decide +kernel)
include s h eq in
private theorem c77 : Cut (present s) (2^1661) 0 := oneCut s h eq 1661 544 (by decide +kernel)
include s h eq in
private theorem c78 : Cut (present s) (2^1664) 0 := oneCut s h eq 1664 544 (by decide +kernel)
include s h eq in
private theorem c79 : Cut (present s) (2^1667) 0 := oneCut s h eq 1667 544 (by decide +kernel)
include s h eq in
private theorem c80 : Cut (present s) (2^1670) 0 := oneCut s h eq 1670 544 (by decide +kernel)
include s h eq in
private theorem c81 : Cut (present s) (2^1673) 0 := oneCut s h eq 1673 544 (by decide +kernel)
include s h eq in
private theorem c82 : Cut (present s) (2^1676) 0 := oneCut s h eq 1676 544 (by decide +kernel)
include s h eq in
private theorem c83 : Cut (present s) (2^1679) 0 := oneCut s h eq 1679 544 (by decide +kernel)
include s h eq in
private theorem c84 : Cut (present s) (2^1685) 0 := oneCut s h eq 1685 544 (by decide +kernel)
include s h eq in
private theorem c85 : Cut (present s) (2^1688) 0 := oneCut s h eq 1688 544 (by decide +kernel)
include s h eq in
private theorem c86 : Cut (present s) (2^1691) 0 := oneCut s h eq 1691 544 (by decide +kernel)
include s h eq in
private theorem c87 : Cut (present s) (2^1694) 0 := oneCut s h eq 1694 544 (by decide +kernel)
include s h eq in
private theorem c88 : Cut (present s) (2^1697) 0 := oneCut s h eq 1697 544 (by decide +kernel)
include s h eq in
private theorem c89 : Cut (present s) (2^1700) 0 := oneCut s h eq 1700 544 (by decide +kernel)
include s h eq in
private theorem c90 : Cut (present s) (2^1703) 0 := oneCut s h eq 1703 544 (by decide +kernel)
include s h eq in
private theorem c91 : Cut (present s) (2^1737) 0 := oneCut s h eq 1737 4124 (by decide +kernel)
include s h eq in
private theorem c92 : Cut (present s) (2^1738) 0 := oneCut s h eq 1738 4124 (by decide +kernel)
include s h eq in
private theorem c93 : Cut (present s) (2^1739) 0 := oneCut s h eq 1739 4124 (by decide +kernel)
include s h eq in
private theorem c94 : Cut (present s) (2^1746) 0 := oneCut s h eq 1746 5442 (by decide +kernel)
include s h eq in
private theorem c95 : Cut (present s) (2^1747) 0 := oneCut s h eq 1747 5730 (by decide +kernel)
include s h eq in
private theorem c96 : Cut (present s) (2^1748) 0 := oneCut s h eq 1748 5442 (by decide +kernel)
include s h eq in
private theorem c97 : Cut (present s) (2^1749) 0 := oneCut s h eq 1749 1088 (by decide +kernel)
include s h eq in
private theorem c98 : Cut (present s) (2^1750) 0 := oneCut s h eq 1750 1088 (by decide +kernel)
include s h eq in
private theorem c99 : Cut (present s) (2^1751) 0 := oneCut s h eq 1751 1088 (by decide +kernel)
include s h eq in
private theorem c100 : Cut (present s) (2^1757) 0 := oneCut s h eq 1757 4712 (by decide +kernel)
include s h eq in
private theorem c101 : Cut (present s) (2^1760) 0 := oneCut s h eq 1760 4712 (by decide +kernel)
include s h eq in
private theorem c102 : Cut (present s) (2^1763) 0 := oneCut s h eq 1763 4712 (by decide +kernel)
include s h eq in
private theorem c103 : Cut (present s) (2^1766) 0 := oneCut s h eq 1766 4712 (by decide +kernel)
include s h eq in
private theorem c104 : Cut (present s) (2^1772) 0 := oneCut s h eq 1772 4712 (by decide +kernel)
include s h eq in
private theorem c105 : Cut (present s) (2^1781) 0 := oneCut s h eq 1781 5201 (by decide +kernel)
include s h eq in
private theorem c106 : Cut (present s) (2^1784) 0 := oneCut s h eq 1784 5138 (by decide +kernel)
include s h eq in
private theorem c107 : Cut (present s) (2^1787) 0 := oneCut s h eq 1787 4179 (by decide +kernel)
include s h eq in
private theorem c108 : Cut (present s) (2^1790) 0 := oneCut s h eq 1790 5148 (by decide +kernel)
include s h eq in
private theorem c109 : Cut (present s) (2^1796) 0 := oneCut s h eq 1796 4182 (by decide +kernel)
include s h eq in
private theorem c110 : Cut (present s) (2^1829) 0 := oneCut s h eq 1829 4124 (by decide +kernel)
include s h eq in
private theorem c111 : Cut (present s) (2^1832) 0 := oneCut s h eq 1832 4124 (by decide +kernel)
include s h eq in
private theorem c112 : Cut (present s) (2^1835) 0 := oneCut s h eq 1835 4124 (by decide +kernel)
include s h eq in
private theorem c113 : Cut (present s) (2^1838) 0 := oneCut s h eq 1838 96 (by decide +kernel)
include s h eq in
private theorem c114 : Cut (present s) (2^1841) 0 := oneCut s h eq 1841 96 (by decide +kernel)
include s h eq in
private theorem c115 : Cut (present s) (2^2037) 0 := oneCut s h eq 2037 132 (by decide +kernel)
include s h eq in
private theorem c116 : Cut (present s) (2^2350) 0 := oneCut s h eq 2350 5148 (by decide +kernel)
include s h eq in
private theorem c117 : Cut (present s) (2^2374) 0 := oneCut s h eq 2374 1040 (by decide +kernel)
include s h eq in
private theorem c118 : Cut (present s) (2^2387) 0 := oneCut s h eq 2387 5458 (by decide +kernel)
include s h eq in
private theorem c119 : Cut (present s) (2^535 ||| 2^1593) 0 := pairCut s h eq 1593 535 68164626 (by decide +kernel)
include s h eq in
private theorem c120 : Cut (present s) (2^535 ||| 2^1570) 0 := pairCut s h eq 1570 535 470947988 (by decide +kernel)
include s h eq in
private theorem c121 : Cut (present s) (2^535 ||| 2^1594) 0 := pairCut s h eq 1594 535 68164626 (by decide +kernel)
include s h eq in
private theorem c122 : Cut (present s) (2^535 ||| 2^1744) 0 := pairCut s h eq 1744 535 75502657 (by decide +kernel)
include s h eq in
private theorem c123 : Cut (present s) (2^1557 ||| 2^1558) 0 := pairCut s h eq 1557 1558 275255400 (by decide +kernel)
include s h eq in
private theorem c124 : Cut (present s) (2^1558 ||| 2^1559) 0 := pairCut s h eq 1559 1558 275255400 (by decide +kernel)
include s h eq in
private theorem c125 : Cut (present s) (2^531 ||| 2^535) 0 := pairCut s h eq 531 535 9437328 (by decide +kernel)
include s h eq in
private theorem c126 : Cut (present s) (2^534 ||| 2^535) 0 := pairCut s h eq 534 535 9437328 (by decide +kernel)
include s h eq in
private theorem c127 : Cut (present s) (2^535 ||| 2^537) 0 := pairCut s h eq 537 535 9437328 (by decide +kernel)
include s h eq in
private theorem c128 : Cut (present s) (2^606 ||| 2^1558) 0 := pairCut s h eq 606 1558 339940456 (by decide +kernel)
include s h eq in
private theorem c129 : Cut (present s) (2^535 ||| 2^536) 0 := pairCut s h eq 536 535 9437328 (by decide +kernel)
include s h eq in
private theorem c130 : Cut (present s) (2^417 ||| 2^1558 ||| 2^1569) 0 := manyCut s h eq {417,1558,1569} {5,6} {1} 1 (by decide +kernel)
include s h eq in
private theorem c131 : Cut (present s) (2^417 ||| 2^1743) 0 := pairCut s h eq 1743 417 469833312 (by decide +kernel)
include s h eq in
private theorem c132 : Cut (present s) (2^536 ||| 2^1571) 0 := pairCut s h eq 1571 536 470947988 (by decide +kernel)
include s h eq in
private theorem c133 : Cut (present s) (2^536 ||| 2^1595) 0 := pairCut s h eq 1595 536 68164626 (by decide +kernel)
include s h eq in
private theorem c134 : Cut (present s) (2^536 ||| 2^1619) 0 := pairCut s h eq 1619 536 68164626 (by decide +kernel)
include s h eq in
private theorem c135 : Cut (present s) (2^536 ||| 2^1745) 0 := pairCut s h eq 1745 536 75502657 (by decide +kernel)
include s h eq in
private theorem c136 : Cut (present s) (2^1559 ||| 2^1594) 0 := pairCut s h eq 1594 1559 275255400 (by decide +kernel)
include s h eq in
private theorem c137 : Cut (present s) (2^536 ||| 2^1744) 0 := pairCut s h eq 1744 536 75502657 (by decide +kernel)
include s h eq in
private theorem c138 : Cut (present s) (2^417 ||| 2^1559 ||| 2^1570) 0 := manyCut s h eq {417,1559,1570} {5,6} {1} 1 (by decide +kernel)
include s h eq in
private theorem c139 : Cut (present s) (2^531 ||| 2^536) 0 := pairCut s h eq 531 536 9437328 (by decide +kernel)
include s h eq in
private theorem c140 : Cut (present s) (2^534 ||| 2^536) 0 := pairCut s h eq 534 536 9437328 (by decide +kernel)
include s h eq in
private theorem c141 : Cut (present s) (2^536 ||| 2^537) 0 := pairCut s h eq 537 536 9437328 (by decide +kernel)
include s h eq in
private theorem c142 : Cut (present s) (2^606 ||| 2^1559) 0 := pairCut s h eq 606 1559 339940456 (by decide +kernel)
include s h eq in
private theorem c143 : Cut (present s) 0 (2^536) := propagate (add 679 (c35 s h eq) (add 490 (c12 s h eq) (add 499 (c16 s h eq) (add 511 (c21 s h eq) (add 1576 (c44 s h eq) (add 1579 (c47 s h eq) (add 2350 (c116 s h eq) (add 1582 (c50 s h eq) (add 2374 (c117 s h eq) (add 1600 (c53 s h eq) (add 1603 (c56 s h eq) (add 1606 (c59 s h eq) (add 1750 (c98 s h eq) (add 1738 (c92 s h eq) (add 1747 (c95 s h eq) (add 1654 (c75 s h eq) (add 1651 (c72 s h eq) (add 1642 (c66 s h eq) (add 1648 (c69 s h eq) (add 512 (c22 s h eq) (add 513 (c23 s h eq) (add 516 (c24 s h eq) (add 522 (c25 s h eq) (add 405 (c6 s h eq) (add 540 (c26 s h eq) (add 546 (c27 s h eq) (add 675 (c33 s h eq) (add 678 (c34 s h eq) (add 680 (c36 s h eq) (add 552 (c28 s h eq) (add 681 (c37 s h eq) (add 426 (c7 s h eq) (add 684 (c38 s h eq) (add 558 (c29 s h eq) (add 696 (c39 s h eq) (add 441 (c8 s h eq) (add 702 (c40 s h eq) (add 450 (c9 s h eq) (add 585 (c30 s h eq) (add 462 (c10 s h eq) (add 720 (c41 s h eq) (add 594 (c31 s h eq) (add 726 (c42 s h eq) (add 630 (c32 s h eq) (add 489 (c11 s h eq) (add 491 (c13 s h eq) (add 495 (c14 s h eq) (add 498 (c15 s h eq) (add 500 (c17 s h eq) (add 510 (c20 s h eq) (add 501 (c18 s h eq) (add 507 (c19 s h eq) (add 1602 (c55 s h eq) (add 1605 (c58 s h eq) (add 1575 (c43 s h eq) (add 1737 (c91 s h eq) (add 1641 (c65 s h eq) (add 1578 (c46 s h eq) (add 1581 (c49 s h eq) (add 1647 (c68 s h eq) (add 2037 (c115 s h eq) (add 1746 (c94 s h eq) (add 1650 (c71 s h eq) (add 1749 (c97 s h eq) (add 1653 (c74 s h eq) (add 1599 (c52 s h eq) (add 535 (c2 s h) (add 1593 (c119 s h eq) (add 1570 (c120 s h eq) (add 1594 (c121 s h eq) (add 1744 (c122 s h eq) (add 531 (c125 s h eq) (add 534 (c126 s h eq) (add 537 (c127 s h eq) (add 1558 (c4 s h) (add 1557 (c123 s h eq) (add 606 (c128 s h eq) (add 417 (c1 s h) (add 1743 (c131 s h eq) (add 1569 (c130 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c144 : Cut (present s) (2^535) 0 := propagate (add 536 (c143 s h eq) (add 0 (c129 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c145 : Cut (present s) (2^1571) 0 := propagate (add 536 (c143 s h eq) (add 0 (c132 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c146 : Cut (present s) (2^1595) 0 := propagate (add 536 (c143 s h eq) (add 0 (c133 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c147 : Cut (present s) (2^1619) 0 := propagate (add 536 (c143 s h eq) (add 0 (c134 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c148 : Cut (present s) (2^1745) 0 := propagate (add 536 (c143 s h eq) (add 0 (c135 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c149 : Cut (present s) (2^1744) 0 := propagate (add 536 (c143 s h eq) (add 0 (c137 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c150 : Cut (present s) (2^531) 0 := propagate (add 536 (c143 s h eq) (add 0 (c139 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c151 : Cut (present s) (2^534) 0 := propagate (add 536 (c143 s h eq) (add 0 (c140 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c152 : Cut (present s) (2^537) 0 := propagate (add 536 (c143 s h eq) (add 0 (c141 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c153 : Cut (present s) 0 (2^1559) := propagate (add 1745 (c148 s h eq) (add 1661 (c77 s h eq) (add 1784 (c106 s h eq) (add 1655 (c76 s h eq) (add 1781 (c105 s h eq) (add 1652 (c73 s h eq) (add 1649 (c70 s h eq) (add 1772 (c104 s h eq) (add 1643 (c67 s h eq) (add 1766 (c103 s h eq) (add 1763 (c102 s h eq) (add 1760 (c101 s h eq) (add 1757 (c100 s h eq) (add 1628 (c64 s h eq) (add 1751 (c99 s h eq) (add 1622 (c63 s h eq) (add 1748 (c96 s h eq) (add 1787 (c107 s h eq) (add 1790 (c108 s h eq) (add 2387 (c118 s h eq) (add 1616 (c62 s h eq) (add 1613 (c61 s h eq) (add 1739 (c93 s h eq) (add 1607 (c60 s h eq) (add 1604 (c57 s h eq) (add 1601 (c54 s h eq) (add 1619 (c147 s h eq) (add 1841 (c114 s h eq) (add 1583 (c51 s h eq) (add 1838 (c113 s h eq) (add 1580 (c48 s h eq) (add 1835 (c112 s h eq) (add 1577 (c45 s h eq) (add 1832 (c111 s h eq) (add 1703 (c90 s h eq) (add 1829 (c110 s h eq) (add 1700 (c89 s h eq) (add 1595 (c146 s h eq) (add 1697 (c88 s h eq) (add 1694 (c87 s h eq) (add 1691 (c86 s h eq) (add 1688 (c85 s h eq) (add 1571 (c145 s h eq) (add 1685 (c84 s h eq) (add 1679 (c83 s h eq) (add 1676 (c82 s h eq) (add 1673 (c81 s h eq) (add 1670 (c80 s h eq) (add 1796 (c109 s h eq) (add 1667 (c79 s h eq) (add 1664 (c78 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c154 : Cut (present s) (2^1558) 0 := propagate (add 1559 (c153 s h eq) (add 0 (c124 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c155 : Cut (present s) (2^1594) 0 := propagate (add 1559 (c153 s h eq) (add 0 (c136 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c156 : Cut (present s) (2^606) 0 := propagate (add 1559 (c153 s h eq) (add 0 (c142 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c157 : Cut (present s) 0 (2^1570) := propagate (add 1594 (c155 s h eq) (add 1648 (c69 s h eq) (add 1642 (c66 s h eq) (add 1651 (c72 s h eq) (add 1654 (c75 s h eq) (add 1747 (c95 s h eq) (add 1738 (c92 s h eq) (add 1750 (c98 s h eq) (add 1606 (c59 s h eq) (add 1603 (c56 s h eq) (add 1600 (c53 s h eq) (add 2374 (c117 s h eq) (add 1582 (c50 s h eq) (add 2350 (c116 s h eq) (add 1579 (c47 s h eq) (add 1576 (c44 s h eq) (add 1744 (c149 s h eq) (add 1558 (c154 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c158 : Cut (present s) 0 (2^417) := propagate (add 606 (c156 s h eq) (add 507 (c19 s h eq) (add 510 (c20 s h eq) (add 501 (c18 s h eq) (add 511 (c21 s h eq) (add 499 (c16 s h eq) (add 498 (c15 s h eq) (add 495 (c14 s h eq) (add 490 (c12 s h eq) (add 489 (c11 s h eq) (add 630 (c32 s h eq) (add 726 (c42 s h eq) (add 594 (c31 s h eq) (add 720 (c41 s h eq) (add 462 (c10 s h eq) (add 585 (c30 s h eq) (add 450 (c9 s h eq) (add 702 (c40 s h eq) (add 441 (c8 s h eq) (add 696 (c39 s h eq) (add 558 (c29 s h eq) (add 684 (c38 s h eq) (add 426 (c7 s h eq) (add 681 (c37 s h eq) (add 552 (c28 s h eq) (add 679 (c35 s h eq) (add 678 (c34 s h eq) (add 675 (c33 s h eq) (add 546 (c27 s h eq) (add 2037 (c115 s h eq) (add 540 (c26 s h eq) (add 537 (c152 s h eq) (add 535 (c144 s h eq) (add 534 (c151 s h eq) (add 405 (c6 s h eq) (add 531 (c150 s h eq) (add 522 (c25 s h eq) (add 516 (c24 s h eq) (add 513 (c23 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c159 : Cut (present s) 0 0 := propagate (add 1570 (c157 s h eq) (add 417 (c158 s h eq) (add 1559 (c153 s h eq) (add 0 (c138 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
theorem close : False := c159 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch17x14
