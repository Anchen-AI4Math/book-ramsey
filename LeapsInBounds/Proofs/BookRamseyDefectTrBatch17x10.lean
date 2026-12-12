module
public import LeapsInBounds.Proofs.BookRamseyDefectTrColorCut
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch17x10
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {r d : Mat} (s : Layout r 17) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 8724818016)
include s h in
private theorem c0 : Cut (present s) 0 (2^680 ||| 2^679 ||| 2^536 ||| 2^535 ||| 2^512 ||| 2^511 ||| 2^500 ||| 2^499 ||| 2^491 ||| 2^490) := twoCut s h 0 1 2 (by decide +kernel)
include s h in
private theorem c1 : Cut (present s) 0 414188520216775168309491905660739864590685897797809833465894191310109988697490352891083259581876271648067823561717389175222022953285695406172224485861685155349042264829958214612416911311549827557606311776820198452999866759794100253069991793343809756325678244323025860363972243364371125269508909540160507570290688 := fullCut s h 1 0 (by decide +kernel)
include s h in
private theorem c2 : Cut (present s) 0 4417837447841865900066689543189578896986287084293146542598139064537288903714291130234725768672139304101941206953318266262391852701848091232306005724741015368345667770284902425217887446737044835351136985018733322472908570368728067551722810828752336802977773745210430552627279555242953734109523152039608822850241743327335377202899426688842429362579169061561420190821199386923097855059482462141035011044578194224364598073885772340818090024318179633877599026629466930384654026485251705605205021574272726673513002951020397724071530849283764690469163608506160091352271988424441231678234601668880834867337077707657307343739203395218493192056225413623235033939761565770644336188202277443219331883265635102437401039072133120 := fullCut s h 1 1 (by decide +kernel)
include s h in
private theorem c3 : Cut (present s) 0 15779788120757327783552185883139624980685597006697013687563645228283523017025337350193982200859876046202613670516925857940309467634033624367665496821000189686138509064103174119395191236445213213601340709753389805869503791993954499153886866946523438810547442192933362103085948956192101797166339568178190287935563036550807992651262513661876532079596009967426492698005766827495901023988578275492008729458527787797339333219759666890694462404295338251166165207937944710130495102273828832397196547899949620842428241596233346140515036641268766176636973390938396607428796299898952889676646232138463023665520209367754866688 := fullCut s h 2 0 (by decide +kernel)
include s h in
private theorem c4 : Cut (present s) 0 4417837447841865900066689543189578896986287084293146542598139064537288903714291130234725768672139304101941206953318266262391852701848091232306005724741015368345667770284902425217887446737117233630543898040447029793969251587120870836888769432161306630087251632496357501828748798183533716385054943699265204872580370421038060172625069369821149253207911457478916049308719449650097435856702077758571618221895759816286134843762998647120279196346757307556909988244846200427836307480981079078556675248936451864344322378025330851056463104671115117038976082386615840350979058966941471550187485672804274856594171559717377385951195109522835032427021334745245985691039456911321522512335445807034963731504656657600663969951907840 := fullCut s h 2 1 (by decide +kernel)
include s h in
private theorem c5 : Cut (present s) 0 36190922215573502700294640393785302323870007260453286720713173161241584635080439540705277124281672522872485721996480827114805821902475082684387778024737121207891462410327775701961496768245340760860943129517639051699688959793065839752531518946943381116605546153554107711424043436200700785635266742682920904704302863426310405512335328070687093015542447916415738210255441382965515569092015996703287926582497497991676775452662394948694274027115182867750593476314730952879191418966644428610432941791254204143638073490850679194964915452903374685414792795188310816247311387675797063561221076646882906693226415636684586996771015139309883230640018086953922962399326277090956750116622320903412745787245240400736681497944993562624 := fullCut s h 2 2 (by decide +kernel)
include s h eq in
private theorem c6 : Cut (present s) (2^511) 0 := oneCut s h eq 511 136 (by decide +kernel)
include s h eq in
private theorem c7 : Cut (present s) (2^512) 0 := oneCut s h eq 512 136 (by decide +kernel)
include s h eq in
private theorem c8 : Cut (present s) (2^535) 0 := oneCut s h eq 535 4173 (by decide +kernel)
include s h eq in
private theorem c9 : Cut (present s) (2^536) 0 := oneCut s h eq 536 4173 (by decide +kernel)
include s h eq in
private theorem c10 : Cut (present s) (2^679) 0 := oneCut s h eq 679 192 (by decide +kernel)
include s h eq in
private theorem c11 : Cut (present s) (2^680) 0 := oneCut s h eq 680 192 (by decide +kernel)
include s h eq in
private theorem c12 : Cut (present s) (2^807) 0 := oneCut s h eq 807 4173 (by decide +kernel)
include s h eq in
private theorem c13 : Cut (present s) (2^808) 0 := oneCut s h eq 808 4173 (by decide +kernel)
include s h eq in
private theorem c14 : Cut (present s) (2^811) 0 := oneCut s h eq 811 5196 (by decide +kernel)
include s h eq in
private theorem c15 : Cut (present s) (2^814) 0 := oneCut s h eq 814 4173 (by decide +kernel)
include s h eq in
private theorem c16 : Cut (present s) (2^825) 0 := oneCut s h eq 825 4300 (by decide +kernel)
include s h eq in
private theorem c17 : Cut (present s) (2^826) 0 := oneCut s h eq 826 4300 (by decide +kernel)
include s h eq in
private theorem c18 : Cut (present s) (2^835) 0 := oneCut s h eq 835 4297 (by decide +kernel)
include s h eq in
private theorem c19 : Cut (present s) (2^846) 0 := oneCut s h eq 846 5394 (by decide +kernel)
include s h eq in
private theorem c20 : Cut (present s) (2^852) 0 := oneCut s h eq 852 5388 (by decide +kernel)
include s h eq in
private theorem c21 : Cut (present s) (2^853) 0 := oneCut s h eq 853 5260 (by decide +kernel)
include s h eq in
private theorem c22 : Cut (present s) (2^855) 0 := oneCut s h eq 855 4125 (by decide +kernel)
include s h eq in
private theorem c23 : Cut (present s) (2^859) 0 := oneCut s h eq 859 5324 (by decide +kernel)
include s h eq in
private theorem c24 : Cut (present s) (2^874) 0 := oneCut s h eq 874 4300 (by decide +kernel)
include s h eq in
private theorem c25 : Cut (present s) (2^880) 0 := oneCut s h eq 880 1056 (by decide +kernel)
include s h eq in
private theorem c26 : Cut (present s) (2^901) 0 := oneCut s h eq 901 1028 (by decide +kernel)
include s h eq in
private theorem c27 : Cut (present s) (2^904) 0 := oneCut s h eq 904 4141 (by decide +kernel)
include s h eq in
private theorem c28 : Cut (present s) (2^915) 0 := oneCut s h eq 915 4300 (by decide +kernel)
include s h eq in
private theorem c29 : Cut (present s) (2^916) 0 := oneCut s h eq 916 4300 (by decide +kernel)
include s h eq in
private theorem c30 : Cut (present s) (2^919) 0 := oneCut s h eq 919 4173 (by decide +kernel)
include s h eq in
private theorem c31 : Cut (present s) (2^922) 0 := oneCut s h eq 922 4300 (by decide +kernel)
include s h eq in
private theorem c32 : Cut (present s) (2^925) 0 := oneCut s h eq 925 4297 (by decide +kernel)
include s h eq in
private theorem c33 : Cut (present s) (2^928) 0 := oneCut s h eq 928 4149 (by decide +kernel)
include s h eq in
private theorem c34 : Cut (present s) (2^939) 0 := oneCut s h eq 939 1056 (by decide +kernel)
include s h eq in
private theorem c35 : Cut (present s) (2^940) 0 := oneCut s h eq 940 1056 (by decide +kernel)
include s h eq in
private theorem c36 : Cut (present s) (2^943) 0 := oneCut s h eq 943 5170 (by decide +kernel)
include s h eq in
private theorem c37 : Cut (present s) (2^946) 0 := oneCut s h eq 946 1056 (by decide +kernel)
include s h eq in
private theorem c38 : Cut (present s) (2^949) 0 := oneCut s h eq 949 4156 (by decide +kernel)
include s h eq in
private theorem c39 : Cut (present s) (2^970) 0 := oneCut s h eq 970 1088 (by decide +kernel)
include s h eq in
private theorem c40 : Cut (present s) (2^976) 0 := oneCut s h eq 976 4173 (by decide +kernel)
include s h eq in
private theorem c41 : Cut (present s) (2^987) 0 := oneCut s h eq 987 72 (by decide +kernel)
include s h eq in
private theorem c42 : Cut (present s) (2^988) 0 := oneCut s h eq 988 72 (by decide +kernel)
include s h eq in
private theorem c43 : Cut (present s) (2^991) 0 := oneCut s h eq 991 72 (by decide +kernel)
include s h eq in
private theorem c44 : Cut (present s) (2^994) 0 := oneCut s h eq 994 72 (by decide +kernel)
include s h eq in
private theorem c45 : Cut (present s) (2^997) 0 := oneCut s h eq 997 72 (by decide +kernel)
include s h eq in
private theorem c46 : Cut (present s) (2^1015) 0 := oneCut s h eq 1015 1026 (by decide +kernel)
include s h eq in
private theorem c47 : Cut (present s) (2^1018) 0 := oneCut s h eq 1018 4179 (by decide +kernel)
include s h eq in
private theorem c48 : Cut (present s) (2^1032) 0 := oneCut s h eq 1032 72 (by decide +kernel)
include s h eq in
private theorem c49 : Cut (present s) (2^1033) 0 := oneCut s h eq 1033 72 (by decide +kernel)
include s h eq in
private theorem c50 : Cut (present s) (2^1035) 0 := oneCut s h eq 1035 72 (by decide +kernel)
include s h eq in
private theorem c51 : Cut (present s) (2^1039) 0 := oneCut s h eq 1039 72 (by decide +kernel)
include s h eq in
private theorem c52 : Cut (present s) (2^1060) 0 := oneCut s h eq 1060 5217 (by decide +kernel)
include s h eq in
private theorem c53 : Cut (present s) (2^1081) 0 := oneCut s h eq 1081 72 (by decide +kernel)
include s h eq in
private theorem c54 : Cut (present s) (2^1084) 0 := oneCut s h eq 1084 72 (by decide +kernel)
include s h eq in
private theorem c55 : Cut (present s) (2^1105) 0 := oneCut s h eq 1105 5488 (by decide +kernel)
include s h eq in
private theorem c56 : Cut (present s) (2^1108) 0 := oneCut s h eq 1108 4209 (by decide +kernel)
include s h eq in
private theorem c57 : Cut (present s) (2^1570) 0 := oneCut s h eq 1570 5832 (by decide +kernel)
include s h eq in
private theorem c58 : Cut (present s) (2^1575) 0 := oneCut s h eq 1575 4173 (by decide +kernel)
include s h eq in
private theorem c59 : Cut (present s) (2^1576) 0 := oneCut s h eq 1576 4173 (by decide +kernel)
include s h eq in
private theorem c60 : Cut (present s) (2^1577) 0 := oneCut s h eq 1577 4173 (by decide +kernel)
include s h eq in
private theorem c61 : Cut (present s) (2^1578) 0 := oneCut s h eq 1578 5196 (by decide +kernel)
include s h eq in
private theorem c62 : Cut (present s) (2^1579) 0 := oneCut s h eq 1579 5196 (by decide +kernel)
include s h eq in
private theorem c63 : Cut (present s) (2^1580) 0 := oneCut s h eq 1580 5196 (by decide +kernel)
include s h eq in
private theorem c64 : Cut (present s) (2^1581) 0 := oneCut s h eq 1581 4173 (by decide +kernel)
include s h eq in
private theorem c65 : Cut (present s) (2^1582) 0 := oneCut s h eq 1582 4173 (by decide +kernel)
include s h eq in
private theorem c66 : Cut (present s) (2^1583) 0 := oneCut s h eq 1583 4173 (by decide +kernel)
include s h eq in
private theorem c67 : Cut (present s) (2^1593) 0 := oneCut s h eq 1593 4300 (by decide +kernel)
include s h eq in
private theorem c68 : Cut (present s) (2^1594) 0 := oneCut s h eq 1594 4300 (by decide +kernel)
include s h eq in
private theorem c69 : Cut (present s) (2^1595) 0 := oneCut s h eq 1595 4300 (by decide +kernel)
include s h eq in
private theorem c70 : Cut (present s) (2^1602) 0 := oneCut s h eq 1602 4297 (by decide +kernel)
include s h eq in
private theorem c71 : Cut (present s) (2^1603) 0 := oneCut s h eq 1603 4297 (by decide +kernel)
include s h eq in
private theorem c72 : Cut (present s) (2^1604) 0 := oneCut s h eq 1604 4297 (by decide +kernel)
include s h eq in
private theorem c73 : Cut (present s) (2^1613) 0 := oneCut s h eq 1613 5832 (by decide +kernel)
include s h eq in
private theorem c74 : Cut (present s) (2^1616) 0 := oneCut s h eq 1616 5650 (by decide +kernel)
include s h eq in
private theorem c75 : Cut (present s) (2^1619) 0 := oneCut s h eq 1619 5720 (by decide +kernel)
include s h eq in
private theorem c76 : Cut (present s) (2^1622) 0 := oneCut s h eq 1622 5148 (by decide +kernel)
include s h eq in
private theorem c77 : Cut (present s) (2^1628) 0 := oneCut s h eq 1628 5148 (by decide +kernel)
include s h eq in
private theorem c78 : Cut (present s) (2^1641) 0 := oneCut s h eq 1641 4300 (by decide +kernel)
include s h eq in
private theorem c79 : Cut (present s) (2^1642) 0 := oneCut s h eq 1642 4300 (by decide +kernel)
include s h eq in
private theorem c80 : Cut (present s) (2^1643) 0 := oneCut s h eq 1643 4300 (by decide +kernel)
include s h eq in
private theorem c81 : Cut (present s) (2^1647) 0 := oneCut s h eq 1647 1056 (by decide +kernel)
include s h eq in
private theorem c82 : Cut (present s) (2^1648) 0 := oneCut s h eq 1648 1056 (by decide +kernel)
include s h eq in
private theorem c83 : Cut (present s) (2^1649) 0 := oneCut s h eq 1649 1056 (by decide +kernel)
include s h eq in
private theorem c84 : Cut (present s) (2^1650) 0 := oneCut s h eq 1650 4297 (by decide +kernel)
include s h eq in
private theorem c85 : Cut (present s) (2^1651) 0 := oneCut s h eq 1651 4297 (by decide +kernel)
include s h eq in
private theorem c86 : Cut (present s) (2^1652) 0 := oneCut s h eq 1652 4297 (by decide +kernel)
include s h eq in
private theorem c87 : Cut (present s) (2^1653) 0 := oneCut s h eq 1653 1056 (by decide +kernel)
include s h eq in
private theorem c88 : Cut (present s) (2^1654) 0 := oneCut s h eq 1654 1056 (by decide +kernel)
include s h eq in
private theorem c89 : Cut (present s) (2^1655) 0 := oneCut s h eq 1655 1056 (by decide +kernel)
include s h eq in
private theorem c90 : Cut (present s) (2^1661) 0 := oneCut s h eq 1661 5673 (by decide +kernel)
include s h eq in
private theorem c91 : Cut (present s) (2^1670) 0 := oneCut s h eq 1670 5132 (by decide +kernel)
include s h eq in
private theorem c92 : Cut (present s) (2^1673) 0 := oneCut s h eq 1673 4141 (by decide +kernel)
include s h eq in
private theorem c93 : Cut (present s) (2^1676) 0 := oneCut s h eq 1676 5164 (by decide +kernel)
include s h eq in
private theorem c94 : Cut (present s) (2^1679) 0 := oneCut s h eq 1679 4141 (by decide +kernel)
include s h eq in
private theorem c95 : Cut (present s) (2^1685) 0 := oneCut s h eq 1685 4300 (by decide +kernel)
include s h eq in
private theorem c96 : Cut (present s) (2^1688) 0 := oneCut s h eq 1688 4173 (by decide +kernel)
include s h eq in
private theorem c97 : Cut (present s) (2^1691) 0 := oneCut s h eq 1691 4300 (by decide +kernel)
include s h eq in
private theorem c98 : Cut (present s) (2^1694) 0 := oneCut s h eq 1694 4297 (by decide +kernel)
include s h eq in
private theorem c99 : Cut (present s) (2^1697) 0 := oneCut s h eq 1697 4149 (by decide +kernel)
include s h eq in
private theorem c100 : Cut (present s) (2^1700) 0 := oneCut s h eq 1700 4297 (by decide +kernel)
include s h eq in
private theorem c101 : Cut (present s) (2^1703) 0 := oneCut s h eq 1703 4149 (by decide +kernel)
include s h eq in
private theorem c102 : Cut (present s) (2^1737) 0 := oneCut s h eq 1737 1088 (by decide +kernel)
include s h eq in
private theorem c103 : Cut (present s) (2^1738) 0 := oneCut s h eq 1738 1088 (by decide +kernel)
include s h eq in
private theorem c104 : Cut (present s) (2^1739) 0 := oneCut s h eq 1739 1088 (by decide +kernel)
include s h eq in
private theorem c105 : Cut (present s) (2^1743) 0 := oneCut s h eq 1743 4173 (by decide +kernel)
include s h eq in
private theorem c106 : Cut (present s) (2^1744) 0 := oneCut s h eq 1744 4173 (by decide +kernel)
include s h eq in
private theorem c107 : Cut (present s) (2^1745) 0 := oneCut s h eq 1745 4173 (by decide +kernel)
include s h eq in
private theorem c108 : Cut (present s) (2^1747) 0 := oneCut s h eq 1747 5832 (by decide +kernel)
include s h eq in
private theorem c109 : Cut (present s) (2^1749) 0 := oneCut s h eq 1749 4173 (by decide +kernel)
include s h eq in
private theorem c110 : Cut (present s) (2^1750) 0 := oneCut s h eq 1750 4173 (by decide +kernel)
include s h eq in
private theorem c111 : Cut (present s) (2^1751) 0 := oneCut s h eq 1751 4173 (by decide +kernel)
include s h eq in
private theorem c112 : Cut (present s) (2^1757) 0 := oneCut s h eq 1757 72 (by decide +kernel)
include s h eq in
private theorem c113 : Cut (present s) (2^1760) 0 := oneCut s h eq 1760 72 (by decide +kernel)
include s h eq in
private theorem c114 : Cut (present s) (2^1763) 0 := oneCut s h eq 1763 72 (by decide +kernel)
include s h eq in
private theorem c115 : Cut (present s) (2^1766) 0 := oneCut s h eq 1766 72 (by decide +kernel)
include s h eq in
private theorem c116 : Cut (present s) (2^1772) 0 := oneCut s h eq 1772 72 (by decide +kernel)
include s h eq in
private theorem c117 : Cut (present s) (2^1781) 0 := oneCut s h eq 1781 5201 (by decide +kernel)
include s h eq in
private theorem c118 : Cut (present s) (2^1784) 0 := oneCut s h eq 1784 5138 (by decide +kernel)
include s h eq in
private theorem c119 : Cut (present s) (2^1787) 0 := oneCut s h eq 1787 4179 (by decide +kernel)
include s h eq in
private theorem c120 : Cut (present s) (2^1790) 0 := oneCut s h eq 1790 5832 (by decide +kernel)
include s h eq in
private theorem c121 : Cut (present s) (2^1796) 0 := oneCut s h eq 1796 5202 (by decide +kernel)
include s h eq in
private theorem c122 : Cut (present s) (2^1829) 0 := oneCut s h eq 1829 5193 (by decide +kernel)
include s h eq in
private theorem c123 : Cut (present s) (2^1832) 0 := oneCut s h eq 1832 5730 (by decide +kernel)
include s h eq in
private theorem c124 : Cut (present s) (2^1835) 0 := oneCut s h eq 1835 1088 (by decide +kernel)
include s h eq in
private theorem c125 : Cut (present s) (2^1838) 0 := oneCut s h eq 1838 5228 (by decide +kernel)
include s h eq in
private theorem c126 : Cut (present s) (2^1841) 0 := oneCut s h eq 1841 4173 (by decide +kernel)
include s h eq in
private theorem c127 : Cut (present s) (2^2037) 0 := oneCut s h eq 2037 4301 (by decide +kernel)
include s h eq in
private theorem c128 : Cut (present s) (2^2350) 0 := oneCut s h eq 2350 4173 (by decide +kernel)
include s h eq in
private theorem c129 : Cut (present s) (2^2374) 0 := oneCut s h eq 2374 1056 (by decide +kernel)
include s h eq in
private theorem c130 : Cut (present s) (2^2387) 0 := oneCut s h eq 2387 1088 (by decide +kernel)
include s h eq in
private theorem c131 : Cut (present s) (2^1557 ||| 2^1558) 0 := pairCut s h eq 1557 1558 201337976 (by decide +kernel)
include s h eq in
private theorem c132 : Cut (present s) (2^1558 ||| 2^1605) 0 := pairCut s h eq 1605 1558 303501847 (by decide +kernel)
include s h eq in
private theorem c133 : Cut (present s) (2^1558 ||| 2^1559) 0 := pairCut s h eq 1559 1558 201337976 (by decide +kernel)
include s h eq in
private theorem c134 : Cut (present s) (2^1558 ||| 2^1571) 0 := pairCut s h eq 1571 1558 201331912 (by decide +kernel)
include s h eq in
private theorem c135 : Cut (present s) (2^1558 ||| 2^1607) 0 := pairCut s h eq 1607 1558 303501847 (by decide +kernel)
include s h eq in
private theorem c136 : Cut (present s) (2^491 ||| 2^1569) 0 := pairCut s h eq 491 1569 67181128 (by decide +kernel)
include s h eq in
private theorem c137 : Cut (present s) (2^1558 ||| 2^1569 ||| 2^1601) 0 := manyCut s h eq {1558,1569,1601} {0} {2} 0 (by decide +kernel)
include s h eq in
private theorem c138 : Cut (present s) (2^1569 ||| 2^1664) 0 := pairCut s h eq 1664 1569 34079240 (by decide +kernel)
include s h eq in
private theorem c139 : Cut (present s) (2^1569 ||| 2^1667) 0 := pairCut s h eq 1667 1569 34079240 (by decide +kernel)
include s h eq in
private theorem c140 : Cut (present s) (2^1558 ||| 2^1748) 0 := pairCut s h eq 1748 1558 373691592 (by decide +kernel)
include s h eq in
private theorem c141 : Cut (present s) (2^1599 ||| 2^1601) 0 := pairCut s h eq 1601 1599 34603536 (by decide +kernel)
include s h eq in
private theorem c142 : Cut (present s) (2^1558 ||| 2^1599 ||| 2^1667) 0 := manyCut s h eq {1558,1599,1667} {0} {2} 0 (by decide +kernel)
include s h eq in
private theorem c143 : Cut (present s) (2^790 ||| 2^1558 ||| 2^1599) 0 := manyCut s h eq {790,1558,1599} {0,2} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c144 : Cut (present s) (2^499 ||| 2^1664) 0 := pairCut s h eq 499 1664 346825821 (by decide +kernel)
include s h eq in
private theorem c145 : Cut (present s) (2^491 ||| 2^1664) 0 := pairCut s h eq 491 1664 201331729 (by decide +kernel)
include s h eq in
private theorem c146 : Cut (present s) (2^500 ||| 2^1664) 0 := pairCut s h eq 500 1664 346825821 (by decide +kernel)
include s h ht in
private theorem c147 : Cut (present s) (2^490 ||| 2^802 ||| 2^1558) 0 := tintCut s h ht {490,802,1558} 0 1 (by decide +kernel)
include s h eq in
private theorem c148 : Cut (present s) (2^832 ||| 2^1599) 0 := pairCut s h eq 832 1599 336927776 (by decide +kernel)
include s h eq in
private theorem c149 : Cut (present s) (2^838 ||| 2^1599) 0 := pairCut s h eq 838 1599 336925986 (by decide +kernel)
include s h ht in
private theorem c150 : Cut (present s) (2^490 ||| 2^844 ||| 2^1558) 0 := tintCut s h ht {490,844,1558} 0 1 (by decide +kernel)
include s h eq in
private theorem c151 : Cut (present s) (2^490 ||| 2^847) 0 := pairCut s h eq 847 490 67246241 (by decide +kernel)
include s h ht in
private theorem c152 : Cut (present s) (2^490 ||| 2^850 ||| 2^1558) 0 := tintCut s h ht {490,850,1558} 0 1 (by decide +kernel)
include s h eq in
private theorem c153 : Cut (present s) (2^490 ||| 2^892) 0 := pairCut s h eq 892 490 69213217 (by decide +kernel)
include s h eq in
private theorem c154 : Cut (present s) (2^490 ||| 2^895) 0 := pairCut s h eq 895 490 354555921 (by decide +kernel)
include s h eq in
private theorem c155 : Cut (present s) (2^490 ||| 2^898) 0 := pairCut s h eq 898 490 69211427 (by decide +kernel)
include s h eq in
private theorem c156 : Cut (present s) (2^490 ||| 2^937) 0 := pairCut s h eq 937 490 69212353 (by decide +kernel)
include s h eq in
private theorem c157 : Cut (present s) (2^490 ||| 2^1012) 0 := pairCut s h eq 1012 490 337844305 (by decide +kernel)
include s h eq in
private theorem c158 : Cut (present s) (2^490 ||| 2^1021) 0 := pairCut s h eq 1021 490 274468956 (by decide +kernel)
include s h eq in
private theorem c159 : Cut (present s) (2^801 ||| 2^1746) 0 := pairCut s h eq 801 1746 71310658 (by decide +kernel)
include s h eq in
private theorem c160 : Cut (present s) (2^831 ||| 2^1746) 0 := pairCut s h eq 831 1746 151001162 (by decide +kernel)
include s h eq in
private theorem c161 : Cut (present s) (2^843 ||| 2^1746) 0 := pairCut s h eq 843 1746 151001666 (by decide +kernel)
include s h eq in
private theorem c162 : Cut (present s) (2^849 ||| 2^1746) 0 := pairCut s h eq 849 1746 67247426 (by decide +kernel)
include s h eq in
private theorem c163 : Cut (present s) (2^891 ||| 2^1746) 0 := pairCut s h eq 891 1746 151000353 (by decide +kernel)
include s h eq in
private theorem c164 : Cut (present s) (2^936 ||| 2^1746) 0 := pairCut s h eq 936 1746 100668720 (by decide +kernel)
include s h eq in
private theorem c165 : Cut (present s) (2^1011 ||| 2^1746) 0 := pairCut s h eq 1011 1746 71310658 (by decide +kernel)
include s h eq in
private theorem c166 : Cut (present s) (2^1599 ||| 2^1600) 0 := pairCut s h eq 1599 1600 34603536 (by decide +kernel)
include s h eq in
private theorem c167 : Cut (present s) (2^1600 ||| 2^1605) 0 := pairCut s h eq 1605 1600 34603536 (by decide +kernel)
include s h eq in
private theorem c168 : Cut (present s) (2^1571 ||| 2^1600) 0 := pairCut s h eq 1571 1600 167777480 (by decide +kernel)
include s h eq in
private theorem c169 : Cut (present s) (2^1600 ||| 2^1601) 0 := pairCut s h eq 1601 1600 34603536 (by decide +kernel)
include s h eq in
private theorem c170 : Cut (present s) (2^1600 ||| 2^1607) 0 := pairCut s h eq 1607 1600 34603536 (by decide +kernel)
include s h eq in
private theorem c171 : Cut (present s) (2^790 ||| 2^1600) 0 := pairCut s h eq 790 1600 201333296 (by decide +kernel)
include s h eq in
private theorem c172 : Cut (present s) (2^832 ||| 2^1600) 0 := pairCut s h eq 832 1600 336927776 (by decide +kernel)
include s h eq in
private theorem c173 : Cut (present s) (2^838 ||| 2^1600) 0 := pairCut s h eq 838 1600 336925986 (by decide +kernel)
include s h eq in
private theorem c174 : Cut (present s) (2^844 ||| 2^1600) 0 := pairCut s h eq 844 1600 201333920 (by decide +kernel)
include s h ht in
private theorem c175 : Cut (present s) (2^847 ||| 2^1600) 0 := tintCut s h ht {847,1600} 4 1 (by decide +kernel)
include s h ht in
private theorem c176 : Cut (present s) (2^850 ||| 2^1600) 0 := tintCut s h ht {850,1600} 4 1 (by decide +kernel)
include s h eq in
private theorem c177 : Cut (present s) (2^1557 ||| 2^1559) 0 := pairCut s h eq 1559 1557 201337976 (by decide +kernel)
include s h eq in
private theorem c178 : Cut (present s) (2^1557 ||| 2^1600 ||| 2^1667) 0 := manyCut s h eq {1557,1600,1667} {0} {2} 0 (by decide +kernel)
include s h ht in
private theorem c179 : Cut (present s) (2^490 ||| 2^802 ||| 2^1600) 0 := tintCut s h ht {490,802,1600} 0 1 (by decide +kernel)
include s h eq in
private theorem c180 : Cut (present s) (2^1559 ||| 2^1569 ||| 2^1600) 0 := manyCut s h eq {1559,1569,1600} {0} {2} 0 (by decide +kernel)
include s h eq in
private theorem c181 : Cut (present s) (2^1600 ||| 2^1748) 0 := pairCut s h eq 1748 1600 167777354 (by decide +kernel)
include s h eq in
private theorem c182 : Cut (present s) (2^1559 ||| 2^1606) 0 := pairCut s h eq 1559 1606 303501847 (by decide +kernel)
include s h eq in
private theorem c183 : Cut (present s) (2^1571 ||| 2^1606) 0 := pairCut s h eq 1571 1606 167777480 (by decide +kernel)
include s h eq in
private theorem c184 : Cut (present s) (2^1601 ||| 2^1606) 0 := pairCut s h eq 1601 1606 34603536 (by decide +kernel)
include s h eq in
private theorem c185 : Cut (present s) (2^1606 ||| 2^1607) 0 := pairCut s h eq 1607 1606 269946903 (by decide +kernel)
include s h eq in
private theorem c186 : Cut (present s) (2^1606 ||| 2^1664) 0 := pairCut s h eq 1664 1606 100670002 (by decide +kernel)
include s h eq in
private theorem c187 : Cut (present s) (2^1606 ||| 2^1667) 0 := pairCut s h eq 1667 1606 612178482 (by decide +kernel)
include s h eq in
private theorem c188 : Cut (present s) (2^1606 ||| 2^1748) 0 := pairCut s h eq 1748 1606 373691592 (by decide +kernel)
include s h eq in
private theorem c189 : Cut (present s) (2^1748) 0 := propagate (add 1570 (c57 s h eq) (add 1576 (c59 s h eq) (add 1579 (c62 s h eq) (add 2350 (c128 s h eq) (add 1582 (c65 s h eq) (add 1594 (c68 s h eq) (add 2374 (c129 s h eq) (add 1603 (c71 s h eq) (add 1750 (c110 s h eq) (add 1747 (c108 s h eq) (add 1738 (c103 s h eq) (add 1744 (c106 s h eq) (add 1654 (c88 s h eq) (add 1651 (c85 s h eq) (add 1642 (c79 s h eq) (add 1648 (c82 s h eq) (add 1558 (c140 s h eq) (add 1600 (c181 s h eq) (add 1606 (c188 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c190 : Cut (present s) (2^1746) 0 := propagate (add 807 (c12 s h eq) (add 1035 (c50 s h eq) (add 939 (c34 s h eq) (add 1032 (c48 s h eq) (add 846 (c19 s h eq) (add 915 (c28 s h eq) (add 852 (c20 s h eq) (add 855 (c22 s h eq) (add 825 (c16 s h eq) (add 987 (c41 s h eq) (add 801 (c159 s h eq) (add 831 (c160 s h eq) (add 843 (c161 s h eq) (add 849 (c162 s h eq) (add 891 (c163 s h eq) (add 936 (c164 s h eq) (add 1011 (c165 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c191 : Cut (present s) (2^1607) (2^1606) := propagate (add 1570 (c57 s h eq) (add 1576 (c59 s h eq) (add 1579 (c62 s h eq) (add 2350 (c128 s h eq) (add 1582 (c65 s h eq) (add 1594 (c68 s h eq) (add 2374 (c129 s h eq) (add 1603 (c71 s h eq) (add 1750 (c110 s h eq) (add 1747 (c108 s h eq) (add 1738 (c103 s h eq) (add 1744 (c106 s h eq) (add 1654 (c88 s h eq) (add 1651 (c85 s h eq) (add 1642 (c79 s h eq) (add 1648 (c82 s h eq) (add 1558 (c135 s h eq) (add 1600 (c170 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c192 : Cut (present s) (2^1558 ||| 2^1667) 0 := propagate (add 1602 (c70 s h eq) (add 1575 (c58 s h eq) (add 1737 (c102 s h eq) (add 1641 (c78 s h eq) (add 1578 (c61 s h eq) (add 1581 (c64 s h eq) (add 1743 (c105 s h eq) (add 1647 (c81 s h eq) (add 2037 (c127 s h eq) (add 1746 (c190 s h eq) (add 1650 (c84 s h eq) (add 1749 (c109 s h eq) (add 1653 (c87 s h eq) (add 1593 (c67 s h eq) (add 1569 (c139 s h eq) (add 1557 (c131 s h eq) (add 1605 (c132 s h eq) (add 1599 (c142 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c193 : Cut (present s) (2^1667) 0 := propagate (add 1570 (c57 s h eq) (add 1576 (c59 s h eq) (add 1579 (c62 s h eq) (add 2350 (c128 s h eq) (add 1582 (c65 s h eq) (add 1594 (c68 s h eq) (add 2374 (c129 s h eq) (add 1603 (c71 s h eq) (add 1750 (c110 s h eq) (add 1747 (c108 s h eq) (add 1738 (c103 s h eq) (add 1744 (c106 s h eq) (add 1654 (c88 s h eq) (add 1651 (c85 s h eq) (add 1642 (c79 s h eq) (add 1648 (c82 s h eq) (add 1602 (c70 s h eq) (add 1575 (c58 s h eq) (add 1737 (c102 s h eq) (add 1641 (c78 s h eq) (add 1578 (c61 s h eq) (add 1581 (c64 s h eq) (add 1743 (c105 s h eq) (add 1647 (c81 s h eq) (add 2037 (c127 s h eq) (add 1746 (c190 s h eq) (add 1650 (c84 s h eq) (add 1749 (c109 s h eq) (add 1653 (c87 s h eq) (add 1593 (c67 s h eq) (add 1569 (c139 s h eq) (add 1606 (c187 s h eq) (add 1558 (c192 s h eq) (add 1600 (c4 s h) (add 1599 (c166 s h eq) (add 1605 (c167 s h eq) (add 1557 (c178 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h ht eq in
private theorem c194 : Cut (present s) (2^490 ||| 2^1600) 0 := propagate (add 901 (c26 s h eq) (add 904 (c27 s h eq) (add 1033 (c49 s h eq) (add 1039 (c51 s h eq) (add 916 (c29 s h eq) (add 919 (c30 s h eq) (add 922 (c31 s h eq) (add 925 (c32 s h eq) (add 928 (c33 s h eq) (add 1060 (c52 s h eq) (add 808 (c13 s h eq) (add 811 (c14 s h eq) (add 940 (c35 s h eq) (add 2350 (c128 s h eq) (add 814 (c15 s h eq) (add 943 (c36 s h eq) (add 946 (c37 s h eq) (add 949 (c38 s h eq) (add 1081 (c53 s h eq) (add 826 (c17 s h eq) (add 1084 (c54 s h eq) (add 835 (c18 s h eq) (add 2374 (c129 s h eq) (add 970 (c39 s h eq) (add 976 (c40 s h eq) (add 1105 (c55 s h eq) (add 1108 (c56 s h eq) (add 853 (c21 s h eq) (add 859 (c23 s h eq) (add 988 (c42 s h eq) (add 991 (c43 s h eq) (add 994 (c44 s h eq) (add 997 (c45 s h eq) (add 874 (c24 s h eq) (add 880 (c25 s h eq) (add 1015 (c46 s h eq) (add 1018 (c47 s h eq) (add 850 (c176 s h ht) (add 847 (c175 s h ht) (add 844 (c174 s h eq) (add 838 (c173 s h eq) (add 832 (c172 s h eq) (add 790 (c171 s h eq) (add 892 (c153 s h eq) (add 895 (c154 s h eq) (add 898 (c155 s h eq) (add 937 (c156 s h eq) (add 1012 (c157 s h eq) (add 1021 (c158 s h eq) (add 802 (c179 s h ht) (add 0 (c2 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c195 : Cut (present s) (2^491 ||| 2^1600) (2^1607) := propagate (add 1602 (c70 s h eq) (add 1575 (c58 s h eq) (add 1737 (c102 s h eq) (add 1641 (c78 s h eq) (add 1578 (c61 s h eq) (add 1581 (c64 s h eq) (add 1743 (c105 s h eq) (add 1647 (c81 s h eq) (add 2037 (c127 s h eq) (add 1746 (c190 s h eq) (add 1650 (c84 s h eq) (add 1749 (c109 s h eq) (add 1653 (c87 s h eq) (add 1593 (c67 s h eq) (add 1667 (c193 s h eq) (add 1796 (c121 s h eq) (add 1670 (c91 s h eq) (add 1673 (c92 s h eq) (add 1676 (c93 s h eq) (add 1679 (c94 s h eq) (add 1685 (c95 s h eq) (add 1688 (c96 s h eq) (add 1691 (c97 s h eq) (add 1694 (c98 s h eq) (add 1697 (c99 s h eq) (add 1700 (c100 s h eq) (add 1829 (c122 s h eq) (add 1703 (c101 s h eq) (add 1832 (c123 s h eq) (add 1577 (c60 s h eq) (add 1835 (c124 s h eq) (add 1580 (c63 s h eq) (add 1838 (c125 s h eq) (add 1583 (c66 s h eq) (add 1841 (c126 s h eq) (add 1595 (c69 s h eq) (add 1748 (c189 s h eq) (add 1604 (c72 s h eq) (add 2387 (c130 s h eq) (add 1739 (c104 s h eq) (add 1613 (c73 s h eq) (add 1616 (c74 s h eq) (add 1745 (c107 s h eq) (add 1790 (c120 s h eq) (add 1619 (c75 s h eq) (add 1787 (c119 s h eq) (add 1622 (c76 s h eq) (add 1751 (c111 s h eq) (add 1628 (c77 s h eq) (add 1757 (c112 s h eq) (add 1760 (c113 s h eq) (add 1763 (c114 s h eq) (add 1766 (c115 s h eq) (add 1643 (c80 s h eq) (add 1772 (c116 s h eq) (add 1649 (c83 s h eq) (add 1652 (c86 s h eq) (add 1781 (c117 s h eq) (add 1655 (c89 s h eq) (add 1784 (c118 s h eq) (add 1661 (c90 s h eq) (add 1601 (c169 s h eq) (add 1571 (c168 s h eq) (add 1605 (c167 s h eq) (add 1599 (c166 s h eq) (add 1569 (c136 s h eq) (add 1664 (c145 s h eq) (add 1557 (c3 s h) (add 1559 (c5 s h) (add 0 (c177 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c196 : Cut (present s) (2^1559 ||| 2^1600) 0 := propagate (add 1602 (c70 s h eq) (add 1575 (c58 s h eq) (add 1737 (c102 s h eq) (add 1641 (c78 s h eq) (add 1578 (c61 s h eq) (add 1581 (c64 s h eq) (add 1743 (c105 s h eq) (add 1647 (c81 s h eq) (add 2037 (c127 s h eq) (add 1746 (c190 s h eq) (add 1650 (c84 s h eq) (add 1749 (c109 s h eq) (add 1653 (c87 s h eq) (add 1593 (c67 s h eq) (add 1605 (c167 s h eq) (add 1599 (c166 s h eq) (add 1557 (c177 s h eq) (add 1569 (c180 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h ht eq in
private theorem c197 : Cut (present s) (2^1600) (2^1607) := propagate (add 1667 (c193 s h eq) (add 1796 (c121 s h eq) (add 1670 (c91 s h eq) (add 1673 (c92 s h eq) (add 1676 (c93 s h eq) (add 1679 (c94 s h eq) (add 1685 (c95 s h eq) (add 1688 (c96 s h eq) (add 1691 (c97 s h eq) (add 1694 (c98 s h eq) (add 1697 (c99 s h eq) (add 1700 (c100 s h eq) (add 1829 (c122 s h eq) (add 1703 (c101 s h eq) (add 1832 (c123 s h eq) (add 1577 (c60 s h eq) (add 1835 (c124 s h eq) (add 1580 (c63 s h eq) (add 1838 (c125 s h eq) (add 1583 (c66 s h eq) (add 1841 (c126 s h eq) (add 1595 (c69 s h eq) (add 1748 (c189 s h eq) (add 1604 (c72 s h eq) (add 2387 (c130 s h eq) (add 1739 (c104 s h eq) (add 1613 (c73 s h eq) (add 1616 (c74 s h eq) (add 1745 (c107 s h eq) (add 1790 (c120 s h eq) (add 1619 (c75 s h eq) (add 1787 (c119 s h eq) (add 1622 (c76 s h eq) (add 1751 (c111 s h eq) (add 1628 (c77 s h eq) (add 1757 (c112 s h eq) (add 1760 (c113 s h eq) (add 1763 (c114 s h eq) (add 1766 (c115 s h eq) (add 1643 (c80 s h eq) (add 1772 (c116 s h eq) (add 1649 (c83 s h eq) (add 1652 (c86 s h eq) (add 1781 (c117 s h eq) (add 1655 (c89 s h eq) (add 1784 (c118 s h eq) (add 1661 (c90 s h eq) (add 512 (c7 s h eq) (add 679 (c10 s h eq) (add 680 (c11 s h eq) (add 536 (c9 s h eq) (add 535 (c8 s h eq) (add 511 (c6 s h eq) (add 1571 (c168 s h eq) (add 1601 (c169 s h eq) (add 490 (c194 s h ht eq) (add 491 (c195 s h eq) (add 1559 (c196 s h eq) (add 1664 (c5 s h) (add 499 (c144 s h eq) (add 500 (c146 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h ht eq in
private theorem c198 : Cut (present s) (2^1558 ||| 2^1664) 0 := propagate (add 1602 (c70 s h eq) (add 1575 (c58 s h eq) (add 1737 (c102 s h eq) (add 1641 (c78 s h eq) (add 1578 (c61 s h eq) (add 1581 (c64 s h eq) (add 1743 (c105 s h eq) (add 1647 (c81 s h eq) (add 2037 (c127 s h eq) (add 1746 (c190 s h eq) (add 1650 (c84 s h eq) (add 1749 (c109 s h eq) (add 1653 (c87 s h eq) (add 1593 (c67 s h eq) (add 512 (c7 s h eq) (add 679 (c10 s h eq) (add 680 (c11 s h eq) (add 536 (c9 s h eq) (add 535 (c8 s h eq) (add 511 (c6 s h eq) (add 901 (c26 s h eq) (add 904 (c27 s h eq) (add 1033 (c49 s h eq) (add 1039 (c51 s h eq) (add 916 (c29 s h eq) (add 919 (c30 s h eq) (add 922 (c31 s h eq) (add 925 (c32 s h eq) (add 928 (c33 s h eq) (add 1060 (c52 s h eq) (add 808 (c13 s h eq) (add 811 (c14 s h eq) (add 940 (c35 s h eq) (add 2350 (c128 s h eq) (add 814 (c15 s h eq) (add 943 (c36 s h eq) (add 946 (c37 s h eq) (add 949 (c38 s h eq) (add 1081 (c53 s h eq) (add 826 (c17 s h eq) (add 1084 (c54 s h eq) (add 835 (c18 s h eq) (add 2374 (c129 s h eq) (add 970 (c39 s h eq) (add 976 (c40 s h eq) (add 1105 (c55 s h eq) (add 1108 (c56 s h eq) (add 853 (c21 s h eq) (add 859 (c23 s h eq) (add 988 (c42 s h eq) (add 991 (c43 s h eq) (add 994 (c44 s h eq) (add 997 (c45 s h eq) (add 874 (c24 s h eq) (add 880 (c25 s h eq) (add 1015 (c46 s h eq) (add 1018 (c47 s h eq) (add 1605 (c132 s h eq) (add 1557 (c131 s h eq) (add 1569 (c138 s h eq) (add 499 (c144 s h eq) (add 491 (c145 s h eq) (add 500 (c146 s h eq) (add 1599 (c3 s h) (add 490 (c0 s h) (add 790 (c143 s h eq) (add 832 (c148 s h eq) (add 838 (c149 s h eq) (add 847 (c151 s h eq) (add 892 (c153 s h eq) (add 895 (c154 s h eq) (add 898 (c155 s h eq) (add 937 (c156 s h eq) (add 1012 (c157 s h eq) (add 1021 (c158 s h eq) (add 802 (c147 s h ht) (add 844 (c150 s h ht) (add 850 (c152 s h ht) (add 0 (c2 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h ht eq in
private theorem c199 : Cut (present s) 0 (2^1606) := propagate (add 1570 (c57 s h eq) (add 1576 (c59 s h eq) (add 1579 (c62 s h eq) (add 2350 (c128 s h eq) (add 1582 (c65 s h eq) (add 1594 (c68 s h eq) (add 2374 (c129 s h eq) (add 1603 (c71 s h eq) (add 1750 (c110 s h eq) (add 1747 (c108 s h eq) (add 1738 (c103 s h eq) (add 1744 (c106 s h eq) (add 1654 (c88 s h eq) (add 1651 (c85 s h eq) (add 1642 (c79 s h eq) (add 1648 (c82 s h eq) (add 1667 (c193 s h eq) (add 1796 (c121 s h eq) (add 1670 (c91 s h eq) (add 1673 (c92 s h eq) (add 1676 (c93 s h eq) (add 1679 (c94 s h eq) (add 1685 (c95 s h eq) (add 1688 (c96 s h eq) (add 1691 (c97 s h eq) (add 1694 (c98 s h eq) (add 1697 (c99 s h eq) (add 1700 (c100 s h eq) (add 1829 (c122 s h eq) (add 1703 (c101 s h eq) (add 1832 (c123 s h eq) (add 1577 (c60 s h eq) (add 1835 (c124 s h eq) (add 1580 (c63 s h eq) (add 1838 (c125 s h eq) (add 1583 (c66 s h eq) (add 1841 (c126 s h eq) (add 1595 (c69 s h eq) (add 1748 (c189 s h eq) (add 1604 (c72 s h eq) (add 2387 (c130 s h eq) (add 1739 (c104 s h eq) (add 1613 (c73 s h eq) (add 1616 (c74 s h eq) (add 1745 (c107 s h eq) (add 1790 (c120 s h eq) (add 1619 (c75 s h eq) (add 1787 (c119 s h eq) (add 1622 (c76 s h eq) (add 1751 (c111 s h eq) (add 1628 (c77 s h eq) (add 1757 (c112 s h eq) (add 1760 (c113 s h eq) (add 1763 (c114 s h eq) (add 1766 (c115 s h eq) (add 1643 (c80 s h eq) (add 1772 (c116 s h eq) (add 1649 (c83 s h eq) (add 1652 (c86 s h eq) (add 1781 (c117 s h eq) (add 1655 (c89 s h eq) (add 1784 (c118 s h eq) (add 1661 (c90 s h eq) (add 1602 (c70 s h eq) (add 1575 (c58 s h eq) (add 1737 (c102 s h eq) (add 1641 (c78 s h eq) (add 1578 (c61 s h eq) (add 1581 (c64 s h eq) (add 1743 (c105 s h eq) (add 1647 (c81 s h eq) (add 2037 (c127 s h eq) (add 1746 (c190 s h eq) (add 1650 (c84 s h eq) (add 1749 (c109 s h eq) (add 1653 (c87 s h eq) (add 1593 (c67 s h eq) (add 1607 (c191 s h eq) (add 1600 (c197 s h ht eq) (add 1558 (c4 s h) (add 1557 (c131 s h eq) (add 1605 (c132 s h eq) (add 1559 (c133 s h eq) (add 1571 (c134 s h eq) (add 1664 (c198 s h ht eq) (add 1601 (c5 s h) (add 1569 (c137 s h eq) (add 1599 (c141 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h ht eq in
private theorem c200 : Cut (present s) (2^1559) 0 := propagate (add 1606 (c199 s h ht eq) (add 0 (c182 s h eq) (nil (present s)))) (by decide +kernel)
include s h ht eq in
private theorem c201 : Cut (present s) (2^1571) 0 := propagate (add 1606 (c199 s h ht eq) (add 0 (c183 s h eq) (nil (present s)))) (by decide +kernel)
include s h ht eq in
private theorem c202 : Cut (present s) (2^1601) 0 := propagate (add 1606 (c199 s h ht eq) (add 0 (c184 s h eq) (nil (present s)))) (by decide +kernel)
include s h ht eq in
private theorem c203 : Cut (present s) (2^1607) 0 := propagate (add 1606 (c199 s h ht eq) (add 0 (c185 s h eq) (nil (present s)))) (by decide +kernel)
include s h ht eq in
private theorem c204 : Cut (present s) (2^1664) 0 := propagate (add 1606 (c199 s h ht eq) (add 0 (c186 s h eq) (nil (present s)))) (by decide +kernel)
include s h ht eq in
private theorem c205 : Cut (present s) 0 0 := propagate (add 1664 (c204 s h ht eq) (add 1601 (c202 s h ht eq) (add 1661 (c90 s h eq) (add 1784 (c118 s h eq) (add 1655 (c89 s h eq) (add 1781 (c117 s h eq) (add 1652 (c86 s h eq) (add 1649 (c83 s h eq) (add 1772 (c116 s h eq) (add 1643 (c80 s h eq) (add 1766 (c115 s h eq) (add 1763 (c114 s h eq) (add 1760 (c113 s h eq) (add 1757 (c112 s h eq) (add 1628 (c77 s h eq) (add 1751 (c111 s h eq) (add 1622 (c76 s h eq) (add 1787 (c119 s h eq) (add 1619 (c75 s h eq) (add 1790 (c120 s h eq) (add 1745 (c107 s h eq) (add 1616 (c74 s h eq) (add 1613 (c73 s h eq) (add 1739 (c104 s h eq) (add 2387 (c130 s h eq) (add 1604 (c72 s h eq) (add 1748 (c189 s h eq) (add 1595 (c69 s h eq) (add 1841 (c126 s h eq) (add 1583 (c66 s h eq) (add 1838 (c125 s h eq) (add 1580 (c63 s h eq) (add 1835 (c124 s h eq) (add 1577 (c60 s h eq) (add 1832 (c123 s h eq) (add 1703 (c101 s h eq) (add 1829 (c122 s h eq) (add 1700 (c100 s h eq) (add 1607 (c203 s h ht eq) (add 1697 (c99 s h eq) (add 1694 (c98 s h eq) (add 1691 (c97 s h eq) (add 1688 (c96 s h eq) (add 1571 (c201 s h ht eq) (add 1685 (c95 s h eq) (add 1679 (c94 s h eq) (add 1676 (c93 s h eq) (add 1673 (c92 s h eq) (add 1670 (c91 s h eq) (add 1796 (c121 s h eq) (add 1667 (c193 s h eq) (add 1559 (c200 s h ht eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h ht eq in
theorem close : False := c205 s h ht eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch17x10
