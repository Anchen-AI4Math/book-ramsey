module
public import LeapsInBounds.Proofs.BookRamseyDefectTrColorCut
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch17x3
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {r d : Mat} (s : Layout r 17) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 202123328)
include s h in
private theorem c0 : Cut (present s) 0 15779788120757327783552185883139624980685597006697013687563645228283523017025337350193946001720172589691756816856395517331113065991450645065961011907445450742495545589502439497924901245307447317771512518742220492322652450509091677813397507001209067612588694263689602071722449165791536039359156444884731633555622233100423995322600085345002231198660242204749180692420803544595227633158427887768681312064379953801829431718423867521575475149031250219279789784988473081368241821694094170213901204392493529186913897403774625945276585790788917766660549265124034215739121465908490020273950426819644175394937086957420806144 := twoCut s h 0 0 1 (by decide +kernel)
include s h in
private theorem c1 : Cut (present s) 0 15779788120757327783552185883139624980685597006697013687563645228283523017025337350193946001720172589691756816856395517331113065991450645065961011907445450742495545589502439497924901245307447317771512518742220492322652450509091677813397507001209067612588694263689602071722449165791536039359156444884731633555622233100423995322600085345002231198660242204749180692420803544595227633158427887768681312064379953804337659973480426849292774554548889696795172570163720022643517099635257187981550108789671850933295299997055454161326871859416637524963082423724659373650728720906902764996753560932239568539919794307659202560 := twoCut s h 0 0 2 (by decide +kernel)
include s h in
private theorem c2 : Cut (present s) 0 (2^680 ||| 2^679 ||| 2^536 ||| 2^535 ||| 2^512 ||| 2^511 ||| 2^500 ||| 2^499 ||| 2^491 ||| 2^490) := twoCut s h 0 1 2 (by decide +kernel)
include s h in
private theorem c3 : Cut (present s) 0 414188520216775168309491905660739864590685897797809833465894191310109988697490352891083259581876271648067823561717389175222022953285695406172224485861685155349042264829958214612416911311549827557606311776820198452999866759794100253069991793343809756325678244323025860363972243364371125269508909540160507570290688 := fullCut s h 1 0 (by decide +kernel)
include s h in
private theorem c4 : Cut (present s) 0 36190922215573502700294640393785302323870007260453286720713173161241584635080439540705277124281672522872485721996480827114805821902475082684387778024737121207891462230771449675090999434186586687446601952295666805509522406691029552759656404929014757195769445958654498393364520596650396303399271276355224999759797193129099622012927639201620249097509141985131499060691423613973555408092150352764128080750953623926556240484493261389829382776276520418361990127573374855858712673532678913034135185970658675049608598687078061095678921855595923585472849776925758791584638112467916918774170468701716599037074718659264497017576032677659091016227655950599828317778581132477235987212248976893788242733590345306860768123683587751936 := fullCut s h 1 2 (by decide +kernel)
include s h in
private theorem c5 : Cut (present s) 0 15779788120757327783552185883139624980685597006697013687563645228283523017025337350193982200859876046202613670516925857940309467634033624367665496821000189686138509064103174119395191236445213213601340709753389805869503791993954499153886866946523438810547442192933362103085948956192101797166339568178190287935563036550807992651262513661876532079596009967426492698005766827495901023988578275492008729458527787797339333219759666890694462404295338251166165207937944710130495102273828832397196547899949620842428241596233346140515036641268766176636973390938396607428796299898952889676646232138463023665520209367754866688 := fullCut s h 2 0 (by decide +kernel)
include s h in
private theorem c6 : Cut (present s) 0 4417837447841865900066689543189578896986287084293146542598139064537288903714291130234725768672139304101941206953318266262391852701848091232306005724741015368345667770284902425217887446737117233630543898040447029793969251587120870836888769432161306630087251632496357501828748798183533716385054943699265204872580370421038060172625069369821149253207911457478916049308719449650097435856702077758571618221895759816286134843762998647120279196346757307556909988244846200427836307480981079078556675248936451864344322378025330851056463104671115117038976082386615840350979058966941471550187485672804274856594171559717377385951195109522835032427021334745245985691039456911321522512335445807034963731504656657600663969951907840 := fullCut s h 2 1 (by decide +kernel)
include s h in
private theorem c7 : Cut (present s) 0 36190922215573502700294640393785302323870007260453286720713173161241584635080439540705277124281672522872485721996480827114805821902475082684387778024737121207891462410327775701961496768245340760860943129517639051699688959793065839752531518946943381116605546153554107711424043436200700785635266742682920904704302863426310405512335328070687093015542447916415738210255441382965515569092015996703287926582497497991676775452662394948694274027115182867750593476314730952879191418966644428610432941791254204143638073490850679194964915452903374685414792795188310816247311387675797063561221076646882906693226415636684586996771015139309883230640018086953922962399326277090956750116622320903412745787245240400736681497944993562624 := fullCut s h 2 2 (by decide +kernel)
include s h eq in
private theorem c8 : Cut (present s) (2^405) 0 := oneCut s h eq 405 4712 (by decide +kernel)
include s h eq in
private theorem c9 : Cut (present s) (2^417) 0 := oneCut s h eq 417 4297 (by decide +kernel)
include s h eq in
private theorem c10 : Cut (present s) (2^441) 0 := oneCut s h eq 441 4712 (by decide +kernel)
include s h eq in
private theorem c11 : Cut (present s) (2^450) 0 := oneCut s h eq 450 4169 (by decide +kernel)
include s h eq in
private theorem c12 : Cut (present s) (2^462) 0 := oneCut s h eq 462 5336 (by decide +kernel)
include s h eq in
private theorem c13 : Cut (present s) (2^495) 0 := oneCut s h eq 495 5253 (by decide +kernel)
include s h eq in
private theorem c14 : Cut (present s) (2^498) 0 := oneCut s h eq 498 4169 (by decide +kernel)
include s h eq in
private theorem c15 : Cut (present s) (2^499) 0 := oneCut s h eq 499 4169 (by decide +kernel)
include s h eq in
private theorem c16 : Cut (present s) (2^500) 0 := oneCut s h eq 500 4169 (by decide +kernel)
include s h eq in
private theorem c17 : Cut (present s) (2^507) 0 := oneCut s h eq 507 4297 (by decide +kernel)
include s h eq in
private theorem c18 : Cut (present s) (2^510) 0 := oneCut s h eq 510 5224 (by decide +kernel)
include s h eq in
private theorem c19 : Cut (present s) (2^511) 0 := oneCut s h eq 511 5224 (by decide +kernel)
include s h eq in
private theorem c20 : Cut (present s) (2^512) 0 := oneCut s h eq 512 5224 (by decide +kernel)
include s h eq in
private theorem c21 : Cut (present s) (2^513) 0 := oneCut s h eq 513 4297 (by decide +kernel)
include s h eq in
private theorem c22 : Cut (present s) (2^516) 0 := oneCut s h eq 516 5156 (by decide +kernel)
include s h eq in
private theorem c23 : Cut (present s) (2^522) 0 := oneCut s h eq 522 5164 (by decide +kernel)
include s h eq in
private theorem c24 : Cut (present s) (2^534) 0 := oneCut s h eq 534 4169 (by decide +kernel)
include s h eq in
private theorem c25 : Cut (present s) (2^535) 0 := oneCut s h eq 535 4169 (by decide +kernel)
include s h eq in
private theorem c26 : Cut (present s) (2^536) 0 := oneCut s h eq 536 4169 (by decide +kernel)
include s h eq in
private theorem c27 : Cut (present s) (2^540) 0 := oneCut s h eq 540 4169 (by decide +kernel)
include s h eq in
private theorem c28 : Cut (present s) (2^546) 0 := oneCut s h eq 546 4150 (by decide +kernel)
include s h eq in
private theorem c29 : Cut (present s) (2^552) 0 := oneCut s h eq 552 5164 (by decide +kernel)
include s h eq in
private theorem c30 : Cut (present s) (2^558) 0 := oneCut s h eq 558 5176 (by decide +kernel)
include s h eq in
private theorem c31 : Cut (present s) (2^585) 0 := oneCut s h eq 585 192 (by decide +kernel)
include s h eq in
private theorem c32 : Cut (present s) (2^594) 0 := oneCut s h eq 594 192 (by decide +kernel)
include s h eq in
private theorem c33 : Cut (present s) (2^606) 0 := oneCut s h eq 606 72 (by decide +kernel)
include s h eq in
private theorem c34 : Cut (present s) (2^630) 0 := oneCut s h eq 630 192 (by decide +kernel)
include s h eq in
private theorem c35 : Cut (present s) (2^675) 0 := oneCut s h eq 675 192 (by decide +kernel)
include s h eq in
private theorem c36 : Cut (present s) (2^678) 0 := oneCut s h eq 678 192 (by decide +kernel)
include s h eq in
private theorem c37 : Cut (present s) (2^679) 0 := oneCut s h eq 679 192 (by decide +kernel)
include s h eq in
private theorem c38 : Cut (present s) (2^680) 0 := oneCut s h eq 680 192 (by decide +kernel)
include s h eq in
private theorem c39 : Cut (present s) (2^681) 0 := oneCut s h eq 681 192 (by decide +kernel)
include s h eq in
private theorem c40 : Cut (present s) (2^684) 0 := oneCut s h eq 684 192 (by decide +kernel)
include s h eq in
private theorem c41 : Cut (present s) (2^696) 0 := oneCut s h eq 696 72 (by decide +kernel)
include s h eq in
private theorem c42 : Cut (present s) (2^702) 0 := oneCut s h eq 702 72 (by decide +kernel)
include s h eq in
private theorem c43 : Cut (present s) (2^720) 0 := oneCut s h eq 720 192 (by decide +kernel)
include s h eq in
private theorem c44 : Cut (present s) (2^726) 0 := oneCut s h eq 726 192 (by decide +kernel)
include s h eq in
private theorem c45 : Cut (present s) (2^825) 0 := oneCut s h eq 825 4712 (by decide +kernel)
include s h eq in
private theorem c46 : Cut (present s) (2^827) 0 := oneCut s h eq 827 4712 (by decide +kernel)
include s h eq in
private theorem c47 : Cut (present s) (2^831) 0 := oneCut s h eq 831 4712 (by decide +kernel)
include s h eq in
private theorem c48 : Cut (present s) (2^833) 0 := oneCut s h eq 833 4712 (by decide +kernel)
include s h eq in
private theorem c49 : Cut (present s) (2^846) 0 := oneCut s h eq 846 5394 (by decide +kernel)
include s h eq in
private theorem c50 : Cut (present s) (2^848) 0 := oneCut s h eq 848 5394 (by decide +kernel)
include s h eq in
private theorem c51 : Cut (present s) (2^852) 0 := oneCut s h eq 852 5172 (by decide +kernel)
include s h eq in
private theorem c52 : Cut (present s) (2^854) 0 := oneCut s h eq 854 5172 (by decide +kernel)
include s h eq in
private theorem c53 : Cut (present s) (2^891) 0 := oneCut s h eq 891 5224 (by decide +kernel)
include s h eq in
private theorem c54 : Cut (present s) (2^893) 0 := oneCut s h eq 893 5224 (by decide +kernel)
include s h eq in
private theorem c55 : Cut (present s) (2^936) 0 := oneCut s h eq 936 5164 (by decide +kernel)
include s h eq in
private theorem c56 : Cut (present s) (2^938) 0 := oneCut s h eq 938 5164 (by decide +kernel)
include s h eq in
private theorem c57 : Cut (present s) (2^939) 0 := oneCut s h eq 939 5672 (by decide +kernel)
include s h eq in
private theorem c58 : Cut (present s) (2^987) 0 := oneCut s h eq 987 72 (by decide +kernel)
include s h eq in
private theorem c59 : Cut (present s) (2^989) 0 := oneCut s h eq 989 72 (by decide +kernel)
include s h eq in
private theorem c60 : Cut (present s) (2^1011) 0 := oneCut s h eq 1011 5187 (by decide +kernel)
include s h eq in
private theorem c61 : Cut (present s) (2^1013) 0 := oneCut s h eq 1013 5187 (by decide +kernel)
include s h eq in
private theorem c62 : Cut (present s) (2^1032) 0 := oneCut s h eq 1032 72 (by decide +kernel)
include s h eq in
private theorem c63 : Cut (present s) (2^1034) 0 := oneCut s h eq 1034 72 (by decide +kernel)
include s h eq in
private theorem c64 : Cut (present s) (2^1035) 0 := oneCut s h eq 1035 72 (by decide +kernel)
include s h eq in
private theorem c65 : Cut (present s) (2^1569) 0 := oneCut s h eq 1569 520 (by decide +kernel)
include s h eq in
private theorem c66 : Cut (present s) (2^1570) 0 := oneCut s h eq 1570 520 (by decide +kernel)
include s h eq in
private theorem c67 : Cut (present s) (2^1571) 0 := oneCut s h eq 1571 520 (by decide +kernel)
include s h eq in
private theorem c68 : Cut (present s) (2^1575) 0 := oneCut s h eq 1575 520 (by decide +kernel)
include s h eq in
private theorem c69 : Cut (present s) (2^1576) 0 := oneCut s h eq 1576 520 (by decide +kernel)
include s h eq in
private theorem c70 : Cut (present s) (2^1577) 0 := oneCut s h eq 1577 520 (by decide +kernel)
include s h eq in
private theorem c71 : Cut (present s) (2^1578) 0 := oneCut s h eq 1578 520 (by decide +kernel)
include s h eq in
private theorem c72 : Cut (present s) (2^1579) 0 := oneCut s h eq 1579 520 (by decide +kernel)
include s h eq in
private theorem c73 : Cut (present s) (2^1580) 0 := oneCut s h eq 1580 520 (by decide +kernel)
include s h eq in
private theorem c74 : Cut (present s) (2^1581) 0 := oneCut s h eq 1581 520 (by decide +kernel)
include s h eq in
private theorem c75 : Cut (present s) (2^1582) 0 := oneCut s h eq 1582 520 (by decide +kernel)
include s h eq in
private theorem c76 : Cut (present s) (2^1583) 0 := oneCut s h eq 1583 520 (by decide +kernel)
include s h eq in
private theorem c77 : Cut (present s) (2^1602) 0 := oneCut s h eq 1602 4169 (by decide +kernel)
include s h eq in
private theorem c78 : Cut (present s) (2^1603) 0 := oneCut s h eq 1603 4169 (by decide +kernel)
include s h eq in
private theorem c79 : Cut (present s) (2^1604) 0 := oneCut s h eq 1604 4169 (by decide +kernel)
include s h eq in
private theorem c80 : Cut (present s) (2^1605) 0 := oneCut s h eq 1605 1040 (by decide +kernel)
include s h eq in
private theorem c81 : Cut (present s) (2^1606) 0 := oneCut s h eq 1606 1040 (by decide +kernel)
include s h eq in
private theorem c82 : Cut (present s) (2^1607) 0 := oneCut s h eq 1607 1040 (by decide +kernel)
include s h eq in
private theorem c83 : Cut (present s) (2^1613) 0 := oneCut s h eq 1613 520 (by decide +kernel)
include s h eq in
private theorem c84 : Cut (present s) (2^1616) 0 := oneCut s h eq 1616 520 (by decide +kernel)
include s h eq in
private theorem c85 : Cut (present s) (2^1619) 0 := oneCut s h eq 1619 520 (by decide +kernel)
include s h eq in
private theorem c86 : Cut (present s) (2^1622) 0 := oneCut s h eq 1622 520 (by decide +kernel)
include s h eq in
private theorem c87 : Cut (present s) (2^1628) 0 := oneCut s h eq 1628 520 (by decide +kernel)
include s h eq in
private theorem c88 : Cut (present s) (2^1647) 0 := oneCut s h eq 1647 5668 (by decide +kernel)
include s h eq in
private theorem c89 : Cut (present s) (2^1648) 0 := oneCut s h eq 1648 5668 (by decide +kernel)
include s h eq in
private theorem c90 : Cut (present s) (2^1650) 0 := oneCut s h eq 1650 4169 (by decide +kernel)
include s h eq in
private theorem c91 : Cut (present s) (2^1651) 0 := oneCut s h eq 1651 4169 (by decide +kernel)
include s h eq in
private theorem c92 : Cut (present s) (2^1652) 0 := oneCut s h eq 1652 4169 (by decide +kernel)
include s h eq in
private theorem c93 : Cut (present s) (2^1661) 0 := oneCut s h eq 1661 520 (by decide +kernel)
include s h eq in
private theorem c94 : Cut (present s) (2^1664) 0 := oneCut s h eq 1664 520 (by decide +kernel)
include s h eq in
private theorem c95 : Cut (present s) (2^1667) 0 := oneCut s h eq 1667 520 (by decide +kernel)
include s h eq in
private theorem c96 : Cut (present s) (2^1670) 0 := oneCut s h eq 1670 520 (by decide +kernel)
include s h eq in
private theorem c97 : Cut (present s) (2^1673) 0 := oneCut s h eq 1673 520 (by decide +kernel)
include s h eq in
private theorem c98 : Cut (present s) (2^1676) 0 := oneCut s h eq 1676 520 (by decide +kernel)
include s h eq in
private theorem c99 : Cut (present s) (2^1679) 0 := oneCut s h eq 1679 520 (by decide +kernel)
include s h eq in
private theorem c100 : Cut (present s) (2^1688) 0 := oneCut s h eq 1688 4169 (by decide +kernel)
include s h eq in
private theorem c101 : Cut (present s) (2^1694) 0 := oneCut s h eq 1694 4169 (by decide +kernel)
include s h eq in
private theorem c102 : Cut (present s) (2^1697) 0 := oneCut s h eq 1697 5172 (by decide +kernel)
include s h eq in
private theorem c103 : Cut (present s) (2^1700) 0 := oneCut s h eq 1700 4150 (by decide +kernel)
include s h eq in
private theorem c104 : Cut (present s) (2^1703) 0 := oneCut s h eq 1703 4150 (by decide +kernel)
include s h eq in
private theorem c105 : Cut (present s) (2^1737) 0 := oneCut s h eq 1737 1088 (by decide +kernel)
include s h eq in
private theorem c106 : Cut (present s) (2^1738) 0 := oneCut s h eq 1738 1088 (by decide +kernel)
include s h eq in
private theorem c107 : Cut (present s) (2^1739) 0 := oneCut s h eq 1739 1088 (by decide +kernel)
include s h eq in
private theorem c108 : Cut (present s) (2^1743) 0 := oneCut s h eq 1743 5193 (by decide +kernel)
include s h eq in
private theorem c109 : Cut (present s) (2^1744) 0 := oneCut s h eq 1744 5193 (by decide +kernel)
include s h eq in
private theorem c110 : Cut (present s) (2^1745) 0 := oneCut s h eq 1745 5193 (by decide +kernel)
include s h eq in
private theorem c111 : Cut (present s) (2^1749) 0 := oneCut s h eq 1749 1088 (by decide +kernel)
include s h eq in
private theorem c112 : Cut (present s) (2^1750) 0 := oneCut s h eq 1750 1088 (by decide +kernel)
include s h eq in
private theorem c113 : Cut (present s) (2^1751) 0 := oneCut s h eq 1751 1088 (by decide +kernel)
include s h eq in
private theorem c114 : Cut (present s) (2^1757) 0 := oneCut s h eq 1757 72 (by decide +kernel)
include s h eq in
private theorem c115 : Cut (present s) (2^1760) 0 := oneCut s h eq 1760 72 (by decide +kernel)
include s h eq in
private theorem c116 : Cut (present s) (2^1763) 0 := oneCut s h eq 1763 72 (by decide +kernel)
include s h eq in
private theorem c117 : Cut (present s) (2^1766) 0 := oneCut s h eq 1766 72 (by decide +kernel)
include s h eq in
private theorem c118 : Cut (present s) (2^1772) 0 := oneCut s h eq 1772 72 (by decide +kernel)
include s h eq in
private theorem c119 : Cut (present s) (2^1781) 0 := oneCut s h eq 1781 5193 (by decide +kernel)
include s h eq in
private theorem c120 : Cut (present s) (2^1784) 0 := oneCut s h eq 1784 5138 (by decide +kernel)
include s h eq in
private theorem c121 : Cut (present s) (2^1787) 0 := oneCut s h eq 1787 4179 (by decide +kernel)
include s h eq in
private theorem c122 : Cut (present s) (2^1796) 0 := oneCut s h eq 1796 4182 (by decide +kernel)
include s h eq in
private theorem c123 : Cut (present s) (2^1829) 0 := oneCut s h eq 1829 4712 (by decide +kernel)
include s h eq in
private theorem c124 : Cut (present s) (2^1832) 0 := oneCut s h eq 1832 4712 (by decide +kernel)
include s h eq in
private theorem c125 : Cut (present s) (2^1835) 0 := oneCut s h eq 1835 4712 (by decide +kernel)
include s h eq in
private theorem c126 : Cut (present s) (2^1838) 0 := oneCut s h eq 1838 4712 (by decide +kernel)
include s h eq in
private theorem c127 : Cut (present s) (2^1841) 0 := oneCut s h eq 1841 4712 (by decide +kernel)
include s h eq in
private theorem c128 : Cut (present s) (2^2037) 0 := oneCut s h eq 2037 640 (by decide +kernel)
include s h eq in
private theorem c129 : Cut (present s) (2^2350) 0 := oneCut s h eq 2350 520 (by decide +kernel)
include s h eq in
private theorem c130 : Cut (present s) (2^2374) 0 := oneCut s h eq 2374 4374 (by decide +kernel)
include s h eq in
private theorem c131 : Cut (present s) (2^2387) 0 := oneCut s h eq 2387 520 (by decide +kernel)
include s h eq in
private theorem c132 : Cut (present s) (2^489 ||| 2^490) 0 := pairCut s h eq 489 490 8454273 (by decide +kernel)
include s h eq in
private theorem c133 : Cut (present s) (2^490 ||| 2^501) 0 := pairCut s h eq 501 490 8454273 (by decide +kernel)
include s h eq in
private theorem c134 : Cut (present s) (2^490 ||| 2^531) 0 := pairCut s h eq 531 490 8454273 (by decide +kernel)
include s h eq in
private theorem c135 : Cut (present s) (2^490 ||| 2^537) 0 := pairCut s h eq 537 490 8454273 (by decide +kernel)
include s h eq in
private theorem c136 : Cut (present s) (2^490 ||| 2^491) 0 := pairCut s h eq 491 490 8454273 (by decide +kernel)
include s h eq in
private theorem c137 : Cut (present s) (2^490 ||| 2^855) 0 := pairCut s h eq 855 490 75502868 (by decide +kernel)
include s h eq in
private theorem c138 : Cut (present s) (2^490 ||| 2^1600) 0 := pairCut s h eq 1600 490 75502612 (by decide +kernel)
include s h eq in
private theorem c139 : Cut (present s) (2^490 ||| 2^1747) 0 := pairCut s h eq 1747 490 474093128 (by decide +kernel)
include s h eq in
private theorem c140 : Cut (present s) (2^490 ||| 2^1601) 0 := pairCut s h eq 1601 490 75502612 (by decide +kernel)
include s h eq in
private theorem c141 : Cut (present s) (2^1557 ||| 2^1558) 0 := pairCut s h eq 1557 1558 275255400 (by decide +kernel)
include s h eq in
private theorem c142 : Cut (present s) (2^1558 ||| 2^1593) 0 := pairCut s h eq 1593 1558 275255400 (by decide +kernel)
include s h eq in
private theorem c143 : Cut (present s) (2^1558 ||| 2^1599) 0 := pairCut s h eq 1599 1558 275255400 (by decide +kernel)
include s h eq in
private theorem c144 : Cut (present s) (2^490 ||| 2^1558 ||| 2^1641) 0 := manyCut s h eq {490,1558,1641} {3,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c145 : Cut (present s) (2^426 ||| 2^1558 ||| 2^1746) 0 := manyCut s h eq {426,1558,1746} {1,2} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c146 : Cut (present s) (2^849 ||| 2^1594) 0 := pairCut s h eq 849 1594 67246099 (by decide +kernel)
include s h eq in
private theorem c147 : Cut (present s) (2^1557 ||| 2^1594) 0 := pairCut s h eq 1557 1594 275255400 (by decide +kernel)
include s h eq in
private theorem c148 : Cut (present s) (2^1593 ||| 2^1594) 0 := pairCut s h eq 1593 1594 271323180 (by decide +kernel)
include s h eq in
private theorem c149 : Cut (present s) (2^1594 ||| 2^1599) 0 := pairCut s h eq 1599 1594 275255400 (by decide +kernel)
include s h eq in
private theorem c150 : Cut (present s) (2^1559 ||| 2^1594) 0 := pairCut s h eq 1559 1594 275255400 (by decide +kernel)
include s h eq in
private theorem c151 : Cut (present s) (2^1594 ||| 2^1595) 0 := pairCut s h eq 1595 1594 271323180 (by decide +kernel)
include s h eq in
private theorem c152 : Cut (present s) (2^490 ||| 2^1557 ||| 2^1642) 0 := manyCut s h eq {490,1557,1642} {3,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c153 : Cut (present s) (2^1599 ||| 2^1642) 0 := pairCut s h eq 1599 1642 100668436 (by decide +kernel)
include s h eq in
private theorem c154 : Cut (present s) (2^1641 ||| 2^1642) 0 := pairCut s h eq 1641 1642 35652128 (by decide +kernel)
include s h eq in
private theorem c155 : Cut (present s) (2^490 ||| 2^1559 ||| 2^1642) 0 := manyCut s h eq {490,1559,1642} {3,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c156 : Cut (present s) (2^1642 ||| 2^1643) 0 := pairCut s h eq 1643 1642 35652128 (by decide +kernel)
include s h eq in
private theorem c157 : Cut (present s) (2^1642 ||| 2^1685) 0 := pairCut s h eq 1685 1642 35652128 (by decide +kernel)
include s h eq in
private theorem c158 : Cut (present s) (2^1642 ||| 2^1691) 0 := pairCut s h eq 1691 1642 35652128 (by decide +kernel)
include s h eq in
private theorem c159 : Cut (present s) (2^803 ||| 2^1654) 0 := pairCut s h eq 803 1654 339941428 (by decide +kernel)
include s h eq in
private theorem c160 : Cut (present s) (2^851 ||| 2^1654) 0 := pairCut s h eq 851 1654 67246628 (by decide +kernel)
include s h eq in
private theorem c161 : Cut (present s) (2^426 ||| 2^1557 ||| 2^1654) 0 := manyCut s h eq {426,1557,1654} {1,2} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c162 : Cut (present s) (2^1641 ||| 2^1654) 0 := pairCut s h eq 1641 1654 35652128 (by decide +kernel)
include s h eq in
private theorem c163 : Cut (present s) (2^1653 ||| 2^1654) 0 := pairCut s h eq 1653 1654 2359332 (by decide +kernel)
include s h eq in
private theorem c164 : Cut (present s) (2^426 ||| 2^1654 ||| 2^1746) 0 := manyCut s h eq {426,1654,1746} {1,2} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c165 : Cut (present s) (2^426 ||| 2^1559 ||| 2^1654) 0 := manyCut s h eq {426,1559,1654} {1,2} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c166 : Cut (present s) (2^1643 ||| 2^1654) 0 := pairCut s h eq 1643 1654 35652128 (by decide +kernel)
include s h eq in
private theorem c167 : Cut (present s) (2^1654 ||| 2^1655) 0 := pairCut s h eq 1655 1654 2359332 (by decide +kernel)
include s h eq in
private theorem c168 : Cut (present s) (2^1654 ||| 2^1685) 0 := pairCut s h eq 1685 1654 35652128 (by decide +kernel)
include s h eq in
private theorem c169 : Cut (present s) (2^1654 ||| 2^1691) 0 := pairCut s h eq 1691 1654 35652128 (by decide +kernel)
include s h eq in
private theorem c170 : Cut (present s) (2^426 ||| 2^1654 ||| 2^1748) 0 := manyCut s h eq {426,1654,1748} {1,2} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c171 : Cut (present s) (2^490 ||| 2^1790) 0 := pairCut s h eq 1790 490 75502612 (by decide +kernel)
include s h eq in
private theorem c172 : Cut (present s) (2^489 ||| 2^491) 0 := pairCut s h eq 489 491 8454273 (by decide +kernel)
include s h eq in
private theorem c173 : Cut (present s) (2^491 ||| 2^501) 0 := pairCut s h eq 501 491 8454273 (by decide +kernel)
include s h eq in
private theorem c174 : Cut (present s) (2^491 ||| 2^531) 0 := pairCut s h eq 531 491 8454273 (by decide +kernel)
include s h eq in
private theorem c175 : Cut (present s) (2^491 ||| 2^537) 0 := pairCut s h eq 537 491 8454273 (by decide +kernel)
include s h eq in
private theorem c176 : Cut (present s) (2^491 ||| 2^855) 0 := pairCut s h eq 855 491 75502868 (by decide +kernel)
include s h eq in
private theorem c177 : Cut (present s) (2^491 ||| 2^1601) 0 := pairCut s h eq 1601 491 75502612 (by decide +kernel)
include s h eq in
private theorem c178 : Cut (present s) (2^801 ||| 2^803) 0 := pairCut s h eq 803 801 271847476 (by decide +kernel)
include s h eq in
private theorem c179 : Cut (present s) (2^801 ||| 2^851) 0 := pairCut s h eq 851 801 273354827 (by decide +kernel)
include s h ht in
private theorem c180 : Cut (present s) (2^426 ||| 2^801 ||| 2^1593) 0 := tintCut s h ht {426,801,1593} 1 0 (by decide +kernel)
include s h ht in
private theorem c181 : Cut (present s) (2^426 ||| 2^801 ||| 2^1641) 0 := tintCut s h ht {426,801,1641} 1 0 (by decide +kernel)
include s h eq in
private theorem c182 : Cut (present s) (2^801 ||| 2^1653) 0 := pairCut s h eq 1653 801 83891252 (by decide +kernel)
include s h eq in
private theorem c183 : Cut (present s) (2^801 ||| 2^1746) 0 := pairCut s h eq 1746 801 83893570 (by decide +kernel)
include s h eq in
private theorem c184 : Cut (present s) (2^851 ||| 2^1599) 0 := pairCut s h eq 851 1599 135271746 (by decide +kernel)
include s h eq in
private theorem c185 : Cut (present s) (2^941 ||| 2^1599) 0 := pairCut s h eq 941 1599 135271528 (by decide +kernel)
include s h eq in
private theorem c186 : Cut (present s) (2^1599 ||| 2^1600) 0 := pairCut s h eq 1600 1599 1310740 (by decide +kernel)
include s h eq in
private theorem c187 : Cut (present s) (2^1559 ||| 2^1599) 0 := pairCut s h eq 1559 1599 275255400 (by decide +kernel)
include s h eq in
private theorem c188 : Cut (present s) (2^1595 ||| 2^1599) 0 := pairCut s h eq 1595 1599 275255400 (by decide +kernel)
include s h eq in
private theorem c189 : Cut (present s) (2^1599 ||| 2^1643) 0 := pairCut s h eq 1643 1599 167778324 (by decide +kernel)
include s h eq in
private theorem c190 : Cut (present s) (2^941 ||| 2^1747) 0 := pairCut s h eq 941 1747 375919912 (by decide +kernel)
include s h eq in
private theorem c191 : Cut (present s) (2^1649 ||| 2^1747) 0 := pairCut s h eq 1649 1747 371464274 (by decide +kernel)
include s h eq in
private theorem c192 : Cut (present s) (2^1747 ||| 2^1748) 0 := pairCut s h eq 1748 1747 4325442 (by decide +kernel)
include s h ht in
private theorem c193 : Cut (present s) (2^491 ||| 2^809 ||| 2^1685) 0 := tintCut s h ht {491,809,1685} 0 2 (by decide +kernel)
include s h ht in
private theorem c194 : Cut (present s) (2^491 ||| 2^845 ||| 2^1685) 0 := tintCut s h ht {491,845,1685} 0 2 (by decide +kernel)
include s h ht in
private theorem c195 : Cut (present s) (2^491 ||| 2^917 ||| 2^1685) 0 := tintCut s h ht {491,917,1685} 0 2 (by decide +kernel)
include s h ht in
private theorem c196 : Cut (present s) (2^491 ||| 2^809 ||| 2^1691) 0 := tintCut s h ht {491,809,1691} 0 2 (by decide +kernel)
include s h ht in
private theorem c197 : Cut (present s) (2^491 ||| 2^845 ||| 2^1691) 0 := tintCut s h ht {491,845,1691} 0 2 (by decide +kernel)
include s h ht in
private theorem c198 : Cut (present s) (2^491 ||| 2^917 ||| 2^1691) 0 := tintCut s h ht {491,917,1691} 0 2 (by decide +kernel)
include s h eq in
private theorem c199 : Cut (present s) (2^807 ||| 2^809) 0 := pairCut s h eq 809 807 17039620 (by decide +kernel)
include s h eq in
private theorem c200 : Cut (present s) (2^807 ||| 2^851) 0 := pairCut s h eq 851 807 83891282 (by decide +kernel)
include s h eq in
private theorem c201 : Cut (present s) (2^807 ||| 2^941) 0 := pairCut s h eq 941 807 338433324 (by decide +kernel)
include s h ht in
private theorem c202 : Cut (present s) (2^426 ||| 2^807 ||| 2^1557) 0 := tintCut s h ht {426,807,1557} 2 0 (by decide +kernel)
include s h eq in
private theorem c203 : Cut (present s) (2^807 ||| 2^1653) 0 := pairCut s h eq 1653 807 83893540 (by decide +kernel)
include s h eq in
private theorem c204 : Cut (present s) (2^807 ||| 2^1746) 0 := pairCut s h eq 1746 807 83891282 (by decide +kernel)
include s h eq in
private theorem c205 : Cut (present s) (2^851 ||| 2^1593) 0 := pairCut s h eq 851 1593 67246099 (by decide +kernel)
include s h eq in
private theorem c206 : Cut (present s) (2^917 ||| 2^1593) 0 := pairCut s h eq 917 1593 135271716 (by decide +kernel)
include s h eq in
private theorem c207 : Cut (present s) (2^941 ||| 2^1593) 0 := pairCut s h eq 941 1593 135271468 (by decide +kernel)
include s h eq in
private theorem c208 : Cut (present s) (2^1593 ||| 2^1600) 0 := pairCut s h eq 1600 1593 275255400 (by decide +kernel)
include s h eq in
private theorem c209 : Cut (present s) (2^1559 ||| 2^1593) 0 := pairCut s h eq 1559 1593 275255400 (by decide +kernel)
include s h eq in
private theorem c210 : Cut (present s) (2^1593 ||| 2^1595) 0 := pairCut s h eq 1595 1593 271323180 (by decide +kernel)
include s h eq in
private theorem c211 : Cut (present s) (2^1593 ||| 2^1649) 0 := pairCut s h eq 1649 1593 167777316 (by decide +kernel)
include s h eq in
private theorem c212 : Cut (present s) (2^1593 ||| 2^1655) 0 := pairCut s h eq 1655 1593 403903780 (by decide +kernel)
include s h ht in
private theorem c213 : Cut (present s) (2^491 ||| 2^803 ||| 2^1643) 0 := tintCut s h ht {491,803,1643} 0 2 (by decide +kernel)
include s h eq in
private theorem c214 : Cut (present s) (2^803 ||| 2^1655) 0 := pairCut s h eq 1655 803 83891252 (by decide +kernel)
include s h ht in
private theorem c215 : Cut (present s) (2^491 ||| 2^803 ||| 2^1685) 0 := tintCut s h ht {491,803,1685} 0 2 (by decide +kernel)
include s h eq in
private theorem c216 : Cut (present s) (2^1593 ||| 2^1691) 0 := pairCut s h eq 1691 1593 68163603 (by decide +kernel)
include s h eq in
private theorem c217 : Cut (present s) (2^803 ||| 2^1748) 0 := pairCut s h eq 1748 803 83893570 (by decide +kernel)
include s h ht in
private theorem c218 : Cut (present s) (2^491 ||| 2^845 ||| 2^1643) 0 := tintCut s h ht {491,845,1643} 0 2 (by decide +kernel)
include s h eq in
private theorem c219 : Cut (present s) (2^845 ||| 2^1649) 0 := pairCut s h eq 1649 845 472126500 (by decide +kernel)
include s h eq in
private theorem c220 : Cut (present s) (2^807 ||| 2^1748) 0 := pairCut s h eq 1748 807 83891282 (by decide +kernel)
include s h eq in
private theorem c221 : Cut (present s) (2^491 ||| 2^1790) 0 := pairCut s h eq 1790 491 75502612 (by decide +kernel)
include s h eq in
private theorem c222 : Cut (present s) (2^491 ||| 2^1558 ||| 2^1641) 0 := manyCut s h eq {491,1558,1641} {3,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c223 : Cut (present s) (2^1600 ||| 2^1641) 0 := pairCut s h eq 1600 1641 100668436 (by decide +kernel)
include s h eq in
private theorem c224 : Cut (present s) (2^491 ||| 2^1559 ||| 2^1641) 0 := manyCut s h eq {491,1559,1641} {3,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c225 : Cut (present s) (2^1601 ||| 2^1641) 0 := pairCut s h eq 1601 1641 167777300 (by decide +kernel)
include s h eq in
private theorem c226 : Cut (present s) (2^1641 ||| 2^1643) 0 := pairCut s h eq 1643 1641 35652128 (by decide +kernel)
include s h eq in
private theorem c227 : Cut (present s) (2^1641 ||| 2^1649) 0 := pairCut s h eq 1649 1641 35652128 (by decide +kernel)
include s h eq in
private theorem c228 : Cut (present s) (2^1641 ||| 2^1655) 0 := pairCut s h eq 1655 1641 35652128 (by decide +kernel)
include s h eq in
private theorem c229 : Cut (present s) (2^1641 ||| 2^1685) 0 := pairCut s h eq 1685 1641 35652128 (by decide +kernel)
include s h eq in
private theorem c230 : Cut (present s) (2^1641 ||| 2^1691) 0 := pairCut s h eq 1691 1641 35652128 (by decide +kernel)
include s h ht in
private theorem c231 : Cut (present s) (2^491 ||| 2^803 ||| 2^1595) 0 := tintCut s h ht {491,803,1595} 0 2 (by decide +kernel)
include s h ht in
private theorem c232 : Cut (present s) (2^491 ||| 2^845 ||| 2^1595) 0 := tintCut s h ht {491,845,1595} 0 2 (by decide +kernel)
include s h eq in
private theorem c233 : Cut (present s) (2^851 ||| 2^1595) 0 := pairCut s h eq 851 1595 67246099 (by decide +kernel)
include s h eq in
private theorem c234 : Cut (present s) (2^917 ||| 2^1595) 0 := pairCut s h eq 917 1595 135271716 (by decide +kernel)
include s h eq in
private theorem c235 : Cut (present s) (2^843 ||| 2^845) 0 := pairCut s h eq 845 843 274272345 (by decide +kernel)
include s h eq in
private theorem c236 : Cut (present s) (2^843 ||| 2^851) 0 := pairCut s h eq 851 843 274272345 (by decide +kernel)
include s h eq in
private theorem c237 : Cut (present s) (2^843 ||| 2^941) 0 := pairCut s h eq 941 843 274272345 (by decide +kernel)
include s h eq in
private theorem c238 : Cut (present s) (2^803 ||| 2^1653) 0 := pairCut s h eq 1653 803 83891252 (by decide +kernel)
include s h eq in
private theorem c239 : Cut (present s) (2^843 ||| 2^1746) 0 := pairCut s h eq 1746 843 83891778 (by decide +kernel)
include s h ht in
private theorem c240 : Cut (present s) (2^491 ||| 2^803 ||| 2^1559) 0 := tintCut s h ht {491,803,1559} 0 2 (by decide +kernel)
include s h ht in
private theorem c241 : Cut (present s) (2^491 ||| 2^803 ||| 2^1691) 0 := tintCut s h ht {491,803,1691} 0 2 (by decide +kernel)
include s h eq in
private theorem c242 : Cut (present s) (2^843 ||| 2^1653) 0 := pairCut s h eq 1653 843 83891748 (by decide +kernel)
include s h eq in
private theorem c243 : Cut (present s) (2^809 ||| 2^1746) 0 := pairCut s h eq 1746 809 83891282 (by decide +kernel)
include s h ht in
private theorem c244 : Cut (present s) (2^491 ||| 2^809 ||| 2^1595) 0 := tintCut s h ht {491,809,1595} 0 2 (by decide +kernel)
include s h ht in
private theorem c245 : Cut (present s) (2^491 ||| 2^809 ||| 2^1643) 0 := tintCut s h ht {491,809,1643} 0 2 (by decide +kernel)
include s h eq in
private theorem c246 : Cut (present s) (2^809 ||| 2^1649) 0 := pairCut s h eq 1649 809 338435108 (by decide +kernel)
include s h eq in
private theorem c247 : Cut (present s) (2^809 ||| 2^1655) 0 := pairCut s h eq 1655 809 83893540 (by decide +kernel)
include s h eq in
private theorem c248 : Cut (present s) (2^809 ||| 2^1748) 0 := pairCut s h eq 1748 809 83891282 (by decide +kernel)
include s h eq in
private theorem c249 : Cut (present s) (2^917 ||| 2^1746) 0 := pairCut s h eq 1746 917 83891778 (by decide +kernel)
include s h eq in
private theorem c250 : Cut (present s) (2^917 ||| 2^1594) 0 := pairCut s h eq 1594 917 68163876 (by decide +kernel)
include s h eq in
private theorem c251 : Cut (present s) (2^917 ||| 2^1649) 0 := pairCut s h eq 1649 917 69213220 (by decide +kernel)
include s h eq in
private theorem c252 : Cut (present s) (2^917 ||| 2^1655) 0 := pairCut s h eq 1655 917 69213476 (by decide +kernel)
include s h eq in
private theorem c253 : Cut (present s) (2^426 ||| 2^1557 ||| 2^1748) 0 := manyCut s h eq {426,1557,1748} {1,2} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c254 : Cut (present s) (2^1599 ||| 2^1748) 0 := pairCut s h eq 1599 1748 100669762 (by decide +kernel)
include s h eq in
private theorem c255 : Cut (present s) (2^1746 ||| 2^1748) 0 := pairCut s h eq 1746 1748 4325442 (by decide +kernel)
include s h eq in
private theorem c256 : Cut (present s) (2^426 ||| 2^1558 ||| 2^1748) 0 := manyCut s h eq {426,1558,1748} {1,2} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c257 : Cut (present s) (2^1600 ||| 2^1748) 0 := pairCut s h eq 1600 1748 100669762 (by decide +kernel)
include s h eq in
private theorem c258 : Cut (present s) (2^803 ||| 2^849) 0 := pairCut s h eq 803 849 273354827 (by decide +kernel)
include s h eq in
private theorem c259 : Cut (present s) (2^845 ||| 2^849) 0 := pairCut s h eq 845 849 274272345 (by decide +kernel)
include s h eq in
private theorem c260 : Cut (present s) (2^849 ||| 2^851) 0 := pairCut s h eq 851 849 270209051 (by decide +kernel)
include s h eq in
private theorem c261 : Cut (present s) (2^849 ||| 2^941) 0 := pairCut s h eq 941 849 274272345 (by decide +kernel)
include s h eq in
private theorem c262 : Cut (present s) (2^849 ||| 2^1593) 0 := pairCut s h eq 1593 849 68162579 (by decide +kernel)
include s h eq in
private theorem c263 : Cut (present s) (2^849 ||| 2^1653) 0 := pairCut s h eq 1653 849 83891748 (by decide +kernel)
include s h eq in
private theorem c264 : Cut (present s) (2^915 ||| 2^941) 0 := pairCut s h eq 941 915 18874656 (by decide +kernel)
include s h eq in
private theorem c265 : Cut (present s) (2^915 ||| 2^1593) 0 := pairCut s h eq 1593 915 68163876 (by decide +kernel)
include s h ht in
private theorem c266 : Cut (present s) (2^915 ||| 2^1641) 0 := tintCut s h ht {915,1641} 5 0 (by decide +kernel)
include s h eq in
private theorem c267 : Cut (present s) (2^915 ||| 2^1653) 0 := pairCut s h eq 1653 915 69213476 (by decide +kernel)
include s h eq in
private theorem c268 : Cut (present s) (2^915 ||| 2^1746) 0 := pairCut s h eq 1746 915 83891778 (by decide +kernel)
include s h eq in
private theorem c269 : Cut (present s) (2^915 ||| 2^1595) 0 := pairCut s h eq 1595 915 68163876 (by decide +kernel)
include s h eq in
private theorem c270 : Cut (present s) (2^941 ||| 2^1557) 0 := pairCut s h eq 941 1557 276303992 (by decide +kernel)
include s h eq in
private theorem c271 : Cut (present s) (2^1557 ||| 2^1600) 0 := pairCut s h eq 1600 1557 275255400 (by decide +kernel)
include s h eq in
private theorem c272 : Cut (present s) (2^491 ||| 2^1557 ||| 2^1642) 0 := manyCut s h eq {491,1557,1642} {3,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c273 : Cut (present s) (2^426 ||| 2^1557 ||| 2^1747) 0 := manyCut s h eq {426,1557,1747} {1,2} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c274 : Cut (present s) (2^426 ||| 2^1655 ||| 2^1747) 0 := manyCut s h eq {426,1655,1747} {1,2} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c275 : Cut (present s) (2^1790) 0 := propagate (add 512 (c20 s h eq) (add 679 (c37 s h eq) (add 680 (c38 s h eq) (add 536 (c26 s h eq) (add 535 (c25 s h eq) (add 499 (c15 s h eq) (add 500 (c16 s h eq) (add 511 (c19 s h eq) (add 490 (c171 s h eq) (add 491 (c221 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))) (by decide +kernel)
include s h eq in
private theorem c276 : Cut (present s) (2^855) 0 := propagate (add 512 (c20 s h eq) (add 679 (c37 s h eq) (add 680 (c38 s h eq) (add 536 (c26 s h eq) (add 535 (c25 s h eq) (add 499 (c15 s h eq) (add 500 (c16 s h eq) (add 511 (c19 s h eq) (add 490 (c137 s h eq) (add 491 (c176 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))) (by decide +kernel)
include s h eq in
private theorem c277 : Cut (present s) (2^1653) (2^807) := propagate (add 936 (c55 s h eq) (add 1035 (c64 s h eq) (add 939 (c57 s h eq) (add 1032 (c62 s h eq) (add 846 (c49 s h eq) (add 855 (c276 s h eq) (add 1011 (c60 s h eq) (add 987 (c58 s h eq) (add 852 (c51 s h eq) (add 891 (c53 s h eq) (add 825 (c45 s h eq) (add 831 (c47 s h eq) (add 801 (c182 s h eq) (add 843 (c242 s h eq) (add 849 (c263 s h eq) (add 915 (c267 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c278 : Cut (present s) (2^1558 ||| 2^1748) (2^1641) := propagate (add 1569 (c65 s h eq) (add 1602 (c77 s h eq) (add 1605 (c80 s h eq) (add 1575 (c68 s h eq) (add 1737 (c105 s h eq) (add 1578 (c71 s h eq) (add 1581 (c74 s h eq) (add 1743 (c108 s h eq) (add 1647 (c88 s h eq) (add 2037 (c128 s h eq) (add 1650 (c90 s h eq) (add 1749 (c111 s h eq) (add 807 (c220 s h eq) (add 1653 (c277 s h eq) (add 1746 (c255 s h eq) (add 1599 (c254 s h eq) (add 1557 (c141 s h eq) (add 1593 (c142 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c279 : Cut (present s) (2^1748) (2^1654 ||| 2^1642 ||| 2^1641) := propagate (add 1570 (c66 s h eq) (add 1576 (c69 s h eq) (add 1579 (c72 s h eq) (add 2350 (c129 s h eq) (add 1582 (c75 s h eq) (add 1603 (c78 s h eq) (add 1606 (c81 s h eq) (add 2374 (c130 s h eq) (add 1738 (c106 s h eq) (add 1744 (c109 s h eq) (add 1750 (c112 s h eq) (add 1651 (c91 s h eq) (add 1648 (c89 s h eq) (add 1569 (c65 s h eq) (add 1602 (c77 s h eq) (add 1605 (c80 s h eq) (add 1575 (c68 s h eq) (add 1737 (c105 s h eq) (add 1578 (c71 s h eq) (add 1581 (c74 s h eq) (add 1743 (c108 s h eq) (add 1647 (c88 s h eq) (add 2037 (c128 s h eq) (add 1650 (c90 s h eq) (add 1749 (c111 s h eq) (add 807 (c220 s h eq) (add 1653 (c277 s h eq) (add 1600 (c257 s h eq) (add 1746 (c255 s h eq) (add 1599 (c254 s h eq) (add 1747 (c192 s h eq) (add 1558 (c278 s h eq) (add 1594 (c6 s h) (add 1557 (c147 s h eq) (add 1593 (c148 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c280 : Cut (present s) 0 (2^491 ||| 2^426) := propagate (add 679 (c37 s h eq) (add 535 (c25 s h eq) (add 499 (c15 s h eq) (add 511 (c19 s h eq) (add 512 (c20 s h eq) (add 513 (c21 s h eq) (add 516 (c22 s h eq) (add 522 (c23 s h eq) (add 405 (c8 s h eq) (add 534 (c24 s h eq) (add 536 (c26 s h eq) (add 540 (c27 s h eq) (add 417 (c9 s h eq) (add 546 (c28 s h eq) (add 675 (c35 s h eq) (add 678 (c36 s h eq) (add 680 (c38 s h eq) (add 552 (c29 s h eq) (add 681 (c39 s h eq) (add 684 (c40 s h eq) (add 558 (c30 s h eq) (add 696 (c41 s h eq) (add 441 (c10 s h eq) (add 702 (c42 s h eq) (add 450 (c11 s h eq) (add 585 (c31 s h eq) (add 462 (c12 s h eq) (add 720 (c43 s h eq) (add 594 (c32 s h eq) (add 726 (c44 s h eq) (add 606 (c33 s h eq) (add 2037 (c128 s h eq) (add 495 (c13 s h eq) (add 498 (c14 s h eq) (add 500 (c16 s h eq) (add 630 (c34 s h eq) (add 510 (c18 s h eq) (add 507 (c17 s h eq) (add 490 (c2 s h) (add 489 (c132 s h eq) (add 501 (c133 s h eq) (add 531 (c134 s h eq) (add 537 (c135 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c281 : Cut (present s) 0 (2^426) := propagate (add 513 (c21 s h eq) (add 516 (c22 s h eq) (add 522 (c23 s h eq) (add 405 (c8 s h eq) (add 534 (c24 s h eq) (add 535 (c25 s h eq) (add 540 (c27 s h eq) (add 417 (c9 s h eq) (add 546 (c28 s h eq) (add 675 (c35 s h eq) (add 678 (c36 s h eq) (add 679 (c37 s h eq) (add 552 (c29 s h eq) (add 681 (c39 s h eq) (add 684 (c40 s h eq) (add 558 (c30 s h eq) (add 696 (c41 s h eq) (add 441 (c10 s h eq) (add 702 (c42 s h eq) (add 450 (c11 s h eq) (add 585 (c31 s h eq) (add 462 (c12 s h eq) (add 720 (c43 s h eq) (add 594 (c32 s h eq) (add 726 (c44 s h eq) (add 606 (c33 s h eq) (add 2037 (c128 s h eq) (add 495 (c13 s h eq) (add 498 (c14 s h eq) (add 499 (c15 s h eq) (add 630 (c34 s h eq) (add 511 (c19 s h eq) (add 510 (c18 s h eq) (add 507 (c17 s h eq) (add 491 (c280 s h eq) (add 490 (c136 s h eq) (add 489 (c172 s h eq) (add 501 (c173 s h eq) (add 531 (c174 s h eq) (add 537 (c175 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h ht eq in
private theorem c282 : Cut (present s) (2^1594 ||| 2^1641 ||| 2^1748) 0 := propagate (add 426 (c281 s h eq) (add 936 (c55 s h eq) (add 1035 (c64 s h eq) (add 939 (c57 s h eq) (add 1032 (c62 s h eq) (add 846 (c49 s h eq) (add 855 (c276 s h eq) (add 1011 (c60 s h eq) (add 987 (c58 s h eq) (add 852 (c51 s h eq) (add 891 (c53 s h eq) (add 825 (c45 s h eq) (add 831 (c47 s h eq) (add 833 (c48 s h eq) (add 1034 (c63 s h eq) (add 938 (c56 s h eq) (add 848 (c50 s h eq) (add 2387 (c131 s h eq) (add 1013 (c61 s h eq) (add 989 (c59 s h eq) (add 893 (c54 s h eq) (add 854 (c52 s h eq) (add 827 (c46 s h eq) (add 801 (c181 s h ht) (add 915 (c266 s h ht) (add 809 (c248 s h eq) (add 807 (c220 s h eq) (add 803 (c217 s h eq) (add 849 (c146 s h eq) (add 917 (c250 s h eq) (add 843 (c3 s h) (add 845 (c235 s h eq) (add 851 (c236 s h eq) (add 941 (c237 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h ht eq in
private theorem c283 : Cut (present s) (2^1748) (2^1654 ||| 2^1642) := propagate (add 426 (c281 s h eq) (add 1570 (c66 s h eq) (add 1576 (c69 s h eq) (add 1579 (c72 s h eq) (add 2350 (c129 s h eq) (add 1582 (c75 s h eq) (add 1603 (c78 s h eq) (add 1606 (c81 s h eq) (add 2374 (c130 s h eq) (add 1738 (c106 s h eq) (add 1744 (c109 s h eq) (add 1750 (c112 s h eq) (add 1651 (c91 s h eq) (add 1648 (c89 s h eq) (add 1558 (c256 s h eq) (add 1600 (c257 s h eq) (add 1747 (c192 s h eq) (add 1641 (c279 s h eq) (add 1594 (c282 s h ht eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h ht eq in
private theorem c284 : Cut (present s) (2^1593 ||| 2^1748) 0 := propagate (add 426 (c281 s h eq) (add 833 (c48 s h eq) (add 1034 (c63 s h eq) (add 938 (c56 s h eq) (add 848 (c50 s h eq) (add 2387 (c131 s h eq) (add 1013 (c61 s h eq) (add 989 (c59 s h eq) (add 893 (c54 s h eq) (add 854 (c52 s h eq) (add 827 (c46 s h eq) (add 936 (c55 s h eq) (add 1035 (c64 s h eq) (add 939 (c57 s h eq) (add 1032 (c62 s h eq) (add 846 (c49 s h eq) (add 855 (c276 s h eq) (add 1011 (c60 s h eq) (add 987 (c58 s h eq) (add 852 (c51 s h eq) (add 891 (c53 s h eq) (add 825 (c45 s h eq) (add 831 (c47 s h eq) (add 809 (c248 s h eq) (add 807 (c220 s h eq) (add 803 (c217 s h eq) (add 851 (c205 s h eq) (add 917 (c206 s h eq) (add 941 (c207 s h eq) (add 849 (c262 s h eq) (add 915 (c265 s h eq) (add 801 (c180 s h ht) (add 845 (c4 s h) (add 843 (c3 s h) (add 0 (c235 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h ht eq in
private theorem c285 : Cut (present s) (2^1748) 0 := propagate (add 426 (c281 s h eq) (add 1569 (c65 s h eq) (add 1602 (c77 s h eq) (add 1605 (c80 s h eq) (add 1575 (c68 s h eq) (add 1737 (c105 s h eq) (add 1578 (c71 s h eq) (add 1581 (c74 s h eq) (add 1743 (c108 s h eq) (add 1647 (c88 s h eq) (add 2037 (c128 s h eq) (add 1650 (c90 s h eq) (add 1749 (c111 s h eq) (add 807 (c220 s h eq) (add 1599 (c254 s h eq) (add 1746 (c255 s h eq) (add 1653 (c277 s h eq) (add 1557 (c253 s h eq) (add 1593 (c284 s h ht eq) (add 1654 (c170 s h eq) (add 1641 (c5 s h) (add 1642 (c283 s h ht eq) (add 0 (c154 s h eq) (nil (present s))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c286 : Cut (present s) (2^1558 ||| 2^1641) 0 := propagate (add 511 (c19 s h eq) (add 500 (c16 s h eq) (add 499 (c15 s h eq) (add 535 (c25 s h eq) (add 536 (c26 s h eq) (add 680 (c38 s h eq) (add 679 (c37 s h eq) (add 512 (c20 s h eq) (add 491 (c222 s h eq) (add 490 (c144 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))) (by decide +kernel)
include s h ht eq in
private theorem c287 : Cut (present s) (2^491 ||| 2^803 ||| 2^1641) 0 := propagate (add 1664 (c94 s h eq) (add 1667 (c95 s h eq) (add 1796 (c122 s h eq) (add 1670 (c96 s h eq) (add 1673 (c97 s h eq) (add 1676 (c98 s h eq) (add 1679 (c99 s h eq) (add 1688 (c100 s h eq) (add 1694 (c101 s h eq) (add 1697 (c102 s h eq) (add 1571 (c67 s h eq) (add 1700 (c103 s h eq) (add 1829 (c123 s h eq) (add 1703 (c104 s h eq) (add 1832 (c124 s h eq) (add 1577 (c70 s h eq) (add 1835 (c125 s h eq) (add 1580 (c73 s h eq) (add 1838 (c126 s h eq) (add 1583 (c76 s h eq) (add 1841 (c127 s h eq) (add 1604 (c79 s h eq) (add 1607 (c82 s h eq) (add 1739 (c107 s h eq) (add 1613 (c83 s h eq) (add 1616 (c84 s h eq) (add 1745 (c110 s h eq) (add 2387 (c131 s h eq) (add 1619 (c85 s h eq) (add 1748 (c285 s h ht eq) (add 1622 (c86 s h eq) (add 1751 (c113 s h eq) (add 1628 (c87 s h eq) (add 1757 (c114 s h eq) (add 1760 (c115 s h eq) (add 1763 (c116 s h eq) (add 1766 (c117 s h eq) (add 1772 (c118 s h eq) (add 1790 (c275 s h eq) (add 1652 (c92 s h eq) (add 1781 (c119 s h eq) (add 1787 (c121 s h eq) (add 1784 (c120 s h eq) (add 1661 (c93 s h eq) (add 1691 (c230 s h eq) (add 1685 (c229 s h eq) (add 1655 (c228 s h eq) (add 1649 (c227 s h eq) (add 1643 (c226 s h eq) (add 1601 (c225 s h eq) (add 1559 (c240 s h ht) (add 1595 (c231 s h ht) (add 0 (c7 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h ht eq in
private theorem c288 : Cut (present s) (2^1594 ||| 2^1641) 0 := propagate (add 1664 (c94 s h eq) (add 1667 (c95 s h eq) (add 1796 (c122 s h eq) (add 1670 (c96 s h eq) (add 1673 (c97 s h eq) (add 1676 (c98 s h eq) (add 1679 (c99 s h eq) (add 1688 (c100 s h eq) (add 1694 (c101 s h eq) (add 1697 (c102 s h eq) (add 1571 (c67 s h eq) (add 1700 (c103 s h eq) (add 1829 (c123 s h eq) (add 1703 (c104 s h eq) (add 1832 (c124 s h eq) (add 1577 (c70 s h eq) (add 1835 (c125 s h eq) (add 1580 (c73 s h eq) (add 1838 (c126 s h eq) (add 1583 (c76 s h eq) (add 1841 (c127 s h eq) (add 1604 (c79 s h eq) (add 1607 (c82 s h eq) (add 1739 (c107 s h eq) (add 1613 (c83 s h eq) (add 1616 (c84 s h eq) (add 1745 (c110 s h eq) (add 2387 (c131 s h eq) (add 1619 (c85 s h eq) (add 1748 (c285 s h ht eq) (add 1622 (c86 s h eq) (add 1751 (c113 s h eq) (add 1628 (c87 s h eq) (add 1757 (c114 s h eq) (add 1760 (c115 s h eq) (add 1763 (c116 s h eq) (add 1766 (c117 s h eq) (add 1772 (c118 s h eq) (add 1790 (c275 s h eq) (add 1652 (c92 s h eq) (add 1781 (c119 s h eq) (add 1787 (c121 s h eq) (add 1784 (c120 s h eq) (add 1661 (c93 s h eq) (add 1691 (c230 s h eq) (add 1685 (c229 s h eq) (add 1655 (c228 s h eq) (add 1649 (c227 s h eq) (add 1643 (c226 s h eq) (add 1601 (c225 s h eq) (add 1559 (c150 s h eq) (add 1595 (c151 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h ht eq in
private theorem c289 : Cut (present s) (2^1641) 0 := propagate (add 1570 (c66 s h eq) (add 1576 (c69 s h eq) (add 1579 (c72 s h eq) (add 2350 (c129 s h eq) (add 1582 (c75 s h eq) (add 1603 (c78 s h eq) (add 1606 (c81 s h eq) (add 2374 (c130 s h eq) (add 1738 (c106 s h eq) (add 1744 (c109 s h eq) (add 1750 (c112 s h eq) (add 1651 (c91 s h eq) (add 1648 (c89 s h eq) (add 512 (c20 s h eq) (add 679 (c37 s h eq) (add 680 (c38 s h eq) (add 536 (c26 s h eq) (add 535 (c25 s h eq) (add 499 (c15 s h eq) (add 500 (c16 s h eq) (add 511 (c19 s h eq) (add 1664 (c94 s h eq) (add 1667 (c95 s h eq) (add 1796 (c122 s h eq) (add 1670 (c96 s h eq) (add 1673 (c97 s h eq) (add 1676 (c98 s h eq) (add 1679 (c99 s h eq) (add 1688 (c100 s h eq) (add 1694 (c101 s h eq) (add 1697 (c102 s h eq) (add 1571 (c67 s h eq) (add 1700 (c103 s h eq) (add 1829 (c123 s h eq) (add 1703 (c104 s h eq) (add 1832 (c124 s h eq) (add 1577 (c70 s h eq) (add 1835 (c125 s h eq) (add 1580 (c73 s h eq) (add 1838 (c126 s h eq) (add 1583 (c76 s h eq) (add 1841 (c127 s h eq) (add 1604 (c79 s h eq) (add 1607 (c82 s h eq) (add 1739 (c107 s h eq) (add 1613 (c83 s h eq) (add 1616 (c84 s h eq) (add 1745 (c110 s h eq) (add 1619 (c85 s h eq) (add 1748 (c285 s h ht eq) (add 1622 (c86 s h eq) (add 1751 (c113 s h eq) (add 1628 (c87 s h eq) (add 1757 (c114 s h eq) (add 1760 (c115 s h eq) (add 1763 (c116 s h eq) (add 1766 (c117 s h eq) (add 1772 (c118 s h eq) (add 1790 (c275 s h eq) (add 1652 (c92 s h eq) (add 1781 (c119 s h eq) (add 1787 (c121 s h eq) (add 1784 (c120 s h eq) (add 1661 (c93 s h eq) (add 833 (c48 s h eq) (add 1034 (c63 s h eq) (add 938 (c56 s h eq) (add 848 (c50 s h eq) (add 2387 (c131 s h eq) (add 1013 (c61 s h eq) (add 989 (c59 s h eq) (add 893 (c54 s h eq) (add 854 (c52 s h eq) (add 827 (c46 s h eq) (add 1642 (c154 s h eq) (add 1654 (c162 s h eq) (add 1600 (c223 s h eq) (add 1601 (c225 s h eq) (add 1643 (c226 s h eq) (add 1649 (c227 s h eq) (add 1655 (c228 s h eq) (add 1685 (c229 s h eq) (add 1691 (c230 s h eq) (add 1558 (c286 s h eq) (add 1594 (c288 s h ht eq) (add 1747 (c6 s h) (add 490 (c139 s h eq) (add 491 (c2 s h) (add 1559 (c224 s h eq) (add 803 (c287 s h ht eq) (add 1595 (c7 s h) (add 809 (c244 s h ht) (add 917 (c234 s h eq) (add 941 (c190 s h eq) (add 845 (c232 s h ht) (add 851 (c233 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h ht eq in
private theorem c290 : Cut (present s) (2^803 ||| 2^1595) (2^843) := propagate (add 936 (c55 s h eq) (add 1035 (c64 s h eq) (add 939 (c57 s h eq) (add 1032 (c62 s h eq) (add 846 (c49 s h eq) (add 855 (c276 s h eq) (add 1011 (c60 s h eq) (add 987 (c58 s h eq) (add 852 (c51 s h eq) (add 891 (c53 s h eq) (add 825 (c45 s h eq) (add 831 (c47 s h eq) (add 426 (c281 s h eq) (add 1569 (c65 s h eq) (add 1602 (c77 s h eq) (add 1605 (c80 s h eq) (add 1575 (c68 s h eq) (add 1737 (c105 s h eq) (add 1641 (c289 s h ht eq) (add 1578 (c71 s h eq) (add 1581 (c74 s h eq) (add 1743 (c108 s h eq) (add 1647 (c88 s h eq) (add 2037 (c128 s h eq) (add 1650 (c90 s h eq) (add 1749 (c111 s h eq) (add 849 (c258 s h eq) (add 1653 (c238 s h eq) (add 801 (c178 s h eq) (add 1599 (c188 s h eq) (add 1593 (c210 s h eq) (add 915 (c269 s h eq) (add 807 (c3 s h) (add 1557 (c202 s h ht) (add 1746 (c204 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h ht eq in
private theorem c291 : Cut (present s) (2^803 ||| 2^1559) 0 := propagate (add 512 (c20 s h eq) (add 679 (c37 s h eq) (add 680 (c38 s h eq) (add 536 (c26 s h eq) (add 535 (c25 s h eq) (add 499 (c15 s h eq) (add 500 (c16 s h eq) (add 511 (c19 s h eq) (add 1570 (c66 s h eq) (add 1576 (c69 s h eq) (add 1579 (c72 s h eq) (add 2350 (c129 s h eq) (add 1582 (c75 s h eq) (add 1603 (c78 s h eq) (add 1606 (c81 s h eq) (add 2374 (c130 s h eq) (add 1738 (c106 s h eq) (add 1744 (c109 s h eq) (add 1750 (c112 s h eq) (add 1651 (c91 s h eq) (add 1648 (c89 s h eq) (add 426 (c281 s h eq) (add 1569 (c65 s h eq) (add 1602 (c77 s h eq) (add 1605 (c80 s h eq) (add 1575 (c68 s h eq) (add 1737 (c105 s h eq) (add 1641 (c289 s h ht eq) (add 1578 (c71 s h eq) (add 1581 (c74 s h eq) (add 1743 (c108 s h eq) (add 1647 (c88 s h eq) (add 2037 (c128 s h eq) (add 1650 (c90 s h eq) (add 1749 (c111 s h eq) (add 1653 (c238 s h eq) (add 1654 (c159 s h eq) (add 1594 (c150 s h eq) (add 1599 (c187 s h eq) (add 1593 (c209 s h eq) (add 491 (c240 s h ht) (add 490 (c2 s h) (add 1600 (c138 s h eq) (add 1747 (c139 s h eq) (add 1642 (c155 s h eq) (add 1558 (c6 s h) (add 1557 (c141 s h eq) (add 1746 (c145 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c292 : Cut (present s) (2^1601) 0 := propagate (add 512 (c20 s h eq) (add 679 (c37 s h eq) (add 680 (c38 s h eq) (add 536 (c26 s h eq) (add 535 (c25 s h eq) (add 499 (c15 s h eq) (add 500 (c16 s h eq) (add 511 (c19 s h eq) (add 490 (c140 s h eq) (add 491 (c177 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))) (by decide +kernel)
include s h eq in
private theorem c293 : Cut (present s) (2^1593) (2^1747 ||| 2^1654 ||| 2^1642 ||| 2^1600) := propagate (add 1570 (c66 s h eq) (add 1576 (c69 s h eq) (add 1579 (c72 s h eq) (add 2350 (c129 s h eq) (add 1582 (c75 s h eq) (add 1603 (c78 s h eq) (add 1606 (c81 s h eq) (add 2374 (c130 s h eq) (add 1738 (c106 s h eq) (add 1744 (c109 s h eq) (add 1750 (c112 s h eq) (add 1651 (c91 s h eq) (add 1648 (c89 s h eq) (add 1558 (c142 s h eq) (add 1594 (c148 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c294 : Cut (present s) (2^803 ||| 2^1746) (2^843) := propagate (add 936 (c55 s h eq) (add 1035 (c64 s h eq) (add 939 (c57 s h eq) (add 1032 (c62 s h eq) (add 846 (c49 s h eq) (add 855 (c276 s h eq) (add 1011 (c60 s h eq) (add 987 (c58 s h eq) (add 852 (c51 s h eq) (add 891 (c53 s h eq) (add 825 (c45 s h eq) (add 831 (c47 s h eq) (add 849 (c258 s h eq) (add 801 (c178 s h eq) (add 807 (c204 s h eq) (add 915 (c268 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c295 : Cut (present s) (2^1557 ||| 2^1642) 0 := propagate (add 511 (c19 s h eq) (add 500 (c16 s h eq) (add 499 (c15 s h eq) (add 535 (c25 s h eq) (add 536 (c26 s h eq) (add 680 (c38 s h eq) (add 679 (c37 s h eq) (add 512 (c20 s h eq) (add 490 (c152 s h eq) (add 491 (c272 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))) (by decide +kernel)
include s h eq in
private theorem c296 : Cut (present s) (2^1557) (2^1654) := propagate (add 426 (c281 s h eq) (add 1570 (c66 s h eq) (add 1576 (c69 s h eq) (add 1579 (c72 s h eq) (add 2350 (c129 s h eq) (add 1582 (c75 s h eq) (add 1603 (c78 s h eq) (add 1606 (c81 s h eq) (add 2374 (c130 s h eq) (add 1738 (c106 s h eq) (add 1744 (c109 s h eq) (add 1750 (c112 s h eq) (add 1651 (c91 s h eq) (add 1648 (c89 s h eq) (add 1558 (c141 s h eq) (add 1594 (c147 s h eq) (add 1600 (c271 s h eq) (add 1747 (c273 s h eq) (add 1642 (c6 s h) (add 0 (c295 s h eq) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h ht eq in
private theorem c297 : Cut (present s) (2^803 ||| 2^1593) (2^1691 ||| 2^1685 ||| 2^1595) := propagate (add 1664 (c94 s h eq) (add 1667 (c95 s h eq) (add 1796 (c122 s h eq) (add 1670 (c96 s h eq) (add 1673 (c97 s h eq) (add 1676 (c98 s h eq) (add 1679 (c99 s h eq) (add 1688 (c100 s h eq) (add 1694 (c101 s h eq) (add 1697 (c102 s h eq) (add 1571 (c67 s h eq) (add 1700 (c103 s h eq) (add 1829 (c123 s h eq) (add 1703 (c104 s h eq) (add 1832 (c124 s h eq) (add 1577 (c70 s h eq) (add 1835 (c125 s h eq) (add 1580 (c73 s h eq) (add 1838 (c126 s h eq) (add 1583 (c76 s h eq) (add 1841 (c127 s h eq) (add 1601 (c292 s h eq) (add 1604 (c79 s h eq) (add 1607 (c82 s h eq) (add 1739 (c107 s h eq) (add 1613 (c83 s h eq) (add 1616 (c84 s h eq) (add 1745 (c110 s h eq) (add 2387 (c131 s h eq) (add 1619 (c85 s h eq) (add 1748 (c285 s h ht eq) (add 1622 (c86 s h eq) (add 1751 (c113 s h eq) (add 1628 (c87 s h eq) (add 1757 (c114 s h eq) (add 1760 (c115 s h eq) (add 1763 (c116 s h eq) (add 1766 (c117 s h eq) (add 1772 (c118 s h eq) (add 1790 (c275 s h eq) (add 1652 (c92 s h eq) (add 1781 (c119 s h eq) (add 1787 (c121 s h eq) (add 1784 (c120 s h eq) (add 1661 (c93 s h eq) (add 1570 (c66 s h eq) (add 1576 (c69 s h eq) (add 1579 (c72 s h eq) (add 2350 (c129 s h eq) (add 1582 (c75 s h eq) (add 1603 (c78 s h eq) (add 1606 (c81 s h eq) (add 2374 (c130 s h eq) (add 1738 (c106 s h eq) (add 1744 (c109 s h eq) (add 1750 (c112 s h eq) (add 1651 (c91 s h eq) (add 1648 (c89 s h eq) (add 512 (c20 s h eq) (add 679 (c37 s h eq) (add 680 (c38 s h eq) (add 536 (c26 s h eq) (add 535 (c25 s h eq) (add 499 (c15 s h eq) (add 500 (c16 s h eq) (add 511 (c19 s h eq) (add 1559 (c291 s h ht eq) (add 1655 (c214 s h eq) (add 1654 (c159 s h eq) (add 1558 (c142 s h eq) (add 1594 (c148 s h eq) (add 1600 (c208 s h eq) (add 1649 (c211 s h eq) (add 1643 (c7 s h) (add 1642 (c156 s h eq) (add 491 (c213 s h ht) (add 1747 (c6 s h) (add 490 (c2 s h) (add 0 (c139 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h ht eq in
private theorem c298 : Cut (present s) (2^803) (2^1691 ||| 2^1685 ||| 2^843) := propagate (add 1569 (c65 s h eq) (add 1602 (c77 s h eq) (add 1605 (c80 s h eq) (add 1575 (c68 s h eq) (add 1737 (c105 s h eq) (add 1641 (c289 s h ht eq) (add 1578 (c71 s h eq) (add 1581 (c74 s h eq) (add 1743 (c108 s h eq) (add 1647 (c88 s h eq) (add 2037 (c128 s h eq) (add 1650 (c90 s h eq) (add 1749 (c111 s h eq) (add 1570 (c66 s h eq) (add 1576 (c69 s h eq) (add 1579 (c72 s h eq) (add 2350 (c129 s h eq) (add 1582 (c75 s h eq) (add 1603 (c78 s h eq) (add 1606 (c81 s h eq) (add 2374 (c130 s h eq) (add 1738 (c106 s h eq) (add 1744 (c109 s h eq) (add 1750 (c112 s h eq) (add 1651 (c91 s h eq) (add 1648 (c89 s h eq) (add 1664 (c94 s h eq) (add 1667 (c95 s h eq) (add 1796 (c122 s h eq) (add 1670 (c96 s h eq) (add 1673 (c97 s h eq) (add 1676 (c98 s h eq) (add 1679 (c99 s h eq) (add 1688 (c100 s h eq) (add 1694 (c101 s h eq) (add 1697 (c102 s h eq) (add 1571 (c67 s h eq) (add 1700 (c103 s h eq) (add 1829 (c123 s h eq) (add 1703 (c104 s h eq) (add 1832 (c124 s h eq) (add 1577 (c70 s h eq) (add 1835 (c125 s h eq) (add 1580 (c73 s h eq) (add 1838 (c126 s h eq) (add 1583 (c76 s h eq) (add 1841 (c127 s h eq) (add 1601 (c292 s h eq) (add 1604 (c79 s h eq) (add 1607 (c82 s h eq) (add 1739 (c107 s h eq) (add 1613 (c83 s h eq) (add 1616 (c84 s h eq) (add 1745 (c110 s h eq) (add 2387 (c131 s h eq) (add 1619 (c85 s h eq) (add 1748 (c285 s h ht eq) (add 1622 (c86 s h eq) (add 1751 (c113 s h eq) (add 1628 (c87 s h eq) (add 1757 (c114 s h eq) (add 1760 (c115 s h eq) (add 1763 (c116 s h eq) (add 1766 (c117 s h eq) (add 1772 (c118 s h eq) (add 1790 (c275 s h eq) (add 1652 (c92 s h eq) (add 1781 (c119 s h eq) (add 1787 (c121 s h eq) (add 1784 (c120 s h eq) (add 1661 (c93 s h eq) (add 1746 (c294 s h eq) (add 1595 (c290 s h ht eq) (add 1654 (c159 s h eq) (add 1557 (c296 s h eq) (add 1559 (c291 s h ht eq) (add 1653 (c238 s h eq) (add 1655 (c214 s h eq) (add 1593 (c297 s h ht eq) (add 1599 (c5 s h) (add 1558 (c143 s h eq) (add 1594 (c149 s h eq) (add 1642 (c153 s h eq) (add 1600 (c186 s h eq) (add 1643 (c189 s h eq) (add 1747 (c6 s h) (add 1649 (c7 s h) (add 0 (c191 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h ht eq in
private theorem c299 : Cut (present s) (2^803 ||| 2^1685) (2^1746) := propagate (add 512 (c20 s h eq) (add 679 (c37 s h eq) (add 680 (c38 s h eq) (add 536 (c26 s h eq) (add 535 (c25 s h eq) (add 499 (c15 s h eq) (add 500 (c16 s h eq) (add 511 (c19 s h eq) (add 1569 (c65 s h eq) (add 1602 (c77 s h eq) (add 1605 (c80 s h eq) (add 1575 (c68 s h eq) (add 1737 (c105 s h eq) (add 1641 (c289 s h ht eq) (add 1578 (c71 s h eq) (add 1581 (c74 s h eq) (add 1743 (c108 s h eq) (add 1647 (c88 s h eq) (add 2037 (c128 s h eq) (add 1650 (c90 s h eq) (add 1749 (c111 s h eq) (add 1570 (c66 s h eq) (add 1576 (c69 s h eq) (add 1579 (c72 s h eq) (add 2350 (c129 s h eq) (add 1582 (c75 s h eq) (add 1603 (c78 s h eq) (add 1606 (c81 s h eq) (add 2374 (c130 s h eq) (add 1738 (c106 s h eq) (add 1744 (c109 s h eq) (add 1750 (c112 s h eq) (add 1651 (c91 s h eq) (add 1648 (c89 s h eq) (add 1654 (c159 s h eq) (add 1557 (c296 s h eq) (add 1653 (c238 s h eq) (add 1642 (c157 s h eq) (add 491 (c215 s h ht) (add 490 (c2 s h) (add 1600 (c138 s h eq) (add 1747 (c139 s h eq) (add 1593 (c293 s h eq) (add 1599 (c5 s h) (add 1558 (c143 s h eq) (add 1594 (c149 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h ht eq in
private theorem c300 : Cut (present s) (2^803) (2^843) := propagate (add 1569 (c65 s h eq) (add 1602 (c77 s h eq) (add 1605 (c80 s h eq) (add 1575 (c68 s h eq) (add 1737 (c105 s h eq) (add 1641 (c289 s h ht eq) (add 1578 (c71 s h eq) (add 1581 (c74 s h eq) (add 1743 (c108 s h eq) (add 1647 (c88 s h eq) (add 2037 (c128 s h eq) (add 1650 (c90 s h eq) (add 1749 (c111 s h eq) (add 512 (c20 s h eq) (add 679 (c37 s h eq) (add 680 (c38 s h eq) (add 536 (c26 s h eq) (add 535 (c25 s h eq) (add 499 (c15 s h eq) (add 500 (c16 s h eq) (add 511 (c19 s h eq) (add 1570 (c66 s h eq) (add 1576 (c69 s h eq) (add 1579 (c72 s h eq) (add 2350 (c129 s h eq) (add 1582 (c75 s h eq) (add 1603 (c78 s h eq) (add 1606 (c81 s h eq) (add 2374 (c130 s h eq) (add 1738 (c106 s h eq) (add 1744 (c109 s h eq) (add 1750 (c112 s h eq) (add 1651 (c91 s h eq) (add 1648 (c89 s h eq) (add 1654 (c159 s h eq) (add 1557 (c296 s h eq) (add 1653 (c238 s h eq) (add 1746 (c294 s h eq) (add 1685 (c299 s h ht eq) (add 1691 (c298 s h ht eq) (add 1642 (c158 s h eq) (add 1593 (c216 s h eq) (add 491 (c241 s h ht) (add 1599 (c5 s h) (add 490 (c2 s h) (add 1558 (c143 s h eq) (add 1594 (c149 s h eq) (add 1600 (c186 s h eq) (add 1747 (c139 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h ht eq in
private theorem c301 : Cut (present s) (2^803 ||| 2^1599) (2^1642) := propagate (add 1570 (c66 s h eq) (add 1576 (c69 s h eq) (add 1579 (c72 s h eq) (add 2350 (c129 s h eq) (add 1582 (c75 s h eq) (add 1603 (c78 s h eq) (add 1606 (c81 s h eq) (add 2374 (c130 s h eq) (add 1738 (c106 s h eq) (add 1744 (c109 s h eq) (add 1750 (c112 s h eq) (add 1651 (c91 s h eq) (add 1648 (c89 s h eq) (add 512 (c20 s h eq) (add 679 (c37 s h eq) (add 680 (c38 s h eq) (add 536 (c26 s h eq) (add 535 (c25 s h eq) (add 499 (c15 s h eq) (add 500 (c16 s h eq) (add 511 (c19 s h eq) (add 1664 (c94 s h eq) (add 1667 (c95 s h eq) (add 1796 (c122 s h eq) (add 1670 (c96 s h eq) (add 1673 (c97 s h eq) (add 1676 (c98 s h eq) (add 1679 (c99 s h eq) (add 1688 (c100 s h eq) (add 1694 (c101 s h eq) (add 1697 (c102 s h eq) (add 1571 (c67 s h eq) (add 1700 (c103 s h eq) (add 1829 (c123 s h eq) (add 1703 (c104 s h eq) (add 1832 (c124 s h eq) (add 1577 (c70 s h eq) (add 1835 (c125 s h eq) (add 1580 (c73 s h eq) (add 1838 (c126 s h eq) (add 1583 (c76 s h eq) (add 1841 (c127 s h eq) (add 1601 (c292 s h eq) (add 1604 (c79 s h eq) (add 1607 (c82 s h eq) (add 1739 (c107 s h eq) (add 1613 (c83 s h eq) (add 1616 (c84 s h eq) (add 1745 (c110 s h eq) (add 2387 (c131 s h eq) (add 1619 (c85 s h eq) (add 1748 (c285 s h ht eq) (add 1622 (c86 s h eq) (add 1751 (c113 s h eq) (add 1628 (c87 s h eq) (add 1757 (c114 s h eq) (add 1760 (c115 s h eq) (add 1763 (c116 s h eq) (add 1766 (c117 s h eq) (add 1772 (c118 s h eq) (add 1790 (c275 s h eq) (add 1652 (c92 s h eq) (add 1781 (c119 s h eq) (add 1787 (c121 s h eq) (add 1784 (c120 s h eq) (add 1661 (c93 s h eq) (add 843 (c300 s h ht eq) (add 1746 (c239 s h eq) (add 1685 (c299 s h ht eq) (add 1559 (c291 s h ht eq) (add 1655 (c214 s h eq) (add 1654 (c159 s h eq) (add 1558 (c143 s h eq) (add 1594 (c149 s h eq) (add 1600 (c186 s h eq) (add 1595 (c188 s h eq) (add 1643 (c189 s h eq) (add 1747 (c6 s h) (add 490 (c139 s h eq) (add 1649 (c191 s h eq) (add 491 (c2 s h) (add 1691 (c7 s h) (add 0 (c241 s h ht) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h ht eq in
private theorem c302 : Cut (present s) (2^803 ||| 2^1593) 0 := propagate (add 843 (c300 s h ht eq) (add 1746 (c239 s h eq) (add 1685 (c299 s h ht eq) (add 1595 (c210 s h eq) (add 1691 (c216 s h eq) (add 0 (c297 s h ht eq) (nil (present s)))))))) (by decide +kernel)
include s h ht eq in
private theorem c303 : Cut (present s) (2^803) 0 := propagate (add 1569 (c65 s h eq) (add 1602 (c77 s h eq) (add 1605 (c80 s h eq) (add 1575 (c68 s h eq) (add 1737 (c105 s h eq) (add 1641 (c289 s h ht eq) (add 1578 (c71 s h eq) (add 1581 (c74 s h eq) (add 1743 (c108 s h eq) (add 1647 (c88 s h eq) (add 2037 (c128 s h eq) (add 1650 (c90 s h eq) (add 1749 (c111 s h eq) (add 1654 (c159 s h eq) (add 1653 (c238 s h eq) (add 1557 (c296 s h eq) (add 843 (c300 s h ht eq) (add 1746 (c239 s h eq) (add 1593 (c302 s h ht eq) (add 1599 (c5 s h) (add 1642 (c153 s h eq) (add 0 (c301 s h ht eq) (nil (present s)))))))))))))))))))))))) (by decide +kernel)
include s h ht eq in
private theorem c304 : Cut (present s) (2^809 ||| 2^1599 ||| 2^1685) 0 := propagate (add 1570 (c66 s h eq) (add 1576 (c69 s h eq) (add 1579 (c72 s h eq) (add 2350 (c129 s h eq) (add 1582 (c75 s h eq) (add 1603 (c78 s h eq) (add 1606 (c81 s h eq) (add 2374 (c130 s h eq) (add 1738 (c106 s h eq) (add 1744 (c109 s h eq) (add 1750 (c112 s h eq) (add 1651 (c91 s h eq) (add 1648 (c89 s h eq) (add 512 (c20 s h eq) (add 679 (c37 s h eq) (add 680 (c38 s h eq) (add 536 (c26 s h eq) (add 535 (c25 s h eq) (add 499 (c15 s h eq) (add 500 (c16 s h eq) (add 511 (c19 s h eq) (add 1600 (c186 s h eq) (add 1642 (c153 s h eq) (add 1594 (c149 s h eq) (add 1558 (c143 s h eq) (add 1654 (c168 s h eq) (add 491 (c193 s h ht) (add 1747 (c6 s h) (add 490 (c2 s h) (add 0 (c139 s h eq) (nil (present s)))))))))))))))))))))))))))))))) (by decide +kernel)
include s h ht eq in
private theorem c305 : Cut (present s) (2^809 ||| 2^1599) 0 := propagate (add 1664 (c94 s h eq) (add 1667 (c95 s h eq) (add 1796 (c122 s h eq) (add 1670 (c96 s h eq) (add 1673 (c97 s h eq) (add 1676 (c98 s h eq) (add 1679 (c99 s h eq) (add 1688 (c100 s h eq) (add 1694 (c101 s h eq) (add 1697 (c102 s h eq) (add 1571 (c67 s h eq) (add 1700 (c103 s h eq) (add 1829 (c123 s h eq) (add 1703 (c104 s h eq) (add 1832 (c124 s h eq) (add 1577 (c70 s h eq) (add 1835 (c125 s h eq) (add 1580 (c73 s h eq) (add 1838 (c126 s h eq) (add 1583 (c76 s h eq) (add 1841 (c127 s h eq) (add 1601 (c292 s h eq) (add 1604 (c79 s h eq) (add 1607 (c82 s h eq) (add 1739 (c107 s h eq) (add 1613 (c83 s h eq) (add 1616 (c84 s h eq) (add 1745 (c110 s h eq) (add 2387 (c131 s h eq) (add 1619 (c85 s h eq) (add 1748 (c285 s h ht eq) (add 1622 (c86 s h eq) (add 1751 (c113 s h eq) (add 1628 (c87 s h eq) (add 1757 (c114 s h eq) (add 1760 (c115 s h eq) (add 1763 (c116 s h eq) (add 1766 (c117 s h eq) (add 1772 (c118 s h eq) (add 1790 (c275 s h eq) (add 1652 (c92 s h eq) (add 1781 (c119 s h eq) (add 1787 (c121 s h eq) (add 1784 (c120 s h eq) (add 1661 (c93 s h eq) (add 1570 (c66 s h eq) (add 1576 (c69 s h eq) (add 1579 (c72 s h eq) (add 2350 (c129 s h eq) (add 1582 (c75 s h eq) (add 1603 (c78 s h eq) (add 1606 (c81 s h eq) (add 2374 (c130 s h eq) (add 1738 (c106 s h eq) (add 1744 (c109 s h eq) (add 1750 (c112 s h eq) (add 1651 (c91 s h eq) (add 1648 (c89 s h eq) (add 512 (c20 s h eq) (add 679 (c37 s h eq) (add 680 (c38 s h eq) (add 536 (c26 s h eq) (add 535 (c25 s h eq) (add 499 (c15 s h eq) (add 500 (c16 s h eq) (add 511 (c19 s h eq) (add 1655 (c247 s h eq) (add 1649 (c246 s h eq) (add 1558 (c143 s h eq) (add 1594 (c149 s h eq) (add 1642 (c153 s h eq) (add 1600 (c186 s h eq) (add 1559 (c187 s h eq) (add 1595 (c188 s h eq) (add 1643 (c189 s h eq) (add 1685 (c304 s h ht eq) (add 1691 (c7 s h) (add 1654 (c169 s h eq) (add 491 (c196 s h ht) (add 1747 (c6 s h) (add 490 (c2 s h) (add 0 (c139 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h ht eq in
private theorem c306 : Cut (present s) (2^809 ||| 2^1691) 0 := propagate (add 1569 (c65 s h eq) (add 1602 (c77 s h eq) (add 1605 (c80 s h eq) (add 1575 (c68 s h eq) (add 1737 (c105 s h eq) (add 1641 (c289 s h ht eq) (add 1578 (c71 s h eq) (add 1581 (c74 s h eq) (add 1743 (c108 s h eq) (add 1647 (c88 s h eq) (add 2037 (c128 s h eq) (add 1650 (c90 s h eq) (add 1749 (c111 s h eq) (add 1599 (c305 s h ht eq) (add 807 (c199 s h eq) (add 1653 (c277 s h eq) (add 1746 (c243 s h eq) (add 1654 (c169 s h eq) (add 1593 (c216 s h eq) (add 1557 (c296 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h ht eq in
private theorem c307 : Cut (present s) (2^809 ||| 2^1643) (2^1654) := propagate (add 1749 (c111 s h eq) (add 1650 (c90 s h eq) (add 2037 (c128 s h eq) (add 1647 (c88 s h eq) (add 1743 (c108 s h eq) (add 1581 (c74 s h eq) (add 1578 (c71 s h eq) (add 1641 (c289 s h ht eq) (add 1737 (c105 s h eq) (add 1575 (c68 s h eq) (add 1605 (c80 s h eq) (add 1602 (c77 s h eq) (add 1569 (c65 s h eq) (add 512 (c20 s h eq) (add 679 (c37 s h eq) (add 680 (c38 s h eq) (add 536 (c26 s h eq) (add 535 (c25 s h eq) (add 499 (c15 s h eq) (add 500 (c16 s h eq) (add 511 (c19 s h eq) (add 1746 (c243 s h eq) (add 807 (c199 s h eq) (add 1653 (c277 s h eq) (add 1599 (c305 s h ht eq) (add 1557 (c296 s h eq) (add 1593 (c5 s h) (add 1600 (c208 s h eq) (add 1642 (c156 s h eq) (add 491 (c245 s h ht) (add 1747 (c293 s h eq) (add 490 (c2 s h) (add 0 (c139 s h eq) (nil (present s))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h ht eq in
private theorem c308 : Cut (present s) (2^809) (2^1654) := propagate (add 1569 (c65 s h eq) (add 1602 (c77 s h eq) (add 1605 (c80 s h eq) (add 1575 (c68 s h eq) (add 1737 (c105 s h eq) (add 1641 (c289 s h ht eq) (add 1578 (c71 s h eq) (add 1581 (c74 s h eq) (add 1743 (c108 s h eq) (add 1647 (c88 s h eq) (add 2037 (c128 s h eq) (add 1650 (c90 s h eq) (add 1749 (c111 s h eq) (add 1664 (c94 s h eq) (add 1667 (c95 s h eq) (add 1796 (c122 s h eq) (add 1670 (c96 s h eq) (add 1673 (c97 s h eq) (add 1676 (c98 s h eq) (add 1679 (c99 s h eq) (add 1688 (c100 s h eq) (add 1694 (c101 s h eq) (add 1697 (c102 s h eq) (add 1571 (c67 s h eq) (add 1700 (c103 s h eq) (add 1829 (c123 s h eq) (add 1703 (c104 s h eq) (add 1832 (c124 s h eq) (add 1577 (c70 s h eq) (add 1835 (c125 s h eq) (add 1580 (c73 s h eq) (add 1838 (c126 s h eq) (add 1583 (c76 s h eq) (add 1841 (c127 s h eq) (add 1601 (c292 s h eq) (add 1604 (c79 s h eq) (add 1607 (c82 s h eq) (add 1739 (c107 s h eq) (add 1613 (c83 s h eq) (add 1616 (c84 s h eq) (add 1745 (c110 s h eq) (add 2387 (c131 s h eq) (add 1619 (c85 s h eq) (add 1748 (c285 s h ht eq) (add 1622 (c86 s h eq) (add 1751 (c113 s h eq) (add 1628 (c87 s h eq) (add 1757 (c114 s h eq) (add 1760 (c115 s h eq) (add 1763 (c116 s h eq) (add 1766 (c117 s h eq) (add 1772 (c118 s h eq) (add 1790 (c275 s h eq) (add 1652 (c92 s h eq) (add 1781 (c119 s h eq) (add 1787 (c121 s h eq) (add 1784 (c120 s h eq) (add 1661 (c93 s h eq) (add 512 (c20 s h eq) (add 679 (c37 s h eq) (add 680 (c38 s h eq) (add 536 (c26 s h eq) (add 535 (c25 s h eq) (add 499 (c15 s h eq) (add 500 (c16 s h eq) (add 511 (c19 s h eq) (add 1691 (c306 s h ht eq) (add 1599 (c305 s h ht eq) (add 807 (c199 s h eq) (add 1653 (c277 s h eq) (add 1655 (c247 s h eq) (add 1649 (c246 s h eq) (add 1746 (c243 s h eq) (add 1557 (c296 s h eq) (add 1593 (c5 s h) (add 1600 (c208 s h eq) (add 1559 (c209 s h eq) (add 1595 (c210 s h eq) (add 1643 (c307 s h ht eq) (add 1685 (c7 s h) (add 1642 (c157 s h eq) (add 491 (c193 s h ht) (add 1747 (c293 s h eq) (add 490 (c2 s h) (add 0 (c139 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h ht eq in
private theorem c309 : Cut (present s) (2^809) 0 := propagate (add 426 (c281 s h eq) (add 1664 (c94 s h eq) (add 1667 (c95 s h eq) (add 1796 (c122 s h eq) (add 1670 (c96 s h eq) (add 1673 (c97 s h eq) (add 1676 (c98 s h eq) (add 1679 (c99 s h eq) (add 1688 (c100 s h eq) (add 1694 (c101 s h eq) (add 1697 (c102 s h eq) (add 1571 (c67 s h eq) (add 1700 (c103 s h eq) (add 1829 (c123 s h eq) (add 1703 (c104 s h eq) (add 1832 (c124 s h eq) (add 1577 (c70 s h eq) (add 1835 (c125 s h eq) (add 1580 (c73 s h eq) (add 1838 (c126 s h eq) (add 1583 (c76 s h eq) (add 1841 (c127 s h eq) (add 1601 (c292 s h eq) (add 1604 (c79 s h eq) (add 1607 (c82 s h eq) (add 1739 (c107 s h eq) (add 1613 (c83 s h eq) (add 1616 (c84 s h eq) (add 1745 (c110 s h eq) (add 2387 (c131 s h eq) (add 1619 (c85 s h eq) (add 1748 (c285 s h ht eq) (add 1622 (c86 s h eq) (add 1751 (c113 s h eq) (add 1628 (c87 s h eq) (add 1757 (c114 s h eq) (add 1760 (c115 s h eq) (add 1763 (c116 s h eq) (add 1766 (c117 s h eq) (add 1772 (c118 s h eq) (add 1790 (c275 s h eq) (add 1652 (c92 s h eq) (add 1781 (c119 s h eq) (add 1787 (c121 s h eq) (add 1784 (c120 s h eq) (add 1661 (c93 s h eq) (add 1569 (c65 s h eq) (add 1602 (c77 s h eq) (add 1605 (c80 s h eq) (add 1575 (c68 s h eq) (add 1737 (c105 s h eq) (add 1641 (c289 s h ht eq) (add 1578 (c71 s h eq) (add 1581 (c74 s h eq) (add 1743 (c108 s h eq) (add 1647 (c88 s h eq) (add 2037 (c128 s h eq) (add 1650 (c90 s h eq) (add 1749 (c111 s h eq) (add 807 (c199 s h eq) (add 1746 (c243 s h eq) (add 1649 (c246 s h eq) (add 1655 (c247 s h eq) (add 1653 (c277 s h eq) (add 1599 (c305 s h ht eq) (add 1691 (c306 s h ht eq) (add 1654 (c308 s h ht eq) (add 1643 (c166 s h eq) (add 1685 (c168 s h eq) (add 1557 (c161 s h eq) (add 1559 (c165 s h eq) (add 1595 (c7 s h) (add 1593 (c5 s h) (add 0 (c210 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h ht eq in
private theorem c310 : Cut (present s) (2^1654) (2^1691 ||| 2^1649) := propagate (add 426 (c281 s h eq) (add 1664 (c94 s h eq) (add 1667 (c95 s h eq) (add 1796 (c122 s h eq) (add 1670 (c96 s h eq) (add 1673 (c97 s h eq) (add 1676 (c98 s h eq) (add 1679 (c99 s h eq) (add 1688 (c100 s h eq) (add 1694 (c101 s h eq) (add 1697 (c102 s h eq) (add 1571 (c67 s h eq) (add 1700 (c103 s h eq) (add 1829 (c123 s h eq) (add 1703 (c104 s h eq) (add 1832 (c124 s h eq) (add 1577 (c70 s h eq) (add 1835 (c125 s h eq) (add 1580 (c73 s h eq) (add 1838 (c126 s h eq) (add 1583 (c76 s h eq) (add 1841 (c127 s h eq) (add 1601 (c292 s h eq) (add 1604 (c79 s h eq) (add 1607 (c82 s h eq) (add 1739 (c107 s h eq) (add 1613 (c83 s h eq) (add 1616 (c84 s h eq) (add 1745 (c110 s h eq) (add 2387 (c131 s h eq) (add 1619 (c85 s h eq) (add 1748 (c285 s h ht eq) (add 1622 (c86 s h eq) (add 1751 (c113 s h eq) (add 1628 (c87 s h eq) (add 1757 (c114 s h eq) (add 1760 (c115 s h eq) (add 1763 (c116 s h eq) (add 1766 (c117 s h eq) (add 1772 (c118 s h eq) (add 1790 (c275 s h eq) (add 1652 (c92 s h eq) (add 1781 (c119 s h eq) (add 1787 (c121 s h eq) (add 1784 (c120 s h eq) (add 1661 (c93 s h eq) (add 1569 (c65 s h eq) (add 1602 (c77 s h eq) (add 1605 (c80 s h eq) (add 1575 (c68 s h eq) (add 1737 (c105 s h eq) (add 1641 (c289 s h ht eq) (add 1578 (c71 s h eq) (add 1581 (c74 s h eq) (add 1743 (c108 s h eq) (add 1647 (c88 s h eq) (add 2037 (c128 s h eq) (add 1650 (c90 s h eq) (add 1749 (c111 s h eq) (add 1653 (c163 s h eq) (add 1643 (c166 s h eq) (add 1655 (c167 s h eq) (add 1685 (c168 s h eq) (add 1557 (c161 s h eq) (add 1746 (c164 s h eq) (add 1559 (c165 s h eq) (add 1595 (c7 s h) (add 1599 (c188 s h eq) (add 1593 (c210 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c311 : Cut (present s) (2^845 ||| 2^1746) (2^915) := propagate (add 936 (c55 s h eq) (add 1035 (c64 s h eq) (add 939 (c57 s h eq) (add 1032 (c62 s h eq) (add 846 (c49 s h eq) (add 855 (c276 s h eq) (add 1011 (c60 s h eq) (add 987 (c58 s h eq) (add 852 (c51 s h eq) (add 891 (c53 s h eq) (add 825 (c45 s h eq) (add 831 (c47 s h eq) (add 849 (c259 s h eq) (add 843 (c235 s h eq) (add 801 (c183 s h eq) (add 807 (c204 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c312 : Cut (present s) (2^1653) 0 := propagate (add 807 (c203 s h eq) (add 0 (c277 s h eq) (nil (present s)))) (by decide +kernel)
include s h ht eq in
private theorem c313 : Cut (present s) (2^845 ||| 2^1595) (2^1593 ||| 2^1557) := propagate (add 1569 (c65 s h eq) (add 1602 (c77 s h eq) (add 1605 (c80 s h eq) (add 1575 (c68 s h eq) (add 1737 (c105 s h eq) (add 1641 (c289 s h ht eq) (add 1578 (c71 s h eq) (add 1581 (c74 s h eq) (add 1743 (c108 s h eq) (add 1647 (c88 s h eq) (add 2037 (c128 s h eq) (add 1653 (c312 s h eq) (add 1650 (c90 s h eq) (add 1749 (c111 s h eq) (add 1599 (c188 s h eq) (add 915 (c269 s h eq) (add 1746 (c5 s h) (add 0 (c311 s h eq) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c314 : Cut (present s) (2^845 ||| 2^1746) 0 := propagate (add 915 (c268 s h eq) (add 0 (c311 s h eq) (nil (present s)))) (by decide +kernel)
include s h ht eq in
private theorem c315 : Cut (present s) (2^845) (2^1691 ||| 2^1593) := propagate (add 1569 (c65 s h eq) (add 1602 (c77 s h eq) (add 1605 (c80 s h eq) (add 1575 (c68 s h eq) (add 1737 (c105 s h eq) (add 1641 (c289 s h ht eq) (add 1578 (c71 s h eq) (add 1581 (c74 s h eq) (add 1743 (c108 s h eq) (add 1647 (c88 s h eq) (add 2037 (c128 s h eq) (add 1653 (c312 s h eq) (add 1650 (c90 s h eq) (add 1749 (c111 s h eq) (add 1570 (c66 s h eq) (add 1576 (c69 s h eq) (add 1579 (c72 s h eq) (add 2350 (c129 s h eq) (add 1582 (c75 s h eq) (add 1603 (c78 s h eq) (add 1606 (c81 s h eq) (add 2374 (c130 s h eq) (add 1738 (c106 s h eq) (add 1744 (c109 s h eq) (add 1750 (c112 s h eq) (add 1651 (c91 s h eq) (add 1648 (c89 s h eq) (add 426 (c281 s h eq) (add 512 (c20 s h eq) (add 679 (c37 s h eq) (add 680 (c38 s h eq) (add 536 (c26 s h eq) (add 535 (c25 s h eq) (add 499 (c15 s h eq) (add 500 (c16 s h eq) (add 511 (c19 s h eq) (add 1664 (c94 s h eq) (add 1667 (c95 s h eq) (add 1796 (c122 s h eq) (add 1670 (c96 s h eq) (add 1673 (c97 s h eq) (add 1676 (c98 s h eq) (add 1679 (c99 s h eq) (add 1688 (c100 s h eq) (add 1694 (c101 s h eq) (add 1697 (c102 s h eq) (add 1571 (c67 s h eq) (add 1700 (c103 s h eq) (add 1829 (c123 s h eq) (add 1703 (c104 s h eq) (add 1832 (c124 s h eq) (add 1577 (c70 s h eq) (add 1835 (c125 s h eq) (add 1580 (c73 s h eq) (add 1838 (c126 s h eq) (add 1583 (c76 s h eq) (add 1841 (c127 s h eq) (add 1601 (c292 s h eq) (add 1604 (c79 s h eq) (add 1607 (c82 s h eq) (add 1739 (c107 s h eq) (add 1613 (c83 s h eq) (add 1616 (c84 s h eq) (add 1745 (c110 s h eq) (add 2387 (c131 s h eq) (add 1619 (c85 s h eq) (add 1748 (c285 s h ht eq) (add 1622 (c86 s h eq) (add 1751 (c113 s h eq) (add 1628 (c87 s h eq) (add 1757 (c114 s h eq) (add 1760 (c115 s h eq) (add 1763 (c116 s h eq) (add 1766 (c117 s h eq) (add 1772 (c118 s h eq) (add 1790 (c275 s h eq) (add 1652 (c92 s h eq) (add 1781 (c119 s h eq) (add 1787 (c121 s h eq) (add 1784 (c120 s h eq) (add 1661 (c93 s h eq) (add 1649 (c219 s h eq) (add 1654 (c310 s h ht eq) (add 1557 (c296 s h eq) (add 1746 (c314 s h eq) (add 1595 (c313 s h ht eq) (add 1599 (c5 s h) (add 1558 (c143 s h eq) (add 1594 (c149 s h eq) (add 1642 (c153 s h eq) (add 1600 (c186 s h eq) (add 1559 (c187 s h eq) (add 1643 (c189 s h eq) (add 1747 (c6 s h) (add 490 (c139 s h eq) (add 1655 (c274 s h eq) (add 491 (c2 s h) (add 1685 (c7 s h) (add 0 (c194 s h ht) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h ht eq in
private theorem c316 : Cut (present s) (2^845 ||| 2^1685) (2^1691) := propagate (add 512 (c20 s h eq) (add 679 (c37 s h eq) (add 680 (c38 s h eq) (add 536 (c26 s h eq) (add 535 (c25 s h eq) (add 499 (c15 s h eq) (add 500 (c16 s h eq) (add 511 (c19 s h eq) (add 1593 (c315 s h ht eq) (add 1600 (c208 s h eq) (add 1649 (c219 s h eq) (add 1654 (c310 s h ht eq) (add 1642 (c157 s h eq) (add 491 (c194 s h ht) (add 1747 (c293 s h eq) (add 490 (c2 s h) (add 0 (c139 s h eq) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h ht eq in
private theorem c317 : Cut (present s) (2^845) (2^1691) := propagate (add 1664 (c94 s h eq) (add 1667 (c95 s h eq) (add 1796 (c122 s h eq) (add 1670 (c96 s h eq) (add 1673 (c97 s h eq) (add 1676 (c98 s h eq) (add 1679 (c99 s h eq) (add 1688 (c100 s h eq) (add 1694 (c101 s h eq) (add 1697 (c102 s h eq) (add 1571 (c67 s h eq) (add 1700 (c103 s h eq) (add 1829 (c123 s h eq) (add 1703 (c104 s h eq) (add 1832 (c124 s h eq) (add 1577 (c70 s h eq) (add 1835 (c125 s h eq) (add 1580 (c73 s h eq) (add 1838 (c126 s h eq) (add 1583 (c76 s h eq) (add 1841 (c127 s h eq) (add 1601 (c292 s h eq) (add 1604 (c79 s h eq) (add 1607 (c82 s h eq) (add 1739 (c107 s h eq) (add 1613 (c83 s h eq) (add 1616 (c84 s h eq) (add 1745 (c110 s h eq) (add 2387 (c131 s h eq) (add 1619 (c85 s h eq) (add 1748 (c285 s h ht eq) (add 1622 (c86 s h eq) (add 1751 (c113 s h eq) (add 1628 (c87 s h eq) (add 1757 (c114 s h eq) (add 1760 (c115 s h eq) (add 1763 (c116 s h eq) (add 1766 (c117 s h eq) (add 1772 (c118 s h eq) (add 1790 (c275 s h eq) (add 1652 (c92 s h eq) (add 1781 (c119 s h eq) (add 1787 (c121 s h eq) (add 1784 (c120 s h eq) (add 1661 (c93 s h eq) (add 512 (c20 s h eq) (add 679 (c37 s h eq) (add 680 (c38 s h eq) (add 536 (c26 s h eq) (add 535 (c25 s h eq) (add 499 (c15 s h eq) (add 500 (c16 s h eq) (add 511 (c19 s h eq) (add 1649 (c219 s h eq) (add 1654 (c310 s h ht eq) (add 1593 (c315 s h ht eq) (add 1600 (c208 s h eq) (add 1559 (c209 s h eq) (add 1595 (c210 s h eq) (add 1655 (c212 s h eq) (add 1685 (c316 s h ht eq) (add 1643 (c7 s h) (add 1642 (c156 s h eq) (add 491 (c218 s h ht) (add 1747 (c293 s h eq) (add 490 (c2 s h) (add 0 (c139 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h ht eq in
private theorem c318 : Cut (present s) (2^845) 0 := propagate (add 1569 (c65 s h eq) (add 1602 (c77 s h eq) (add 1605 (c80 s h eq) (add 1575 (c68 s h eq) (add 1737 (c105 s h eq) (add 1641 (c289 s h ht eq) (add 1578 (c71 s h eq) (add 1581 (c74 s h eq) (add 1743 (c108 s h eq) (add 1647 (c88 s h eq) (add 2037 (c128 s h eq) (add 1653 (c312 s h eq) (add 1650 (c90 s h eq) (add 1749 (c111 s h eq) (add 512 (c20 s h eq) (add 679 (c37 s h eq) (add 680 (c38 s h eq) (add 536 (c26 s h eq) (add 535 (c25 s h eq) (add 499 (c15 s h eq) (add 500 (c16 s h eq) (add 511 (c19 s h eq) (add 1570 (c66 s h eq) (add 1576 (c69 s h eq) (add 1579 (c72 s h eq) (add 2350 (c129 s h eq) (add 1582 (c75 s h eq) (add 1603 (c78 s h eq) (add 1606 (c81 s h eq) (add 2374 (c130 s h eq) (add 1738 (c106 s h eq) (add 1744 (c109 s h eq) (add 1750 (c112 s h eq) (add 1651 (c91 s h eq) (add 1648 (c89 s h eq) (add 1746 (c314 s h eq) (add 1691 (c317 s h ht eq) (add 1642 (c158 s h eq) (add 1654 (c169 s h eq) (add 1593 (c216 s h eq) (add 491 (c197 s h ht) (add 1557 (c296 s h eq) (add 1599 (c5 s h) (add 490 (c2 s h) (add 1558 (c143 s h eq) (add 1594 (c149 s h eq) (add 1600 (c186 s h eq) (add 1747 (c139 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h ht eq in
private theorem c319 : Cut (present s) (2^851) 0 := propagate (add 936 (c55 s h eq) (add 1035 (c64 s h eq) (add 939 (c57 s h eq) (add 1032 (c62 s h eq) (add 846 (c49 s h eq) (add 855 (c276 s h eq) (add 1011 (c60 s h eq) (add 987 (c58 s h eq) (add 852 (c51 s h eq) (add 891 (c53 s h eq) (add 825 (c45 s h eq) (add 831 (c47 s h eq) (add 1569 (c65 s h eq) (add 1602 (c77 s h eq) (add 1605 (c80 s h eq) (add 1575 (c68 s h eq) (add 1737 (c105 s h eq) (add 1641 (c289 s h ht eq) (add 1578 (c71 s h eq) (add 1581 (c74 s h eq) (add 1743 (c108 s h eq) (add 1647 (c88 s h eq) (add 2037 (c128 s h eq) (add 1653 (c312 s h eq) (add 1650 (c90 s h eq) (add 1749 (c111 s h eq) (add 1654 (c160 s h eq) (add 801 (c179 s h eq) (add 1599 (c184 s h eq) (add 807 (c200 s h eq) (add 1593 (c205 s h eq) (add 843 (c236 s h eq) (add 849 (c260 s h eq) (add 1557 (c296 s h eq) (add 915 (c3 s h) (add 1746 (c5 s h) (add 0 (c268 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h ht eq in
private theorem c320 : Cut (present s) (2^917) (2^1654) := propagate (add 1569 (c65 s h eq) (add 1602 (c77 s h eq) (add 1605 (c80 s h eq) (add 1575 (c68 s h eq) (add 1737 (c105 s h eq) (add 1641 (c289 s h ht eq) (add 1578 (c71 s h eq) (add 1581 (c74 s h eq) (add 1743 (c108 s h eq) (add 1647 (c88 s h eq) (add 2037 (c128 s h eq) (add 1653 (c312 s h eq) (add 1650 (c90 s h eq) (add 1749 (c111 s h eq) (add 1570 (c66 s h eq) (add 1576 (c69 s h eq) (add 1579 (c72 s h eq) (add 2350 (c129 s h eq) (add 1582 (c75 s h eq) (add 1603 (c78 s h eq) (add 1606 (c81 s h eq) (add 2374 (c130 s h eq) (add 1738 (c106 s h eq) (add 1744 (c109 s h eq) (add 1750 (c112 s h eq) (add 1651 (c91 s h eq) (add 1648 (c89 s h eq) (add 512 (c20 s h eq) (add 679 (c37 s h eq) (add 680 (c38 s h eq) (add 536 (c26 s h eq) (add 535 (c25 s h eq) (add 499 (c15 s h eq) (add 500 (c16 s h eq) (add 511 (c19 s h eq) (add 1664 (c94 s h eq) (add 1667 (c95 s h eq) (add 1796 (c122 s h eq) (add 1670 (c96 s h eq) (add 1673 (c97 s h eq) (add 1676 (c98 s h eq) (add 1679 (c99 s h eq) (add 1688 (c100 s h eq) (add 1694 (c101 s h eq) (add 1697 (c102 s h eq) (add 1571 (c67 s h eq) (add 1700 (c103 s h eq) (add 1829 (c123 s h eq) (add 1703 (c104 s h eq) (add 1832 (c124 s h eq) (add 1577 (c70 s h eq) (add 1835 (c125 s h eq) (add 1580 (c73 s h eq) (add 1838 (c126 s h eq) (add 1583 (c76 s h eq) (add 1841 (c127 s h eq) (add 1601 (c292 s h eq) (add 1604 (c79 s h eq) (add 1607 (c82 s h eq) (add 1739 (c107 s h eq) (add 1613 (c83 s h eq) (add 1616 (c84 s h eq) (add 1745 (c110 s h eq) (add 2387 (c131 s h eq) (add 1619 (c85 s h eq) (add 1748 (c285 s h ht eq) (add 1622 (c86 s h eq) (add 1751 (c113 s h eq) (add 1628 (c87 s h eq) (add 1757 (c114 s h eq) (add 1760 (c115 s h eq) (add 1763 (c116 s h eq) (add 1766 (c117 s h eq) (add 1772 (c118 s h eq) (add 1790 (c275 s h eq) (add 1652 (c92 s h eq) (add 1781 (c119 s h eq) (add 1787 (c121 s h eq) (add 1784 (c120 s h eq) (add 1661 (c93 s h eq) (add 1655 (c252 s h eq) (add 1649 (c251 s h eq) (add 1594 (c250 s h eq) (add 1746 (c249 s h eq) (add 1595 (c234 s h eq) (add 1593 (c206 s h eq) (add 1557 (c296 s h eq) (add 1599 (c5 s h) (add 1558 (c143 s h eq) (add 1642 (c153 s h eq) (add 1600 (c186 s h eq) (add 1559 (c187 s h eq) (add 1643 (c189 s h eq) (add 1747 (c6 s h) (add 490 (c139 s h eq) (add 491 (c2 s h) (add 1691 (c198 s h ht) (add 1685 (c195 s h ht) (add 0 (c7 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h ht eq in
private theorem c321 : Cut (present s) (2^917) 0 := propagate (add 1649 (c251 s h eq) (add 1654 (c320 s h ht eq) (add 1691 (c169 s h eq) (add 0 (c310 s h ht eq) (nil (present s)))))) (by decide +kernel)
include s h ht eq in
private theorem c322 : Cut (present s) 0 (2^941) := propagate (add 917 (c321 s h ht eq) (add 827 (c46 s h eq) (add 854 (c52 s h eq) (add 893 (c54 s h eq) (add 989 (c59 s h eq) (add 1013 (c61 s h eq) (add 2387 (c131 s h eq) (add 848 (c50 s h eq) (add 809 (c309 s h ht eq) (add 803 (c303 s h ht eq) (add 938 (c56 s h eq) (add 845 (c318 s h ht eq) (add 1034 (c63 s h eq) (add 851 (c319 s h ht eq) (add 833 (c48 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h ht eq in
private theorem c323 : Cut (present s) (2^1599) 0 := propagate (add 941 (c322 s h ht eq) (add 0 (c185 s h eq) (nil (present s)))) (by decide +kernel)
include s h ht eq in
private theorem c324 : Cut (present s) (2^807) 0 := propagate (add 941 (c322 s h ht eq) (add 0 (c201 s h eq) (nil (present s)))) (by decide +kernel)
include s h ht eq in
private theorem c325 : Cut (present s) (2^1593) 0 := propagate (add 941 (c322 s h ht eq) (add 0 (c207 s h eq) (nil (present s)))) (by decide +kernel)
include s h ht eq in
private theorem c326 : Cut (present s) (2^843) 0 := propagate (add 941 (c322 s h ht eq) (add 0 (c237 s h eq) (nil (present s)))) (by decide +kernel)
include s h ht eq in
private theorem c327 : Cut (present s) (2^849) 0 := propagate (add 941 (c322 s h ht eq) (add 0 (c261 s h eq) (nil (present s)))) (by decide +kernel)
include s h ht eq in
private theorem c328 : Cut (present s) (2^915) 0 := propagate (add 941 (c322 s h ht eq) (add 0 (c264 s h eq) (nil (present s)))) (by decide +kernel)
include s h ht eq in
private theorem c329 : Cut (present s) (2^1557) 0 := propagate (add 941 (c322 s h ht eq) (add 0 (c270 s h eq) (nil (present s)))) (by decide +kernel)
include s h ht eq in
private theorem c330 : Cut (present s) 0 (2^801) := propagate (add 843 (c326 s h ht eq) (add 831 (c47 s h eq) (add 825 (c45 s h eq) (add 891 (c53 s h eq) (add 852 (c51 s h eq) (add 987 (c58 s h eq) (add 1011 (c60 s h eq) (add 855 (c276 s h eq) (add 846 (c49 s h eq) (add 1032 (c62 s h eq) (add 849 (c327 s h ht eq) (add 939 (c57 s h eq) (add 1035 (c64 s h eq) (add 936 (c55 s h eq) (add 807 (c324 s h ht eq) (add 915 (c328 s h ht eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h ht eq in
private theorem c331 : Cut (present s) 0 (2^1746) := propagate (add 1557 (c329 s h ht eq) (add 1599 (c323 s h ht eq) (add 1593 (c325 s h ht eq) (add 1749 (c111 s h eq) (add 1650 (c90 s h eq) (add 1653 (c312 s h eq) (add 2037 (c128 s h eq) (add 1647 (c88 s h eq) (add 1743 (c108 s h eq) (add 1581 (c74 s h eq) (add 1578 (c71 s h eq) (add 1641 (c289 s h ht eq) (add 1737 (c105 s h eq) (add 1575 (c68 s h eq) (add 1605 (c80 s h eq) (add 1602 (c77 s h eq) (add 1569 (c65 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h ht eq in
private theorem c332 : Cut (present s) 0 0 := propagate (add 801 (c330 s h ht eq) (add 1746 (c331 s h ht eq) (add 0 (c183 s h eq) (nil (present s))))) (by decide +kernel)
include s h ht eq in
theorem close : False := c332 s h ht eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch17x3
