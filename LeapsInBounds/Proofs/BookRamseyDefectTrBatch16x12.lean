module
public import LeapsInBounds.Proofs.BookRamseyDefectTrColorCut
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch16x12
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {r d : Mat} (s : Layout r 16) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 67906624)
include s h in
private theorem c0 : Cut (present s) 0 717034836952319666039132091215141995076690108945306100071343455635851062694638724671577535503316021108543088016841555137094662300747793033950714655898073524790770272328645408620237569444366507905045242273444584021295104 := fullCut s h 0 1 (by decide +kernel)
include s h in
private theorem c1 : Cut (present s) 0 414188520216775168309491905660739864590685897797809833465894191310109988697490352891083259581876271648067823561717389175222022953285695406172224485861685155349042264829958214612416911311549827557606311776820198452999866759794100253069991793343809756325678244323025860363972243364371125269508909540160507570290688 := fullCut s h 1 0 (by decide +kernel)
include s h in
private theorem c2 : Cut (present s) 0 4417837447841865900066689543189578896986287084293146542598139064537288903714291130234725768672139304101941206953318266262391852701848091232306005724741015368345667770284902425217887446737044835351136985018733322472908570368728067551722810828752336802977773745210430552627279555242953734109523152039608822850241743327335377202899426688842429362579169061561420190821199386923097855059482462141035011045003059761472774126983452781768744061794629380515044116463007725518345765859125746876817557279934372436864289212492565632537986508839627106605258699287914745165392681944318280089625157589914066061198720156176223336953059897286877150832768740451211506004910096331935372540883605405668384469931035028763822201067536384 := fullCut s h 1 1 (by decide +kernel)
include s h in
private theorem c3 : Cut (present s) 0 36190922215573502700294640393785302323870007260453286720713173161241584635080439540705277124281672522872485721996480827114805821902475082684387778024737121207891462230771449675090999434186586687446601952295666805509522406691029552759656404929014757195769445958654498393364520596650396303399271276355224999759797193129099622012927639201620249097509141985131499060691423613973555408092150352764128080750953625399226456563702453001676195070645582198208731277110919239797937517678759111698025169118504900212143683703050965002133307796401709713173821238331910590156665015142499855272225852169499572445077745218920040497943290999789480765683580984896029868235307974644619515343204158541626970759426314518099820405327719825408 := fullCut s h 1 2 (by decide +kernel)
include s h in
private theorem c4 : Cut (present s) 0 1250203617672019413610114405778813575472092973104240490625590747325985250727537275963593923215047812246670118476965060915280388261748694929689200156526359977280957380071886994929449573743180691978661162777995139410383209844289880256406292796638917384648847132773902205811731680005285146188138424231256129228530425234974988417959786301266734886710745890311458256999804336475325237421597171872201325125100908967119920905590389127263879876678647454304230639309839797726824223350733179927642900742166495532989520612367102565927394746126846255479231442802865181830256483090522360301712434108565460683022623736078433254907042002319255639317314273280 := fullCut s h 2 0 (by decide +kernel)
include s h in
private theorem c5 : Cut (present s) 0 4417837447841865900066689543189578896986287084293146542598139064537288903714291130234725768672139304101941206953318266262391852701848091232306005724741015368345667770284902425217887446737117233630543898040447029793969251587120870836888769432161306630087251632496357501828748798183533716385054943699265204872580370421038060172625069369821149253207911457478916049308719449650097435856702077758571618221895759816286134843762998647120279196346757307556909988244846200427836307480981079078556675248936451864344322378025330851056463104671115117038976082386615840350979058966941471550187485672804274856594171559717377385951195109522835032427021334745245985691039456911321522512335445807034963731504656657600663969951907840 := fullCut s h 2 1 (by decide +kernel)
include s h in
private theorem c6 : Cut (present s) 0 36190922215573502700294640393785302323870007260453383450532896637757471158996579257754748071848573077486869806330923966697847559684501480451628646801206109014081046563672334806970252127265953770791467836259567329826190702672356730997239952565893751282896947377904277542179768446793399823275756401651282364518461126003576029081668085899904893903177641814438036911858612103578023725837729345847382116959490623864808937341176839982033592400807371228377393796953779205944194483234985944704244680159016196444073528088180081434401404043440396968501009571285479592630073429339357384055628704101486492795066802847097244313183197201844060812549965609750363289439568405460500298151946329594150338951998146370665758647185070620672 := fullCut s h 2 2 (by decide +kernel)
include s h eq in
private theorem c7 : Cut (present s) (2^499) 0 := oneCut s h eq 499 5148 (by decide +kernel)
include s h eq in
private theorem c8 : Cut (present s) (2^511) 0 := oneCut s h eq 511 1032 (by decide +kernel)
include s h eq in
private theorem c9 : Cut (present s) (2^535) 0 := oneCut s h eq 535 5148 (by decide +kernel)
include s h eq in
private theorem c10 : Cut (present s) (2^586) 0 := oneCut s h eq 586 4156 (by decide +kernel)
include s h eq in
private theorem c11 : Cut (present s) (2^607) 0 := oneCut s h eq 607 5194 (by decide +kernel)
include s h eq in
private theorem c12 : Cut (present s) (2^631) 0 := oneCut s h eq 631 5202 (by decide +kernel)
include s h eq in
private theorem c13 : Cut (present s) (2^676) 0 := oneCut s h eq 676 5185 (by decide +kernel)
include s h eq in
private theorem c14 : Cut (present s) (2^682) 0 := oneCut s h eq 682 5185 (by decide +kernel)
include s h eq in
private theorem c15 : Cut (present s) (2^685) 0 := oneCut s h eq 685 5284 (by decide +kernel)
include s h eq in
private theorem c16 : Cut (present s) (2^697) 0 := oneCut s h eq 697 5672 (by decide +kernel)
include s h eq in
private theorem c17 : Cut (present s) (2^703) 0 := oneCut s h eq 703 4202 (by decide +kernel)
include s h eq in
private theorem c18 : Cut (present s) (2^727) 0 := oneCut s h eq 727 5202 (by decide +kernel)
include s h eq in
private theorem c19 : Cut (present s) (2^801) 0 := oneCut s h eq 801 5442 (by decide +kernel)
include s h eq in
private theorem c20 : Cut (present s) (2^803) 0 := oneCut s h eq 803 5442 (by decide +kernel)
include s h eq in
private theorem c21 : Cut (present s) (2^811) 0 := oneCut s h eq 811 9278 (by decide +kernel)
include s h eq in
private theorem c22 : Cut (present s) (2^825) 0 := oneCut s h eq 825 5442 (by decide +kernel)
include s h eq in
private theorem c23 : Cut (present s) (2^827) 0 := oneCut s h eq 827 5442 (by decide +kernel)
include s h eq in
private theorem c24 : Cut (present s) (2^831) 0 := oneCut s h eq 831 5396 (by decide +kernel)
include s h eq in
private theorem c25 : Cut (present s) (2^832) 0 := oneCut s h eq 832 5268 (by decide +kernel)
include s h eq in
private theorem c26 : Cut (present s) (2^833) 0 := oneCut s h eq 833 5268 (by decide +kernel)
include s h eq in
private theorem c27 : Cut (present s) (2^835) 0 := oneCut s h eq 835 5140 (by decide +kernel)
include s h eq in
private theorem c28 : Cut (present s) (2^838) 0 := oneCut s h eq 838 5142 (by decide +kernel)
include s h eq in
private theorem c29 : Cut (present s) (2^846) 0 := oneCut s h eq 846 1026 (by decide +kernel)
include s h eq in
private theorem c30 : Cut (present s) (2^847) 0 := oneCut s h eq 847 1026 (by decide +kernel)
include s h eq in
private theorem c31 : Cut (present s) (2^848) 0 := oneCut s h eq 848 1026 (by decide +kernel)
include s h eq in
private theorem c32 : Cut (present s) (2^849) 0 := oneCut s h eq 849 1026 (by decide +kernel)
include s h eq in
private theorem c33 : Cut (present s) (2^850) 0 := oneCut s h eq 850 1026 (by decide +kernel)
include s h eq in
private theorem c34 : Cut (present s) (2^851) 0 := oneCut s h eq 851 1026 (by decide +kernel)
include s h eq in
private theorem c35 : Cut (present s) (2^852) 0 := oneCut s h eq 852 4156 (by decide +kernel)
include s h eq in
private theorem c36 : Cut (present s) (2^853) 0 := oneCut s h eq 853 4156 (by decide +kernel)
include s h eq in
private theorem c37 : Cut (present s) (2^854) 0 := oneCut s h eq 854 4156 (by decide +kernel)
include s h eq in
private theorem c38 : Cut (present s) (2^855) 0 := oneCut s h eq 855 4156 (by decide +kernel)
include s h eq in
private theorem c39 : Cut (present s) (2^859) 0 := oneCut s h eq 859 4126 (by decide +kernel)
include s h eq in
private theorem c40 : Cut (present s) (2^880) 0 := oneCut s h eq 880 5156 (by decide +kernel)
include s h eq in
private theorem c41 : Cut (present s) (2^891) 0 := oneCut s h eq 891 5416 (by decide +kernel)
include s h eq in
private theorem c42 : Cut (present s) (2^893) 0 := oneCut s h eq 893 5416 (by decide +kernel)
include s h eq in
private theorem c43 : Cut (present s) (2^895) 0 := oneCut s h eq 895 5160 (by decide +kernel)
include s h eq in
private theorem c44 : Cut (present s) (2^898) 0 := oneCut s h eq 898 5162 (by decide +kernel)
include s h eq in
private theorem c45 : Cut (present s) (2^901) 0 := oneCut s h eq 901 4156 (by decide +kernel)
include s h eq in
private theorem c46 : Cut (present s) (2^904) 0 := oneCut s h eq 904 4156 (by decide +kernel)
include s h eq in
private theorem c47 : Cut (present s) (2^919) 0 := oneCut s h eq 919 9278 (by decide +kernel)
include s h eq in
private theorem c48 : Cut (present s) (2^925) 0 := oneCut s h eq 925 4156 (by decide +kernel)
include s h eq in
private theorem c49 : Cut (present s) (2^928) 0 := oneCut s h eq 928 4156 (by decide +kernel)
include s h eq in
private theorem c50 : Cut (present s) (2^936) 0 := oneCut s h eq 936 4156 (by decide +kernel)
include s h eq in
private theorem c51 : Cut (present s) (2^937) 0 := oneCut s h eq 937 4156 (by decide +kernel)
include s h eq in
private theorem c52 : Cut (present s) (2^938) 0 := oneCut s h eq 938 4156 (by decide +kernel)
include s h eq in
private theorem c53 : Cut (present s) (2^939) 0 := oneCut s h eq 939 4156 (by decide +kernel)
include s h eq in
private theorem c54 : Cut (present s) (2^940) 0 := oneCut s h eq 940 4156 (by decide +kernel)
include s h eq in
private theorem c55 : Cut (present s) (2^941) 0 := oneCut s h eq 941 4156 (by decide +kernel)
include s h eq in
private theorem c56 : Cut (present s) (2^943) 0 := oneCut s h eq 943 4154 (by decide +kernel)
include s h eq in
private theorem c57 : Cut (present s) (2^946) 0 := oneCut s h eq 946 4154 (by decide +kernel)
include s h eq in
private theorem c58 : Cut (present s) (2^949) 0 := oneCut s h eq 949 4156 (by decide +kernel)
include s h eq in
private theorem c59 : Cut (present s) (2^970) 0 := oneCut s h eq 970 4156 (by decide +kernel)
include s h eq in
private theorem c60 : Cut (present s) (2^976) 0 := oneCut s h eq 976 5185 (by decide +kernel)
include s h eq in
private theorem c61 : Cut (present s) (2^987) 0 := oneCut s h eq 987 5185 (by decide +kernel)
include s h eq in
private theorem c62 : Cut (present s) (2^988) 0 := oneCut s h eq 988 5185 (by decide +kernel)
include s h eq in
private theorem c63 : Cut (present s) (2^989) 0 := oneCut s h eq 989 5185 (by decide +kernel)
include s h eq in
private theorem c64 : Cut (present s) (2^991) 0 := oneCut s h eq 991 1026 (by decide +kernel)
include s h eq in
private theorem c65 : Cut (present s) (2^994) 0 := oneCut s h eq 994 1026 (by decide +kernel)
include s h eq in
private theorem c66 : Cut (present s) (2^1011) 0 := oneCut s h eq 1011 5185 (by decide +kernel)
include s h eq in
private theorem c67 : Cut (present s) (2^1012) 0 := oneCut s h eq 1012 5185 (by decide +kernel)
include s h eq in
private theorem c68 : Cut (present s) (2^1013) 0 := oneCut s h eq 1013 5185 (by decide +kernel)
include s h eq in
private theorem c69 : Cut (present s) (2^1015) 0 := oneCut s h eq 1015 1026 (by decide +kernel)
include s h eq in
private theorem c70 : Cut (present s) (2^1018) 0 := oneCut s h eq 1018 1026 (by decide +kernel)
include s h eq in
private theorem c71 : Cut (present s) (2^1021) 0 := oneCut s h eq 1021 5396 (by decide +kernel)
include s h eq in
private theorem c72 : Cut (present s) (2^1024) 0 := oneCut s h eq 1024 5460 (by decide +kernel)
include s h eq in
private theorem c73 : Cut (present s) (2^1032) 0 := oneCut s h eq 1032 5442 (by decide +kernel)
include s h eq in
private theorem c74 : Cut (present s) (2^1034) 0 := oneCut s h eq 1034 5442 (by decide +kernel)
include s h eq in
private theorem c75 : Cut (present s) (2^1035) 0 := oneCut s h eq 1035 5187 (by decide +kernel)
include s h eq in
private theorem c76 : Cut (present s) (2^1036) 0 := oneCut s h eq 1036 5187 (by decide +kernel)
include s h eq in
private theorem c77 : Cut (present s) (2^1037) 0 := oneCut s h eq 1037 5187 (by decide +kernel)
include s h eq in
private theorem c78 : Cut (present s) (2^1039) 0 := oneCut s h eq 1039 4186 (by decide +kernel)
include s h eq in
private theorem c79 : Cut (present s) (2^1042) 0 := oneCut s h eq 1042 4186 (by decide +kernel)
include s h eq in
private theorem c80 : Cut (present s) (2^1045) 0 := oneCut s h eq 1045 4156 (by decide +kernel)
include s h eq in
private theorem c81 : Cut (present s) (2^1060) 0 := oneCut s h eq 1060 5185 (by decide +kernel)
include s h eq in
private theorem c82 : Cut (present s) (2^1081) 0 := oneCut s h eq 1081 5224 (by decide +kernel)
include s h eq in
private theorem c83 : Cut (present s) (2^1084) 0 := oneCut s h eq 1084 5224 (by decide +kernel)
include s h eq in
private theorem c84 : Cut (present s) (2^1569) 0 := oneCut s h eq 1569 5642 (by decide +kernel)
include s h eq in
private theorem c85 : Cut (present s) (2^1570) 0 := oneCut s h eq 1570 5642 (by decide +kernel)
include s h eq in
private theorem c86 : Cut (present s) (2^1578) 0 := oneCut s h eq 1578 5176 (by decide +kernel)
include s h eq in
private theorem c87 : Cut (present s) (2^1579) 0 := oneCut s h eq 1579 5176 (by decide +kernel)
include s h eq in
private theorem c88 : Cut (present s) (2^1580) 0 := oneCut s h eq 1580 5176 (by decide +kernel)
include s h eq in
private theorem c89 : Cut (present s) (2^1600) 0 := oneCut s h eq 1600 5268 (by decide +kernel)
include s h eq in
private theorem c90 : Cut (present s) (2^1601) 0 := oneCut s h eq 1601 5268 (by decide +kernel)
include s h eq in
private theorem c91 : Cut (present s) (2^1602) 0 := oneCut s h eq 1602 1040 (by decide +kernel)
include s h eq in
private theorem c92 : Cut (present s) (2^1603) 0 := oneCut s h eq 1603 1040 (by decide +kernel)
include s h eq in
private theorem c93 : Cut (present s) (2^1604) 0 := oneCut s h eq 1604 1040 (by decide +kernel)
include s h eq in
private theorem c94 : Cut (present s) (2^1605) 0 := oneCut s h eq 1605 1040 (by decide +kernel)
include s h eq in
private theorem c95 : Cut (present s) (2^1606) 0 := oneCut s h eq 1606 1040 (by decide +kernel)
include s h eq in
private theorem c96 : Cut (present s) (2^1607) 0 := oneCut s h eq 1607 1040 (by decide +kernel)
include s h eq in
private theorem c97 : Cut (present s) (2^1616) 0 := oneCut s h eq 1616 5144 (by decide +kernel)
include s h eq in
private theorem c98 : Cut (present s) (2^1619) 0 := oneCut s h eq 1619 5146 (by decide +kernel)
include s h eq in
private theorem c99 : Cut (present s) (2^1622) 0 := oneCut s h eq 1622 4156 (by decide +kernel)
include s h eq in
private theorem c100 : Cut (present s) (2^1628) 0 := oneCut s h eq 1628 4126 (by decide +kernel)
include s h eq in
private theorem c101 : Cut (present s) (2^1647) 0 := oneCut s h eq 1647 5668 (by decide +kernel)
include s h eq in
private theorem c102 : Cut (present s) (2^1648) 0 := oneCut s h eq 1648 5668 (by decide +kernel)
include s h eq in
private theorem c103 : Cut (present s) (2^1650) 0 := oneCut s h eq 1650 5164 (by decide +kernel)
include s h eq in
private theorem c104 : Cut (present s) (2^1651) 0 := oneCut s h eq 1651 5164 (by decide +kernel)
include s h eq in
private theorem c105 : Cut (present s) (2^1652) 0 := oneCut s h eq 1652 5164 (by decide +kernel)
include s h eq in
private theorem c106 : Cut (present s) (2^1661) 0 := oneCut s h eq 1661 5160 (by decide +kernel)
include s h eq in
private theorem c107 : Cut (present s) (2^1664) 0 := oneCut s h eq 1664 4650 (by decide +kernel)
include s h eq in
private theorem c108 : Cut (present s) (2^1667) 0 := oneCut s h eq 1667 4650 (by decide +kernel)
include s h eq in
private theorem c109 : Cut (present s) (2^1670) 0 := oneCut s h eq 1670 4156 (by decide +kernel)
include s h eq in
private theorem c110 : Cut (present s) (2^1673) 0 := oneCut s h eq 1673 4156 (by decide +kernel)
include s h eq in
private theorem c111 : Cut (present s) (2^1676) 0 := oneCut s h eq 1676 4142 (by decide +kernel)
include s h eq in
private theorem c112 : Cut (present s) (2^1679) 0 := oneCut s h eq 1679 4142 (by decide +kernel)
include s h eq in
private theorem c113 : Cut (present s) (2^1688) 0 := oneCut s h eq 1688 5176 (by decide +kernel)
include s h eq in
private theorem c114 : Cut (present s) (2^1694) 0 := oneCut s h eq 1694 4156 (by decide +kernel)
include s h eq in
private theorem c115 : Cut (present s) (2^1697) 0 := oneCut s h eq 1697 4156 (by decide +kernel)
include s h eq in
private theorem c116 : Cut (present s) (2^1700) 0 := oneCut s h eq 1700 4150 (by decide +kernel)
include s h eq in
private theorem c117 : Cut (present s) (2^1703) 0 := oneCut s h eq 1703 4150 (by decide +kernel)
include s h eq in
private theorem c118 : Cut (present s) (2^1737) 0 := oneCut s h eq 1737 4156 (by decide +kernel)
include s h eq in
private theorem c119 : Cut (present s) (2^1738) 0 := oneCut s h eq 1738 4156 (by decide +kernel)
include s h eq in
private theorem c120 : Cut (present s) (2^1739) 0 := oneCut s h eq 1739 4156 (by decide +kernel)
include s h eq in
private theorem c121 : Cut (present s) (2^1743) 0 := oneCut s h eq 1743 5185 (by decide +kernel)
include s h eq in
private theorem c122 : Cut (present s) (2^1744) 0 := oneCut s h eq 1744 5185 (by decide +kernel)
include s h eq in
private theorem c123 : Cut (present s) (2^1745) 0 := oneCut s h eq 1745 5185 (by decide +kernel)
include s h eq in
private theorem c124 : Cut (present s) (2^1746) 0 := oneCut s h eq 1746 5442 (by decide +kernel)
include s h eq in
private theorem c125 : Cut (present s) (2^1747) 0 := oneCut s h eq 1747 5698 (by decide +kernel)
include s h eq in
private theorem c126 : Cut (present s) (2^1748) 0 := oneCut s h eq 1748 5442 (by decide +kernel)
include s h eq in
private theorem c127 : Cut (present s) (2^1749) 0 := oneCut s h eq 1749 1088 (by decide +kernel)
include s h eq in
private theorem c128 : Cut (present s) (2^1750) 0 := oneCut s h eq 1750 1088 (by decide +kernel)
include s h eq in
private theorem c129 : Cut (present s) (2^1751) 0 := oneCut s h eq 1751 1088 (by decide +kernel)
include s h eq in
private theorem c130 : Cut (present s) (2^1757) 0 := oneCut s h eq 1757 5185 (by decide +kernel)
include s h eq in
private theorem c131 : Cut (present s) (2^1760) 0 := oneCut s h eq 1760 5186 (by decide +kernel)
include s h eq in
private theorem c132 : Cut (present s) (2^1763) 0 := oneCut s h eq 1763 1088 (by decide +kernel)
include s h eq in
private theorem c133 : Cut (present s) (2^1772) 0 := oneCut s h eq 1772 5194 (by decide +kernel)
include s h eq in
private theorem c134 : Cut (present s) (2^1775) 0 := oneCut s h eq 1775 1088 (by decide +kernel)
include s h eq in
private theorem c135 : Cut (present s) (2^1781) 0 := oneCut s h eq 1781 5185 (by decide +kernel)
include s h eq in
private theorem c136 : Cut (present s) (2^1784) 0 := oneCut s h eq 1784 5186 (by decide +kernel)
include s h eq in
private theorem c137 : Cut (present s) (2^1787) 0 := oneCut s h eq 1787 1088 (by decide +kernel)
include s h eq in
private theorem c138 : Cut (present s) (2^1793) 0 := oneCut s h eq 1793 5201 (by decide +kernel)
include s h eq in
private theorem c139 : Cut (present s) (2^1796) 0 := oneCut s h eq 1796 1040 (by decide +kernel)
include s h eq in
private theorem c140 : Cut (present s) (2^1799) 0 := oneCut s h eq 1799 1040 (by decide +kernel)
include s h eq in
private theorem c141 : Cut (present s) (2^1829) 0 := oneCut s h eq 1829 5185 (by decide +kernel)
include s h eq in
private theorem c142 : Cut (present s) (2^1832) 0 := oneCut s h eq 1832 5218 (by decide +kernel)
include s h eq in
private theorem c143 : Cut (present s) (2^1835) 0 := oneCut s h eq 1835 1088 (by decide +kernel)
include s h eq in
private theorem c144 : Cut (present s) (2^1838) 0 := oneCut s h eq 1838 5412 (by decide +kernel)
include s h eq in
private theorem c145 : Cut (present s) (2^2037) 0 := oneCut s h eq 2037 5148 (by decide +kernel)
include s h eq in
private theorem c146 : Cut (present s) (2^2133) 0 := oneCut s h eq 2133 1088 (by decide +kernel)
include s h eq in
private theorem c147 : Cut (present s) (2^2219) 0 := oneCut s h eq 2219 1088 (by decide +kernel)
include s h eq in
private theorem c148 : Cut (present s) (2^2350) 0 := oneCut s h eq 2350 5674 (by decide +kernel)
include s h eq in
private theorem c149 : Cut (present s) (2^2374) 0 := oneCut s h eq 2374 1040 (by decide +kernel)
include s h eq in
private theorem c150 : Cut (present s) (2^2387) 0 := oneCut s h eq 2387 1026 (by decide +kernel)
include s h eq in
private theorem c151 : Cut (present s) (2^807 ||| 2^809) 0 := pairCut s h eq 809 807 17039620 (by decide +kernel)
include s h eq in
private theorem c152 : Cut (present s) (2^790 ||| 2^807) 0 := pairCut s h eq 790 807 17039620 (by decide +kernel)
include s h eq in
private theorem c153 : Cut (present s) (2^802 ||| 2^807) 0 := pairCut s h eq 802 807 151000130 (by decide +kernel)
include s h eq in
private theorem c154 : Cut (present s) (2^807 ||| 2^808) 0 := pairCut s h eq 808 807 17039620 (by decide +kernel)
include s h eq in
private theorem c155 : Cut (present s) (2^807 ||| 2^814) 0 := pairCut s h eq 814 807 17039620 (by decide +kernel)
include s h eq in
private theorem c156 : Cut (present s) (2^807 ||| 2^826) 0 := pairCut s h eq 826 807 151000130 (by decide +kernel)
include s h eq in
private theorem c157 : Cut (present s) (2^807 ||| 2^845 ||| 2^1576) 0 := manyCut s h eq {807,845,1576} {1,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c158 : Cut (present s) (2^826 ||| 2^845) 0 := pairCut s h eq 826 845 201331778 (by decide +kernel)
include s h eq in
private theorem c159 : Cut (present s) (2^844 ||| 2^845) 0 := pairCut s h eq 844 845 1572888 (by decide +kernel)
include s h eq in
private theorem c160 : Cut (present s) (2^490 ||| 2^1642) 0 := pairCut s h eq 1642 490 270274588 (by decide +kernel)
include s h eq in
private theorem c161 : Cut (present s) (2^1557 ||| 2^1582) 0 := pairCut s h eq 1557 1582 33686018 (by decide +kernel)
include s h eq in
private theorem c162 : Cut (present s) (2^1575 ||| 2^1582) 0 := pairCut s h eq 1575 1582 34079240 (by decide +kernel)
include s h eq in
private theorem c163 : Cut (present s) (2^1581 ||| 2^1582) 0 := pairCut s h eq 1581 1582 269422607 (by decide +kernel)
include s h eq in
private theorem c164 : Cut (present s) (2^1582 ||| 2^1593) 0 := pairCut s h eq 1593 1582 33686018 (by decide +kernel)
include s h eq in
private theorem c165 : Cut (present s) (2^807 ||| 2^845 ||| 2^1599) 0 := manyCut s h eq {807,845,1599} {1,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c166 : Cut (present s) (2^1582 ||| 2^1641) 0 := pairCut s h eq 1641 1582 33686018 (by decide +kernel)
include s h eq in
private theorem c167 : Cut (present s) (2^1582 ||| 2^1653) 0 := pairCut s h eq 1653 1582 33686018 (by decide +kernel)
include s h eq in
private theorem c168 : Cut (present s) (2^1557 ||| 2^1594) 0 := pairCut s h eq 1557 1594 33686018 (by decide +kernel)
include s h eq in
private theorem c169 : Cut (present s) (2^1575 ||| 2^1594) 0 := pairCut s h eq 1575 1594 100669522 (by decide +kernel)
include s h eq in
private theorem c170 : Cut (present s) (2^1581 ||| 2^1594) 0 := pairCut s h eq 1581 1594 33686018 (by decide +kernel)
include s h eq in
private theorem c171 : Cut (present s) (2^1593 ||| 2^1594) 0 := pairCut s h eq 1593 1594 271323180 (by decide +kernel)
include s h eq in
private theorem c172 : Cut (present s) (2^1594 ||| 2^1599) 0 := pairCut s h eq 1599 1594 68165136 (by decide +kernel)
include s h eq in
private theorem c173 : Cut (present s) (2^1594 ||| 2^1641) 0 := pairCut s h eq 1641 1594 33686018 (by decide +kernel)
include s h eq in
private theorem c174 : Cut (present s) (2^1594 ||| 2^1653) 0 := pairCut s h eq 1653 1594 33686018 (by decide +kernel)
include s h eq in
private theorem c175 : Cut (present s) (2^595 ||| 2^1642) 0 := pairCut s h eq 1642 595 474093096 (by decide +kernel)
include s h eq in
private theorem c176 : Cut (present s) (2^595 ||| 2^790) 0 := pairCut s h eq 790 595 272109624 (by decide +kernel)
include s h eq in
private theorem c177 : Cut (present s) (2^721 ||| 2^1642) 0 := pairCut s h eq 1642 721 167778452 (by decide +kernel)
include s h eq in
private theorem c178 : Cut (present s) (2^845 ||| 2^1654) 0 := pairCut s h eq 1654 845 304484902 (by decide +kernel)
include s h eq in
private theorem c179 : Cut (present s) (2^1557 ||| 2^1558) 0 := pairCut s h eq 1557 1558 272109624 (by decide +kernel)
include s h eq in
private theorem c180 : Cut (present s) (2^1558 ||| 2^1575) 0 := pairCut s h eq 1575 1558 100674680 (by decide +kernel)
include s h eq in
private theorem c181 : Cut (present s) (2^1558 ||| 2^1581) 0 := pairCut s h eq 1581 1558 33686018 (by decide +kernel)
include s h eq in
private theorem c182 : Cut (present s) (2^1558 ||| 2^1593) 0 := pairCut s h eq 1593 1558 33686018 (by decide +kernel)
include s h eq in
private theorem c183 : Cut (present s) (2^1558 ||| 2^1641) 0 := pairCut s h eq 1641 1558 33686018 (by decide +kernel)
include s h eq in
private theorem c184 : Cut (present s) (2^1558 ||| 2^1653) 0 := pairCut s h eq 1653 1558 33686018 (by decide +kernel)
include s h eq in
private theorem c185 : Cut (present s) (2^917 ||| 2^1582) 0 := pairCut s h eq 1582 917 339219978 (by decide +kernel)
include s h eq in
private theorem c186 : Cut (present s) (2^917 ||| 2^1594) 0 := pairCut s h eq 1594 917 68163876 (by decide +kernel)
include s h eq in
private theorem c187 : Cut (present s) (2^802 ||| 2^917) 0 := pairCut s h eq 802 917 151000130 (by decide +kernel)
include s h eq in
private theorem c188 : Cut (present s) (2^826 ||| 2^917) 0 := pairCut s h eq 826 917 151000130 (by decide +kernel)
include s h eq in
private theorem c189 : Cut (present s) (2^874 ||| 2^917) 0 := pairCut s h eq 874 917 18874656 (by decide +kernel)
include s h eq in
private theorem c190 : Cut (present s) (2^892 ||| 2^917) 0 := pairCut s h eq 892 917 18874656 (by decide +kernel)
include s h eq in
private theorem c191 : Cut (present s) (2^916 ||| 2^917) 0 := pairCut s h eq 916 917 18874656 (by decide +kernel)
include s h eq in
private theorem c192 : Cut (present s) (2^917 ||| 2^922) 0 := pairCut s h eq 922 917 18874656 (by decide +kernel)
include s h eq in
private theorem c193 : Cut (present s) (2^807 ||| 2^997) 0 := pairCut s h eq 997 807 17039620 (by decide +kernel)
include s h eq in
private theorem c194 : Cut (present s) (2^807 ||| 2^1000) 0 := pairCut s h eq 1000 807 17039620 (by decide +kernel)
include s h eq in
private theorem c195 : Cut (present s) (2^917 ||| 2^1033) 0 := pairCut s h eq 1033 917 151000130 (by decide +kernel)
include s h eq in
private theorem c196 : Cut (present s) (2^917 ||| 2^1105) 0 := pairCut s h eq 1105 917 18874656 (by decide +kernel)
include s h eq in
private theorem c197 : Cut (present s) (2^917 ||| 2^1108) 0 := pairCut s h eq 1108 917 18874656 (by decide +kernel)
include s h eq in
private theorem c198 : Cut (present s) (2^691 ||| 2^844) 0 := pairCut s h eq 691 844 275124326 (by decide +kernel)
include s h eq in
private theorem c199 : Cut (present s) (2^807 ||| 2^844 ||| 2^1576) 0 := manyCut s h eq {807,844,1576} {1,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c200 : Cut (present s) (2^844 ||| 2^1654) 0 := pairCut s h eq 1654 844 304484902 (by decide +kernel)
include s h eq in
private theorem c201 : Cut (present s) (2^679 ||| 2^1642) 0 := pairCut s h eq 679 1642 270274588 (by decide +kernel)
include s h eq in
private theorem c202 : Cut (present s) (2^691 ||| 2^1642) 0 := pairCut s h eq 691 1642 338039836 (by decide +kernel)
include s h eq in
private theorem c203 : Cut (present s) (2^843 ||| 2^845) 0 := pairCut s h eq 845 843 1572888 (by decide +kernel)
include s h eq in
private theorem c204 : Cut (present s) (2^691 ||| 2^843) 0 := pairCut s h eq 691 843 275124326 (by decide +kernel)
include s h eq in
private theorem c205 : Cut (present s) (2^809 ||| 2^1576) 0 := pairCut s h eq 1576 809 201333920 (by decide +kernel)
include s h eq in
private theorem c206 : Cut (present s) (2^790 ||| 2^809) 0 := pairCut s h eq 790 809 17039620 (by decide +kernel)
include s h eq in
private theorem c207 : Cut (present s) (2^808 ||| 2^809) 0 := pairCut s h eq 808 809 17039620 (by decide +kernel)
include s h eq in
private theorem c208 : Cut (present s) (2^809 ||| 2^814) 0 := pairCut s h eq 814 809 17039620 (by decide +kernel)
include s h eq in
private theorem c209 : Cut (present s) (2^809 ||| 2^826) 0 := pairCut s h eq 826 809 151000130 (by decide +kernel)
include s h eq in
private theorem c210 : Cut (present s) (2^843 ||| 2^844) 0 := pairCut s h eq 844 843 1572888 (by decide +kernel)
include s h eq in
private theorem c211 : Cut (present s) (2^809 ||| 2^1613) 0 := pairCut s h eq 1613 809 201333028 (by decide +kernel)
include s h eq in
private theorem c212 : Cut (present s) (2^809 ||| 2^843 ||| 2^1599) 0 := manyCut s h eq {809,843,1599} {1,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c213 : Cut (present s) (2^843 ||| 2^1654) 0 := pairCut s h eq 1654 843 304484902 (by decide +kernel)
include s h eq in
private theorem c214 : Cut (present s) (2^1558 ||| 2^1559) 0 := pairCut s h eq 1559 1558 272109624 (by decide +kernel)
include s h eq in
private theorem c215 : Cut (present s) (2^1558 ||| 2^1577) 0 := pairCut s h eq 1577 1558 201337976 (by decide +kernel)
include s h eq in
private theorem c216 : Cut (present s) (2^1558 ||| 2^1583) 0 := pairCut s h eq 1583 1558 33686018 (by decide +kernel)
include s h eq in
private theorem c217 : Cut (present s) (2^1558 ||| 2^1595) 0 := pairCut s h eq 1595 1558 33686018 (by decide +kernel)
include s h eq in
private theorem c218 : Cut (present s) (2^917 ||| 2^1613) 0 := pairCut s h eq 1613 917 201333028 (by decide +kernel)
include s h eq in
private theorem c219 : Cut (present s) (2^1558 ||| 2^1649) 0 := pairCut s h eq 1649 1558 371469432 (by decide +kernel)
include s h eq in
private theorem c220 : Cut (present s) (2^1558 ||| 2^1655) 0 := pairCut s h eq 1655 1558 33686018 (by decide +kernel)
include s h eq in
private theorem c221 : Cut (present s) (2^1571 ||| 2^1599) 0 := pairCut s h eq 1571 1599 167777354 (by decide +kernel)
include s h eq in
private theorem c222 : Cut (present s) (2^1599 ||| 2^1643) 0 := pairCut s h eq 1643 1599 167778324 (by decide +kernel)
include s h eq in
private theorem c223 : Cut (present s) (2^917 ||| 2^1599 ||| 2^1685) 0 := manyCut s h eq {917,1599,1685} {1,3,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c224 : Cut (present s) (2^1558 ||| 2^1691) 0 := pairCut s h eq 1691 1558 33686018 (by decide +kernel)
include s h eq in
private theorem c225 : Cut (present s) (2^1558 ||| 2^1599 ||| 2^1766) 0 := manyCut s h eq {1558,1599,1766} {2} {2} 0 (by decide +kernel)
include s h eq in
private theorem c226 : Cut (present s) (2^1558 ||| 2^1599 ||| 2^1769) 0 := manyCut s h eq {1558,1599,1769} {2} {2} 0 (by decide +kernel)
include s h eq in
private theorem c227 : Cut (present s) (2^1599 ||| 2^1790) 0 := pairCut s h eq 1790 1599 1310740 (by decide +kernel)
include s h eq in
private theorem c228 : Cut (present s) (2^1599 ||| 2^1841) 0 := pairCut s h eq 1841 1599 100668768 (by decide +kernel)
include s h eq in
private theorem c229 : Cut (present s) (2^790 ||| 2^1576) 0 := pairCut s h eq 790 1576 201332034 (by decide +kernel)
include s h eq in
private theorem c230 : Cut (present s) (2^802 ||| 2^1576) 0 := pairCut s h eq 802 1576 201331778 (by decide +kernel)
include s h eq in
private theorem c231 : Cut (present s) (2^808 ||| 2^1576) 0 := pairCut s h eq 808 1576 201333792 (by decide +kernel)
include s h eq in
private theorem c232 : Cut (present s) (2^814 ||| 2^1576) 0 := pairCut s h eq 814 1576 353244482 (by decide +kernel)
include s h eq in
private theorem c233 : Cut (present s) (2^892 ||| 2^1576) 0 := pairCut s h eq 892 1576 338435112 (by decide +kernel)
include s h eq in
private theorem c234 : Cut (present s) (2^997 ||| 2^1576) 0 := pairCut s h eq 997 1576 201332034 (by decide +kernel)
include s h eq in
private theorem c235 : Cut (present s) (2^1000 ||| 2^1576) 0 := pairCut s h eq 1000 1576 201332034 (by decide +kernel)
include s h eq in
private theorem c236 : Cut (present s) (2^1033 ||| 2^1576) 0 := pairCut s h eq 1033 1576 100668482 (by decide +kernel)
include s h eq in
private theorem c237 : Cut (present s) (2^1105 ||| 2^1576) 0 := pairCut s h eq 1105 1576 100668738 (by decide +kernel)
include s h eq in
private theorem c238 : Cut (present s) (2^1108 ||| 2^1576) 0 := pairCut s h eq 1108 1576 100668738 (by decide +kernel)
include s h eq in
private theorem c239 : Cut (present s) (2^915 ||| 2^917) 0 := pairCut s h eq 917 915 18874656 (by decide +kernel)
include s h eq in
private theorem c240 : Cut (present s) (2^802 ||| 2^915) 0 := pairCut s h eq 802 915 151000130 (by decide +kernel)
include s h eq in
private theorem c241 : Cut (present s) (2^915 ||| 2^1582) 0 := pairCut s h eq 1582 915 339219978 (by decide +kernel)
include s h eq in
private theorem c242 : Cut (present s) (2^874 ||| 2^915) 0 := pairCut s h eq 874 915 18874656 (by decide +kernel)
include s h eq in
private theorem c243 : Cut (present s) (2^892 ||| 2^915) 0 := pairCut s h eq 892 915 18874656 (by decide +kernel)
include s h eq in
private theorem c244 : Cut (present s) (2^915 ||| 2^916) 0 := pairCut s h eq 916 915 18874656 (by decide +kernel)
include s h eq in
private theorem c245 : Cut (present s) (2^915 ||| 2^922) 0 := pairCut s h eq 922 915 18874656 (by decide +kernel)
include s h eq in
private theorem c246 : Cut (present s) (2^809 ||| 2^997) 0 := pairCut s h eq 997 809 17039620 (by decide +kernel)
include s h eq in
private theorem c247 : Cut (present s) (2^809 ||| 2^1000) 0 := pairCut s h eq 1000 809 17039620 (by decide +kernel)
include s h eq in
private theorem c248 : Cut (present s) (2^809 ||| 2^1033) 0 := pairCut s h eq 1033 809 151000130 (by decide +kernel)
include s h eq in
private theorem c249 : Cut (present s) (2^915 ||| 2^1105) 0 := pairCut s h eq 1105 915 18874656 (by decide +kernel)
include s h eq in
private theorem c250 : Cut (present s) (2^915 ||| 2^1108) 0 := pairCut s h eq 1108 915 18874656 (by decide +kernel)
include s h eq in
private theorem c251 : Cut (present s) (2^845 ||| 2^1613) 0 := pairCut s h eq 1613 845 1572888 (by decide +kernel)
include s h eq in
private theorem c252 : Cut (present s) (2^915 ||| 2^1599 ||| 2^1685) 0 := manyCut s h eq {915,1599,1685} {1,3,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c253 : Cut (present s) (2^915 ||| 2^1654) 0 := propagate (add 833 (c26 s h eq) (add 803 (c20 s h eq) (add 1034 (c74 s h eq) (add 938 (c52 s h eq) (add 1037 (c77 s h eq) (add 941 (c55 s h eq) (add 2387 (c150 s h eq) (add 848 (c31 s h eq) (add 1013 (c68 s h eq) (add 851 (c34 s h eq) (add 989 (c63 s h eq) (add 893 (c42 s h eq) (add 854 (c37 s h eq) (add 827 (c23 s h eq) (add 1024 (c72 s h eq) (add 898 (c44 s h eq) (add 901 (c45 s h eq) (add 904 (c46 s h eq) (add 1036 (c76 s h eq) (add 1039 (c78 s h eq) (add 1042 (c79 s h eq) (add 1045 (c80 s h eq) (add 919 (c47 s h eq) (add 925 (c48 s h eq) (add 928 (c49 s h eq) (add 1060 (c81 s h eq) (add 937 (c51 s h eq) (add 811 (c21 s h eq) (add 940 (c54 s h eq) (add 2350 (c148 s h eq) (add 943 (c56 s h eq) (add 946 (c57 s h eq) (add 949 (c58 s h eq) (add 1081 (c82 s h eq) (add 1084 (c83 s h eq) (add 832 (c25 s h eq) (add 835 (c27 s h eq) (add 2374 (c149 s h eq) (add 838 (c28 s h eq) (add 970 (c59 s h eq) (add 847 (c30 s h eq) (add 976 (c60 s h eq) (add 850 (c33 s h eq) (add 853 (c36 s h eq) (add 859 (c39 s h eq) (add 988 (c62 s h eq) (add 991 (c64 s h eq) (add 994 (c65 s h eq) (add 1021 (c71 s h eq) (add 880 (c40 s h eq) (add 1012 (c67 s h eq) (add 1015 (c69 s h eq) (add 1018 (c70 s h eq) (add 895 (c43 s h eq) (add 844 (c200 s h eq) (add 845 (c178 s h eq) (add 917 (c239 s h eq) (add 802 (c240 s h eq) (add 874 (c242 s h eq) (add 892 (c243 s h eq) (add 916 (c244 s h eq) (add 922 (c245 s h eq) (add 1105 (c249 s h eq) (add 1108 (c250 s h eq) (add 809 (c3 s h) (add 790 (c206 s h eq) (add 808 (c207 s h eq) (add 814 (c208 s h eq) (add 826 (c209 s h eq) (add 997 (c246 s h eq) (add 1000 (c247 s h eq) (add 1033 (c248 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c254 : Cut (present s) (2^1654) 0 := propagate (add 801 (c19 s h eq) (add 936 (c50 s h eq) (add 1035 (c75 s h eq) (add 939 (c53 s h eq) (add 1032 (c73 s h eq) (add 1011 (c66 s h eq) (add 846 (c29 s h eq) (add 849 (c32 s h eq) (add 987 (c61 s h eq) (add 891 (c41 s h eq) (add 852 (c35 s h eq) (add 855 (c38 s h eq) (add 825 (c22 s h eq) (add 831 (c24 s h eq) (add 833 (c26 s h eq) (add 803 (c20 s h eq) (add 1034 (c74 s h eq) (add 938 (c52 s h eq) (add 1037 (c77 s h eq) (add 941 (c55 s h eq) (add 2387 (c150 s h eq) (add 848 (c31 s h eq) (add 1013 (c68 s h eq) (add 851 (c34 s h eq) (add 989 (c63 s h eq) (add 893 (c42 s h eq) (add 854 (c37 s h eq) (add 827 (c23 s h eq) (add 1024 (c72 s h eq) (add 898 (c44 s h eq) (add 901 (c45 s h eq) (add 904 (c46 s h eq) (add 1036 (c76 s h eq) (add 1039 (c78 s h eq) (add 1042 (c79 s h eq) (add 1045 (c80 s h eq) (add 919 (c47 s h eq) (add 925 (c48 s h eq) (add 928 (c49 s h eq) (add 1060 (c81 s h eq) (add 937 (c51 s h eq) (add 811 (c21 s h eq) (add 940 (c54 s h eq) (add 2350 (c148 s h eq) (add 943 (c56 s h eq) (add 946 (c57 s h eq) (add 949 (c58 s h eq) (add 1081 (c82 s h eq) (add 1084 (c83 s h eq) (add 832 (c25 s h eq) (add 835 (c27 s h eq) (add 2374 (c149 s h eq) (add 838 (c28 s h eq) (add 970 (c59 s h eq) (add 847 (c30 s h eq) (add 976 (c60 s h eq) (add 850 (c33 s h eq) (add 853 (c36 s h eq) (add 859 (c39 s h eq) (add 988 (c62 s h eq) (add 991 (c64 s h eq) (add 994 (c65 s h eq) (add 1021 (c71 s h eq) (add 880 (c40 s h eq) (add 1012 (c67 s h eq) (add 1015 (c69 s h eq) (add 1018 (c70 s h eq) (add 895 (c43 s h eq) (add 845 (c178 s h eq) (add 844 (c200 s h eq) (add 843 (c213 s h eq) (add 915 (c253 s h eq) (add 807 (c1 s h) (add 809 (c151 s h eq) (add 790 (c152 s h eq) (add 802 (c153 s h eq) (add 808 (c154 s h eq) (add 814 (c155 s h eq) (add 826 (c156 s h eq) (add 997 (c193 s h eq) (add 1000 (c194 s h eq) (add 917 (c3 s h) (add 874 (c189 s h eq) (add 892 (c190 s h eq) (add 916 (c191 s h eq) (add 922 (c192 s h eq) (add 1033 (c195 s h eq) (add 1105 (c196 s h eq) (add 1108 (c197 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c255 : Cut (present s) (2^807 ||| 2^917) (2^1108 ||| 2^1105 ||| 2^1033 ||| 2^1000 ||| 2^997 ||| 2^922 ||| 2^844) := propagate (add 1024 (c72 s h eq) (add 898 (c44 s h eq) (add 901 (c45 s h eq) (add 904 (c46 s h eq) (add 1036 (c76 s h eq) (add 1039 (c78 s h eq) (add 1042 (c79 s h eq) (add 1045 (c80 s h eq) (add 919 (c47 s h eq) (add 925 (c48 s h eq) (add 928 (c49 s h eq) (add 1060 (c81 s h eq) (add 937 (c51 s h eq) (add 811 (c21 s h eq) (add 940 (c54 s h eq) (add 2350 (c148 s h eq) (add 943 (c56 s h eq) (add 946 (c57 s h eq) (add 949 (c58 s h eq) (add 1081 (c82 s h eq) (add 1084 (c83 s h eq) (add 832 (c25 s h eq) (add 835 (c27 s h eq) (add 2374 (c149 s h eq) (add 838 (c28 s h eq) (add 970 (c59 s h eq) (add 847 (c30 s h eq) (add 976 (c60 s h eq) (add 850 (c33 s h eq) (add 853 (c36 s h eq) (add 859 (c39 s h eq) (add 988 (c62 s h eq) (add 991 (c64 s h eq) (add 994 (c65 s h eq) (add 1021 (c71 s h eq) (add 880 (c40 s h eq) (add 1012 (c67 s h eq) (add 1015 (c69 s h eq) (add 1018 (c70 s h eq) (add 895 (c43 s h eq) (add 916 (c191 s h eq) (add 892 (c190 s h eq) (add 874 (c189 s h eq) (add 826 (c188 s h eq) (add 802 (c187 s h eq) (add 790 (c152 s h eq) (add 808 (c154 s h eq) (add 814 (c155 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c256 : Cut (present s) (2^790 ||| 2^917) (2^1558 ||| 2^691) := propagate (add 1570 (c85 s h eq) (add 1579 (c87 s h eq) (add 2350 (c148 s h eq) (add 1654 (c254 s h eq) (add 1600 (c89 s h eq) (add 1603 (c92 s h eq) (add 1606 (c95 s h eq) (add 2374 (c149 s h eq) (add 1738 (c119 s h eq) (add 1744 (c122 s h eq) (add 1747 (c125 s h eq) (add 1750 (c128 s h eq) (add 1651 (c104 s h eq) (add 1648 (c102 s h eq) (add 676 (c13 s h eq) (add 682 (c14 s h eq) (add 586 (c10 s h eq) (add 685 (c15 s h eq) (add 727 (c18 s h eq) (add 703 (c17 s h eq) (add 499 (c7 s h eq) (add 697 (c16 s h eq) (add 631 (c12 s h eq) (add 535 (c9 s h eq) (add 607 (c11 s h eq) (add 511 (c8 s h eq) (add 1594 (c186 s h eq) (add 1582 (c185 s h eq) (add 595 (c176 s h eq) (add 1576 (c229 s h eq) (add 1642 (c5 s h) (add 490 (c160 s h eq) (add 721 (c177 s h eq) (add 679 (c201 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c257 : Cut (present s) (2^1642) (2^691) := propagate (add 676 (c13 s h eq) (add 682 (c14 s h eq) (add 586 (c10 s h eq) (add 685 (c15 s h eq) (add 727 (c18 s h eq) (add 703 (c17 s h eq) (add 499 (c7 s h eq) (add 697 (c16 s h eq) (add 631 (c12 s h eq) (add 535 (c9 s h eq) (add 607 (c11 s h eq) (add 511 (c8 s h eq) (add 490 (c160 s h eq) (add 595 (c175 s h eq) (add 721 (c177 s h eq) (add 679 (c201 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c258 : Cut (present s) (2^917) (2^1558 ||| 2^1108 ||| 2^1105 ||| 2^1033 ||| 2^1000 ||| 2^997 ||| 2^922 ||| 2^844) := propagate (add 801 (c19 s h eq) (add 936 (c50 s h eq) (add 1035 (c75 s h eq) (add 939 (c53 s h eq) (add 1032 (c73 s h eq) (add 1011 (c66 s h eq) (add 846 (c29 s h eq) (add 849 (c32 s h eq) (add 987 (c61 s h eq) (add 891 (c41 s h eq) (add 852 (c35 s h eq) (add 855 (c38 s h eq) (add 825 (c22 s h eq) (add 831 (c24 s h eq) (add 1570 (c85 s h eq) (add 1579 (c87 s h eq) (add 1654 (c254 s h eq) (add 1600 (c89 s h eq) (add 1603 (c92 s h eq) (add 1606 (c95 s h eq) (add 1738 (c119 s h eq) (add 1744 (c122 s h eq) (add 1747 (c125 s h eq) (add 1750 (c128 s h eq) (add 1651 (c104 s h eq) (add 1648 (c102 s h eq) (add 1024 (c72 s h eq) (add 898 (c44 s h eq) (add 901 (c45 s h eq) (add 904 (c46 s h eq) (add 1036 (c76 s h eq) (add 1039 (c78 s h eq) (add 1042 (c79 s h eq) (add 1045 (c80 s h eq) (add 919 (c47 s h eq) (add 925 (c48 s h eq) (add 928 (c49 s h eq) (add 1060 (c81 s h eq) (add 937 (c51 s h eq) (add 811 (c21 s h eq) (add 940 (c54 s h eq) (add 2350 (c148 s h eq) (add 943 (c56 s h eq) (add 946 (c57 s h eq) (add 949 (c58 s h eq) (add 1081 (c82 s h eq) (add 1084 (c83 s h eq) (add 832 (c25 s h eq) (add 835 (c27 s h eq) (add 2374 (c149 s h eq) (add 838 (c28 s h eq) (add 970 (c59 s h eq) (add 847 (c30 s h eq) (add 976 (c60 s h eq) (add 850 (c33 s h eq) (add 853 (c36 s h eq) (add 859 (c39 s h eq) (add 988 (c62 s h eq) (add 991 (c64 s h eq) (add 994 (c65 s h eq) (add 1021 (c71 s h eq) (add 880 (c40 s h eq) (add 1012 (c67 s h eq) (add 1015 (c69 s h eq) (add 1018 (c70 s h eq) (add 895 (c43 s h eq) (add 915 (c239 s h eq) (add 916 (c191 s h eq) (add 892 (c190 s h eq) (add 874 (c189 s h eq) (add 826 (c188 s h eq) (add 802 (c187 s h eq) (add 1594 (c186 s h eq) (add 1582 (c185 s h eq) (add 807 (c255 s h eq) (add 843 (c1 s h) (add 691 (c204 s h eq) (add 790 (c256 s h eq) (add 1642 (c257 s h eq) (add 1576 (c5 s h) (add 808 (c231 s h eq) (add 814 (c232 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c259 : Cut (present s) (2^917) (2^1558 ||| 2^1108 ||| 2^1105 ||| 2^1033 ||| 2^1000 ||| 2^997 ||| 2^922) := propagate (add 801 (c19 s h eq) (add 936 (c50 s h eq) (add 1035 (c75 s h eq) (add 939 (c53 s h eq) (add 1032 (c73 s h eq) (add 1011 (c66 s h eq) (add 846 (c29 s h eq) (add 849 (c32 s h eq) (add 987 (c61 s h eq) (add 891 (c41 s h eq) (add 852 (c35 s h eq) (add 855 (c38 s h eq) (add 825 (c22 s h eq) (add 831 (c24 s h eq) (add 1570 (c85 s h eq) (add 1579 (c87 s h eq) (add 2350 (c148 s h eq) (add 1654 (c254 s h eq) (add 1600 (c89 s h eq) (add 1603 (c92 s h eq) (add 1606 (c95 s h eq) (add 2374 (c149 s h eq) (add 1738 (c119 s h eq) (add 1744 (c122 s h eq) (add 1747 (c125 s h eq) (add 1750 (c128 s h eq) (add 1651 (c104 s h eq) (add 1648 (c102 s h eq) (add 1582 (c185 s h eq) (add 1594 (c186 s h eq) (add 915 (c239 s h eq) (add 844 (c258 s h eq) (add 691 (c198 s h eq) (add 843 (c210 s h eq) (add 1642 (c257 s h eq) (add 807 (c1 s h) (add 1576 (c5 s h) (add 0 (c199 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c260 : Cut (present s) (2^1576) (2^1108 ||| 2^1105 ||| 2^1033 ||| 2^1000 ||| 2^997 ||| 2^922 ||| 2^917 ||| 2^843) := propagate (add 833 (c26 s h eq) (add 803 (c20 s h eq) (add 1034 (c74 s h eq) (add 938 (c52 s h eq) (add 1037 (c77 s h eq) (add 941 (c55 s h eq) (add 2387 (c150 s h eq) (add 848 (c31 s h eq) (add 1013 (c68 s h eq) (add 851 (c34 s h eq) (add 989 (c63 s h eq) (add 893 (c42 s h eq) (add 854 (c37 s h eq) (add 827 (c23 s h eq) (add 801 (c19 s h eq) (add 936 (c50 s h eq) (add 1035 (c75 s h eq) (add 939 (c53 s h eq) (add 1032 (c73 s h eq) (add 1011 (c66 s h eq) (add 846 (c29 s h eq) (add 849 (c32 s h eq) (add 987 (c61 s h eq) (add 891 (c41 s h eq) (add 852 (c35 s h eq) (add 855 (c38 s h eq) (add 825 (c22 s h eq) (add 831 (c24 s h eq) (add 1024 (c72 s h eq) (add 898 (c44 s h eq) (add 901 (c45 s h eq) (add 904 (c46 s h eq) (add 1036 (c76 s h eq) (add 1039 (c78 s h eq) (add 1042 (c79 s h eq) (add 1045 (c80 s h eq) (add 919 (c47 s h eq) (add 925 (c48 s h eq) (add 928 (c49 s h eq) (add 1060 (c81 s h eq) (add 937 (c51 s h eq) (add 811 (c21 s h eq) (add 940 (c54 s h eq) (add 2350 (c148 s h eq) (add 943 (c56 s h eq) (add 946 (c57 s h eq) (add 949 (c58 s h eq) (add 1081 (c82 s h eq) (add 1084 (c83 s h eq) (add 832 (c25 s h eq) (add 835 (c27 s h eq) (add 2374 (c149 s h eq) (add 838 (c28 s h eq) (add 970 (c59 s h eq) (add 847 (c30 s h eq) (add 976 (c60 s h eq) (add 850 (c33 s h eq) (add 853 (c36 s h eq) (add 859 (c39 s h eq) (add 988 (c62 s h eq) (add 991 (c64 s h eq) (add 994 (c65 s h eq) (add 1021 (c71 s h eq) (add 880 (c40 s h eq) (add 1012 (c67 s h eq) (add 1015 (c69 s h eq) (add 1018 (c70 s h eq) (add 895 (c43 s h eq) (add 809 (c205 s h eq) (add 790 (c229 s h eq) (add 802 (c230 s h eq) (add 808 (c231 s h eq) (add 814 (c232 s h eq) (add 892 (c233 s h eq) (add 845 (c3 s h) (add 826 (c158 s h eq) (add 844 (c159 s h eq) (add 807 (c157 s h eq) (add 915 (c1 s h) (add 874 (c242 s h eq) (add 916 (c244 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c261 : Cut (present s) (2^1582) (2^1599) := propagate (add 1569 (c84 s h eq) (add 1578 (c86 s h eq) (add 1602 (c91 s h eq) (add 1605 (c94 s h eq) (add 1737 (c118 s h eq) (add 1743 (c121 s h eq) (add 1746 (c124 s h eq) (add 2133 (c146 s h eq) (add 1749 (c127 s h eq) (add 2037 (c145 s h eq) (add 1647 (c101 s h eq) (add 1650 (c103 s h eq) (add 1557 (c161 s h eq) (add 1575 (c162 s h eq) (add 1581 (c163 s h eq) (add 1593 (c164 s h eq) (add 1641 (c166 s h eq) (add 1653 (c167 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c262 : Cut (present s) (2^1594) (2^1599) := propagate (add 1569 (c84 s h eq) (add 1578 (c86 s h eq) (add 1602 (c91 s h eq) (add 1605 (c94 s h eq) (add 1737 (c118 s h eq) (add 1743 (c121 s h eq) (add 1746 (c124 s h eq) (add 2133 (c146 s h eq) (add 1749 (c127 s h eq) (add 2037 (c145 s h eq) (add 1647 (c101 s h eq) (add 1650 (c103 s h eq) (add 1557 (c168 s h eq) (add 1575 (c169 s h eq) (add 1581 (c170 s h eq) (add 1593 (c171 s h eq) (add 1641 (c173 s h eq) (add 1653 (c174 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c263 : Cut (present s) (2^1642) 0 := propagate (add 691 (c202 s h eq) (add 0 (c257 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c264 : Cut (present s) (2^1576) (2^1558 ||| 2^1108 ||| 2^1105 ||| 2^1033 ||| 2^1000 ||| 2^997 ||| 2^922) := propagate (add 833 (c26 s h eq) (add 803 (c20 s h eq) (add 1034 (c74 s h eq) (add 938 (c52 s h eq) (add 1037 (c77 s h eq) (add 941 (c55 s h eq) (add 2387 (c150 s h eq) (add 848 (c31 s h eq) (add 1013 (c68 s h eq) (add 851 (c34 s h eq) (add 989 (c63 s h eq) (add 893 (c42 s h eq) (add 854 (c37 s h eq) (add 827 (c23 s h eq) (add 809 (c205 s h eq) (add 917 (c259 s h eq) (add 843 (c260 s h eq) (add 845 (c3 s h) (add 0 (c203 s h eq) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c265 : Cut (present s) (2^922 ||| 2^1576) 0 := propagate (add 833 (c26 s h eq) (add 803 (c20 s h eq) (add 1034 (c74 s h eq) (add 938 (c52 s h eq) (add 1037 (c77 s h eq) (add 941 (c55 s h eq) (add 2387 (c150 s h eq) (add 848 (c31 s h eq) (add 1013 (c68 s h eq) (add 851 (c34 s h eq) (add 989 (c63 s h eq) (add 893 (c42 s h eq) (add 854 (c37 s h eq) (add 827 (c23 s h eq) (add 801 (c19 s h eq) (add 936 (c50 s h eq) (add 1035 (c75 s h eq) (add 939 (c53 s h eq) (add 1032 (c73 s h eq) (add 1011 (c66 s h eq) (add 846 (c29 s h eq) (add 849 (c32 s h eq) (add 987 (c61 s h eq) (add 891 (c41 s h eq) (add 852 (c35 s h eq) (add 855 (c38 s h eq) (add 825 (c22 s h eq) (add 831 (c24 s h eq) (add 809 (c205 s h eq) (add 917 (c192 s h eq) (add 915 (c245 s h eq) (add 845 (c3 s h) (add 843 (c203 s h eq) (add 807 (c157 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c266 : Cut (present s) 0 (2^1594 ||| 2^1582 ||| 2^1558) := propagate (add 1642 (c263 s h eq) (add 1648 (c102 s h eq) (add 1651 (c104 s h eq) (add 1750 (c128 s h eq) (add 1747 (c125 s h eq) (add 1744 (c122 s h eq) (add 1738 (c119 s h eq) (add 2374 (c149 s h eq) (add 1606 (c95 s h eq) (add 1603 (c92 s h eq) (add 1600 (c89 s h eq) (add 1654 (c254 s h eq) (add 2350 (c148 s h eq) (add 1579 (c87 s h eq) (add 1570 (c85 s h eq) (add 1576 (c5 s h) (add 922 (c265 s h eq) (add 997 (c234 s h eq) (add 1000 (c235 s h eq) (add 1033 (c236 s h eq) (add 1105 (c237 s h eq) (add 1108 (c238 s h eq) (add 0 (c264 s h eq) (nil (present s))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c267 : Cut (present s) 0 (2^1599) := propagate (add 1569 (c84 s h eq) (add 1578 (c86 s h eq) (add 1602 (c91 s h eq) (add 1605 (c94 s h eq) (add 1737 (c118 s h eq) (add 1743 (c121 s h eq) (add 1746 (c124 s h eq) (add 2133 (c146 s h eq) (add 1749 (c127 s h eq) (add 2037 (c145 s h eq) (add 1647 (c101 s h eq) (add 1650 (c103 s h eq) (add 1582 (c261 s h eq) (add 1594 (c262 s h eq) (add 1558 (c266 s h eq) (add 1557 (c179 s h eq) (add 1575 (c180 s h eq) (add 1581 (c181 s h eq) (add 1593 (c182 s h eq) (add 1641 (c183 s h eq) (add 1653 (c184 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c268 : Cut (present s) (2^1594) 0 := propagate (add 1599 (c267 s h eq) (add 0 (c172 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c269 : Cut (present s) (2^1571) 0 := propagate (add 1599 (c267 s h eq) (add 0 (c221 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c270 : Cut (present s) (2^1643) 0 := propagate (add 1599 (c267 s h eq) (add 0 (c222 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c271 : Cut (present s) (2^1790) 0 := propagate (add 1599 (c267 s h eq) (add 0 (c227 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c272 : Cut (present s) (2^1841) 0 := propagate (add 1599 (c267 s h eq) (add 0 (c228 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c273 : Cut (present s) (2^917 ||| 2^1558) 0 := propagate (add 1599 (c267 s h eq) (add 1664 (c107 s h eq) (add 1793 (c138 s h eq) (add 1667 (c108 s h eq) (add 1796 (c139 s h eq) (add 1670 (c109 s h eq) (add 1799 (c140 s h eq) (add 1673 (c110 s h eq) (add 1676 (c111 s h eq) (add 1679 (c112 s h eq) (add 1571 (c269 s h eq) (add 1688 (c113 s h eq) (add 1694 (c114 s h eq) (add 1697 (c115 s h eq) (add 1700 (c116 s h eq) (add 1829 (c141 s h eq) (add 1703 (c117 s h eq) (add 1832 (c142 s h eq) (add 2219 (c147 s h eq) (add 1835 (c143 s h eq) (add 1580 (c88 s h eq) (add 1838 (c144 s h eq) (add 1841 (c272 s h eq) (add 1643 (c270 s h eq) (add 1601 (c90 s h eq) (add 1604 (c93 s h eq) (add 1607 (c96 s h eq) (add 1739 (c120 s h eq) (add 1616 (c97 s h eq) (add 1745 (c123 s h eq) (add 2387 (c150 s h eq) (add 1619 (c98 s h eq) (add 1748 (c126 s h eq) (add 1622 (c99 s h eq) (add 1751 (c129 s h eq) (add 1628 (c100 s h eq) (add 1757 (c130 s h eq) (add 1760 (c131 s h eq) (add 1763 (c132 s h eq) (add 1772 (c133 s h eq) (add 1775 (c134 s h eq) (add 1790 (c271 s h eq) (add 1652 (c105 s h eq) (add 1781 (c135 s h eq) (add 1787 (c137 s h eq) (add 1784 (c136 s h eq) (add 1661 (c106 s h eq) (add 1769 (c226 s h eq) (add 1766 (c225 s h eq) (add 1691 (c224 s h eq) (add 1655 (c220 s h eq) (add 1649 (c219 s h eq) (add 1595 (c217 s h eq) (add 1583 (c216 s h eq) (add 1577 (c215 s h eq) (add 1559 (c214 s h eq) (add 1613 (c218 s h eq) (add 1685 (c223 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c274 : Cut (present s) (2^809 ||| 2^1558) 0 := propagate (add 801 (c19 s h eq) (add 936 (c50 s h eq) (add 1035 (c75 s h eq) (add 939 (c53 s h eq) (add 1032 (c73 s h eq) (add 1011 (c66 s h eq) (add 846 (c29 s h eq) (add 849 (c32 s h eq) (add 987 (c61 s h eq) (add 891 (c41 s h eq) (add 852 (c35 s h eq) (add 855 (c38 s h eq) (add 825 (c22 s h eq) (add 831 (c24 s h eq) (add 1664 (c107 s h eq) (add 1793 (c138 s h eq) (add 1667 (c108 s h eq) (add 1796 (c139 s h eq) (add 1670 (c109 s h eq) (add 1799 (c140 s h eq) (add 1673 (c110 s h eq) (add 1676 (c111 s h eq) (add 1679 (c112 s h eq) (add 1571 (c269 s h eq) (add 1688 (c113 s h eq) (add 1694 (c114 s h eq) (add 1697 (c115 s h eq) (add 1700 (c116 s h eq) (add 1829 (c141 s h eq) (add 1703 (c117 s h eq) (add 1832 (c142 s h eq) (add 2219 (c147 s h eq) (add 1835 (c143 s h eq) (add 1580 (c88 s h eq) (add 1838 (c144 s h eq) (add 1841 (c272 s h eq) (add 1643 (c270 s h eq) (add 1601 (c90 s h eq) (add 1604 (c93 s h eq) (add 1607 (c96 s h eq) (add 1739 (c120 s h eq) (add 1616 (c97 s h eq) (add 1745 (c123 s h eq) (add 2387 (c150 s h eq) (add 1619 (c98 s h eq) (add 1748 (c126 s h eq) (add 1622 (c99 s h eq) (add 1751 (c129 s h eq) (add 1628 (c100 s h eq) (add 1757 (c130 s h eq) (add 1760 (c131 s h eq) (add 1763 (c132 s h eq) (add 1772 (c133 s h eq) (add 1775 (c134 s h eq) (add 1790 (c271 s h eq) (add 1652 (c105 s h eq) (add 1781 (c135 s h eq) (add 1787 (c137 s h eq) (add 1784 (c136 s h eq) (add 1661 (c106 s h eq) (add 1599 (c267 s h eq) (add 1769 (c226 s h eq) (add 1766 (c225 s h eq) (add 1691 (c224 s h eq) (add 1655 (c220 s h eq) (add 1649 (c219 s h eq) (add 1595 (c217 s h eq) (add 1583 (c216 s h eq) (add 1577 (c215 s h eq) (add 1559 (c214 s h eq) (add 807 (c151 s h eq) (add 1613 (c211 s h eq) (add 843 (c212 s h eq) (add 915 (c1 s h) (add 1685 (c6 s h) (add 0 (c252 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c275 : Cut (present s) (2^1558) 0 := propagate (add 833 (c26 s h eq) (add 803 (c20 s h eq) (add 1034 (c74 s h eq) (add 938 (c52 s h eq) (add 1037 (c77 s h eq) (add 941 (c55 s h eq) (add 848 (c31 s h eq) (add 1013 (c68 s h eq) (add 851 (c34 s h eq) (add 989 (c63 s h eq) (add 893 (c42 s h eq) (add 854 (c37 s h eq) (add 827 (c23 s h eq) (add 1664 (c107 s h eq) (add 1793 (c138 s h eq) (add 1667 (c108 s h eq) (add 1796 (c139 s h eq) (add 1670 (c109 s h eq) (add 1799 (c140 s h eq) (add 1673 (c110 s h eq) (add 1676 (c111 s h eq) (add 1679 (c112 s h eq) (add 1571 (c269 s h eq) (add 1688 (c113 s h eq) (add 1694 (c114 s h eq) (add 1697 (c115 s h eq) (add 1700 (c116 s h eq) (add 1829 (c141 s h eq) (add 1703 (c117 s h eq) (add 1832 (c142 s h eq) (add 2219 (c147 s h eq) (add 1835 (c143 s h eq) (add 1580 (c88 s h eq) (add 1838 (c144 s h eq) (add 1841 (c272 s h eq) (add 1643 (c270 s h eq) (add 1601 (c90 s h eq) (add 1604 (c93 s h eq) (add 1607 (c96 s h eq) (add 1739 (c120 s h eq) (add 1616 (c97 s h eq) (add 1745 (c123 s h eq) (add 2387 (c150 s h eq) (add 1619 (c98 s h eq) (add 1748 (c126 s h eq) (add 1622 (c99 s h eq) (add 1751 (c129 s h eq) (add 1628 (c100 s h eq) (add 1757 (c130 s h eq) (add 1760 (c131 s h eq) (add 1763 (c132 s h eq) (add 1772 (c133 s h eq) (add 1775 (c134 s h eq) (add 1790 (c271 s h eq) (add 1652 (c105 s h eq) (add 1781 (c135 s h eq) (add 1787 (c137 s h eq) (add 1784 (c136 s h eq) (add 1661 (c106 s h eq) (add 801 (c19 s h eq) (add 936 (c50 s h eq) (add 1035 (c75 s h eq) (add 939 (c53 s h eq) (add 1032 (c73 s h eq) (add 1011 (c66 s h eq) (add 846 (c29 s h eq) (add 849 (c32 s h eq) (add 987 (c61 s h eq) (add 891 (c41 s h eq) (add 852 (c35 s h eq) (add 855 (c38 s h eq) (add 825 (c22 s h eq) (add 831 (c24 s h eq) (add 1599 (c267 s h eq) (add 1559 (c214 s h eq) (add 1577 (c215 s h eq) (add 1583 (c216 s h eq) (add 1595 (c217 s h eq) (add 1649 (c219 s h eq) (add 1655 (c220 s h eq) (add 1691 (c224 s h eq) (add 1766 (c225 s h eq) (add 1769 (c226 s h eq) (add 917 (c273 s h eq) (add 809 (c274 s h eq) (add 845 (c3 s h) (add 843 (c203 s h eq) (add 1613 (c251 s h eq) (add 807 (c165 s h eq) (add 1685 (c6 s h) (add 915 (c1 s h) (add 0 (c252 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c276 : Cut (present s) 0 (2^1582) := propagate (add 1558 (c275 s h eq) (add 1594 (c268 s h eq) (add 0 (c266 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c277 : Cut (present s) (2^917) 0 := propagate (add 1582 (c276 s h eq) (add 0 (c185 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c278 : Cut (present s) (2^915) 0 := propagate (add 1582 (c276 s h eq) (add 0 (c241 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c279 : Cut (present s) (2^845) 0 := propagate (add 1599 (c267 s h eq) (add 801 (c19 s h eq) (add 915 (c278 s h eq) (add 936 (c50 s h eq) (add 1035 (c75 s h eq) (add 939 (c53 s h eq) (add 1032 (c73 s h eq) (add 1011 (c66 s h eq) (add 846 (c29 s h eq) (add 849 (c32 s h eq) (add 987 (c61 s h eq) (add 891 (c41 s h eq) (add 852 (c35 s h eq) (add 855 (c38 s h eq) (add 825 (c22 s h eq) (add 831 (c24 s h eq) (add 843 (c203 s h eq) (add 807 (c165 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c280 : Cut (present s) 0 (2^809) := propagate (add 845 (c279 s h eq) (add 827 (c23 s h eq) (add 854 (c37 s h eq) (add 893 (c42 s h eq) (add 989 (c63 s h eq) (add 851 (c34 s h eq) (add 1013 (c68 s h eq) (add 848 (c31 s h eq) (add 2387 (c150 s h eq) (add 941 (c55 s h eq) (add 1037 (c77 s h eq) (add 938 (c52 s h eq) (add 917 (c277 s h eq) (add 1034 (c74 s h eq) (add 803 (c20 s h eq) (add 833 (c26 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c281 : Cut (present s) (2^807) 0 := propagate (add 809 (c280 s h eq) (add 0 (c151 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c282 : Cut (present s) (2^843) 0 := propagate (add 809 (c280 s h eq) (add 1599 (c267 s h eq) (add 0 (c212 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c283 : Cut (present s) 0 0 := propagate (add 807 (c281 s h eq) (add 843 (c282 s h eq) (add 831 (c24 s h eq) (add 825 (c22 s h eq) (add 855 (c38 s h eq) (add 852 (c35 s h eq) (add 891 (c41 s h eq) (add 987 (c61 s h eq) (add 849 (c32 s h eq) (add 846 (c29 s h eq) (add 1011 (c66 s h eq) (add 1032 (c73 s h eq) (add 939 (c53 s h eq) (add 1035 (c75 s h eq) (add 936 (c50 s h eq) (add 915 (c278 s h eq) (add 801 (c19 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
theorem close : False := c283 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch16x12
