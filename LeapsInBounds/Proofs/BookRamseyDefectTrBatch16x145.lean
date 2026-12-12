module
public import LeapsInBounds.Proofs.BookRamseyDefectTrColorCut
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch16x145
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {r d : Mat} (s : Layout r 16) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 8724809794)
include s h in
private theorem c0 : Cut (present s) 0 1250203617672019413610114405778813575472092973104240490625590747325985250727537275963593923215047812246670118476965024716140684805237838076028669815917163575638374400770182510015894834799537728504060428156524849419245443948460052065395123483092066043163984311433412845866417308807326398258894664199892629438129859477167805294666327646886794083260361892982795828682930035594389469658919859866616361842200235576289770517867087170122096071303703395484499578182278824084129022572400242380411389376855793000801768261273548479814716899312694936592844075136302920303732367814540092785610400309842411021028443604034813688128065684260545841154301624320 := fullCut s h 0 0 (by decide +kernel)
include s h in
private theorem c1 : Cut (present s) 0 717034836952319666039132091215141995076690108945306100071343455635851062694638724671577535503316021108543088016841555137094662300747793033950714655898073524790770272328645408620237569444366507905045242273444584021295104 := fullCut s h 0 1 (by decide +kernel)
include s h in
private theorem c2 : Cut (present s) 0 96729819723476515886523916139717049470947566900554614384084334443139583041737782026397767240868776468987806189584153344559104972472992346394752671110284544606008849276169758762755430415669017068131250013816842460527558615906571481815357969813899590429820363826148769151833633384012723702692771513178143891845638444337972504520293250314162860505801452348415893318646087162634989755971564971598344915432040423270022310424388400415197131035356483650707389252587721372228376951213363439682339180565085807437530594016393976864455524522646309810552085215154529056025013771794713394607845475239809558579465074652887924140855383803459921041324010186542282341132943603898777600 := fullCut s h 0 2 (by decide +kernel)
include s h in
private theorem c3 : Cut (present s) 0 414188520216775168309491905660739864590685897797809833465894191310109988697490352891083259581876271648067823561717389175222022953285695406172224485861685155349042264829958214612416911311549827557606311776820198452999866759794100253069991793343809756325678244323025860363972243364371125269508909540160507570290688 := fullCut s h 1 0 (by decide +kernel)
include s h in
private theorem c4 : Cut (present s) 0 4417837447841865900066689543189578896986287084293146542598139064537288903714291130234725768672139304101941206953318266262391852701848091232306005724741015368345667770284902425217887446737044835351136985018733322472908570368728067551722810828752336802977773745210430552627279555242953734109523152039608822850241743327335377202899426688842429362579169061561420190821199386923097855059482462141035011045003059761472774126983452781768744061794629380515044116463007725518345765859125746876817557279934372436864289212492565632537986508839627106605258699287914745165392681944318280089625157589914066061198720156176223336953059897286877150832768740451211506004910096331935372540883605405668384469931035028763822201067536384 := fullCut s h 1 1 (by decide +kernel)
include s h in
private theorem c5 : Cut (present s) 0 36190922215573502700294640393785302323870007260453286720713173161241584635080439540705277124281672522872485721996480827114805821902475082684387778024737121207891462230771449675090999434186586687446601952295666805509522406691029552759656404929014757195769445958654498393364520596650396303399271276355224999759797193129099622012927639201620249097509141985131499060691423613973555408092150352764128080750953625399226456563702453001676195070645582198208731277110919239797937517678759111698025169118504900212143683703050965002133307796401709713173821238331910590156665015142499855272225852169499572445077745218920040497943290999789480765683580984896029868235307974644619515343204158541626970759426314518099820405327719825408 := fullCut s h 1 2 (by decide +kernel)
include s h in
private theorem c6 : Cut (present s) 0 1250203617672019413610114405778813575472092973104240490625590747325985250727537275963593923215047812246670118476965060915280388261748694929689200156526359977280957380071886994929449573743180691978661162777995139410383209844289880256406292796638917384648847132773902205811731680005285146188138424231256129228530425234974988417959786301266734886710745890311458256999804336475325237421597171872201325125100908967119920905590389127263879876678647454304230639309839797726824223350733179927642900742166495532989520612367102565927394746126846255479231442802865181830256483090522360301712434108565460683022623736078433254907042002319255639317314273280 := fullCut s h 2 0 (by decide +kernel)
include s h in
private theorem c7 : Cut (present s) 0 4417837447841865900066689543189578896986287084293146542598139064537288903714291130234725768672139304101941206953318266262391852701848091232306005724741015368345667770284902425217887446737117233630543898040447029793969251587120870836888769432161306630087251632496357501828748798183533716385054943699265204872580370421038060172625069369821149253207911457478916049308719449650097435856702077758571618221895759816286134843762998647120279196346757307556909988244846200427836307480981079078556675248936451864344322378025330851056463104671115117038976082386615840350979058966941471550187485672804274856594171559717377385951195109522835032427021334745245985691039456911321522512335445807034963731504656657600663969951907840 := fullCut s h 2 1 (by decide +kernel)
include s h eq in
private theorem c8 : Cut (present s) (2^405) 0 := oneCut s h eq 405 5123 (by decide +kernel)
include s h eq in
private theorem c9 : Cut (present s) (2^417) 0 := oneCut s h eq 417 5123 (by decide +kernel)
include s h eq in
private theorem c10 : Cut (present s) (2^426) 0 := oneCut s h eq 426 5132 (by decide +kernel)
include s h eq in
private theorem c11 : Cut (present s) (2^441) 0 := oneCut s h eq 441 5123 (by decide +kernel)
include s h eq in
private theorem c12 : Cut (present s) (2^489) 0 := oneCut s h eq 489 5123 (by decide +kernel)
include s h eq in
private theorem c13 : Cut (present s) (2^490) 0 := oneCut s h eq 490 5123 (by decide +kernel)
include s h eq in
private theorem c14 : Cut (present s) (2^491) 0 := oneCut s h eq 491 5123 (by decide +kernel)
include s h eq in
private theorem c15 : Cut (present s) (2^495) 0 := oneCut s h eq 495 5284 (by decide +kernel)
include s h eq in
private theorem c16 : Cut (present s) (2^498) 0 := oneCut s h eq 498 5172 (by decide +kernel)
include s h eq in
private theorem c17 : Cut (present s) (2^499) 0 := oneCut s h eq 499 5172 (by decide +kernel)
include s h eq in
private theorem c18 : Cut (present s) (2^500) 0 := oneCut s h eq 500 5172 (by decide +kernel)
include s h eq in
private theorem c19 : Cut (present s) (2^516) 0 := oneCut s h eq 516 4268 (by decide +kernel)
include s h eq in
private theorem c20 : Cut (present s) (2^522) 0 := oneCut s h eq 522 4268 (by decide +kernel)
include s h eq in
private theorem c21 : Cut (present s) (2^534) 0 := oneCut s h eq 534 1040 (by decide +kernel)
include s h eq in
private theorem c22 : Cut (present s) (2^535) 0 := oneCut s h eq 535 1040 (by decide +kernel)
include s h eq in
private theorem c23 : Cut (present s) (2^536) 0 := oneCut s h eq 536 1040 (by decide +kernel)
include s h eq in
private theorem c24 : Cut (present s) (2^537) 0 := oneCut s h eq 537 5123 (by decide +kernel)
include s h eq in
private theorem c25 : Cut (present s) (2^540) 0 := oneCut s h eq 540 5156 (by decide +kernel)
include s h eq in
private theorem c26 : Cut (present s) (2^546) 0 := oneCut s h eq 546 4150 (by decide +kernel)
include s h eq in
private theorem c27 : Cut (present s) (2^552) 0 := oneCut s h eq 552 5172 (by decide +kernel)
include s h eq in
private theorem c28 : Cut (present s) (2^558) 0 := oneCut s h eq 558 1040 (by decide +kernel)
include s h eq in
private theorem c29 : Cut (present s) (2^585) 0 := oneCut s h eq 585 1025 (by decide +kernel)
include s h eq in
private theorem c30 : Cut (present s) (2^586) 0 := oneCut s h eq 586 1025 (by decide +kernel)
include s h eq in
private theorem c31 : Cut (present s) (2^587) 0 := oneCut s h eq 587 1025 (by decide +kernel)
include s h eq in
private theorem c32 : Cut (present s) (2^591) 0 := oneCut s h eq 591 5193 (by decide +kernel)
include s h eq in
private theorem c33 : Cut (present s) (2^597) 0 := oneCut s h eq 597 1025 (by decide +kernel)
include s h eq in
private theorem c34 : Cut (present s) (2^603) 0 := oneCut s h eq 603 5129 (by decide +kernel)
include s h eq in
private theorem c35 : Cut (present s) (2^606) 0 := oneCut s h eq 606 5193 (by decide +kernel)
include s h eq in
private theorem c36 : Cut (present s) (2^607) 0 := oneCut s h eq 607 5193 (by decide +kernel)
include s h eq in
private theorem c37 : Cut (present s) (2^608) 0 := oneCut s h eq 608 5193 (by decide +kernel)
include s h eq in
private theorem c38 : Cut (present s) (2^609) 0 := oneCut s h eq 609 1025 (by decide +kernel)
include s h eq in
private theorem c39 : Cut (present s) (2^612) 0 := oneCut s h eq 612 4300 (by decide +kernel)
include s h eq in
private theorem c40 : Cut (present s) (2^618) 0 := oneCut s h eq 618 4300 (by decide +kernel)
include s h eq in
private theorem c41 : Cut (present s) (2^630) 0 := oneCut s h eq 630 5139 (by decide +kernel)
include s h eq in
private theorem c42 : Cut (present s) (2^631) 0 := oneCut s h eq 631 5139 (by decide +kernel)
include s h eq in
private theorem c43 : Cut (present s) (2^632) 0 := oneCut s h eq 632 5139 (by decide +kernel)
include s h eq in
private theorem c44 : Cut (present s) (2^633) 0 := oneCut s h eq 633 1025 (by decide +kernel)
include s h eq in
private theorem c45 : Cut (present s) (2^648) 0 := oneCut s h eq 648 5320 (by decide +kernel)
include s h eq in
private theorem c46 : Cut (present s) (2^681) 0 := oneCut s h eq 681 1025 (by decide +kernel)
include s h eq in
private theorem c47 : Cut (present s) (2^682) 0 := oneCut s h eq 682 1025 (by decide +kernel)
include s h eq in
private theorem c48 : Cut (present s) (2^683) 0 := oneCut s h eq 683 1025 (by decide +kernel)
include s h eq in
private theorem c49 : Cut (present s) (2^684) 0 := oneCut s h eq 684 5164 (by decide +kernel)
include s h eq in
private theorem c50 : Cut (present s) (2^685) 0 := oneCut s h eq 685 5164 (by decide +kernel)
include s h eq in
private theorem c51 : Cut (present s) (2^686) 0 := oneCut s h eq 686 5164 (by decide +kernel)
include s h eq in
private theorem c52 : Cut (present s) (2^696) 0 := oneCut s h eq 696 5196 (by decide +kernel)
include s h eq in
private theorem c53 : Cut (present s) (2^697) 0 := oneCut s h eq 697 5196 (by decide +kernel)
include s h eq in
private theorem c54 : Cut (present s) (2^698) 0 := oneCut s h eq 698 5196 (by decide +kernel)
include s h eq in
private theorem c55 : Cut (present s) (2^699) 0 := oneCut s h eq 699 5193 (by decide +kernel)
include s h eq in
private theorem c56 : Cut (present s) (2^705) 0 := oneCut s h eq 705 1025 (by decide +kernel)
include s h eq in
private theorem c57 : Cut (present s) (2^708) 0 := oneCut s h eq 708 4204 (by decide +kernel)
include s h eq in
private theorem c58 : Cut (present s) (2^720) 0 := oneCut s h eq 720 5680 (by decide +kernel)
include s h eq in
private theorem c59 : Cut (present s) (2^721) 0 := oneCut s h eq 721 5680 (by decide +kernel)
include s h eq in
private theorem c60 : Cut (present s) (2^726) 0 := oneCut s h eq 726 1040 (by decide +kernel)
include s h eq in
private theorem c61 : Cut (present s) (2^727) 0 := oneCut s h eq 727 1040 (by decide +kernel)
include s h eq in
private theorem c62 : Cut (present s) (2^728) 0 := oneCut s h eq 728 1040 (by decide +kernel)
include s h eq in
private theorem c63 : Cut (present s) (2^729) 0 := oneCut s h eq 729 1025 (by decide +kernel)
include s h eq in
private theorem c64 : Cut (present s) (2^732) 0 := oneCut s h eq 732 5164 (by decide +kernel)
include s h eq in
private theorem c65 : Cut (present s) (2^790) 0 := oneCut s h eq 790 5123 (by decide +kernel)
include s h eq in
private theorem c66 : Cut (present s) (2^801) 0 := oneCut s h eq 801 5123 (by decide +kernel)
include s h eq in
private theorem c67 : Cut (present s) (2^802) 0 := oneCut s h eq 802 5123 (by decide +kernel)
include s h eq in
private theorem c68 : Cut (present s) (2^803) 0 := oneCut s h eq 803 5123 (by decide +kernel)
include s h eq in
private theorem c69 : Cut (present s) (2^807) 0 := oneCut s h eq 807 5196 (by decide +kernel)
include s h eq in
private theorem c70 : Cut (present s) (2^808) 0 := oneCut s h eq 808 5196 (by decide +kernel)
include s h eq in
private theorem c71 : Cut (present s) (2^809) 0 := oneCut s h eq 809 5196 (by decide +kernel)
include s h eq in
private theorem c72 : Cut (present s) (2^811) 0 := oneCut s h eq 811 5388 (by decide +kernel)
include s h eq in
private theorem c73 : Cut (present s) (2^825) 0 := oneCut s h eq 825 1026 (by decide +kernel)
include s h eq in
private theorem c74 : Cut (present s) (2^826) 0 := oneCut s h eq 826 1026 (by decide +kernel)
include s h eq in
private theorem c75 : Cut (present s) (2^827) 0 := oneCut s h eq 827 1026 (by decide +kernel)
include s h eq in
private theorem c76 : Cut (present s) (2^835) 0 := oneCut s h eq 835 5170 (by decide +kernel)
include s h eq in
private theorem c77 : Cut (present s) (2^838) 0 := oneCut s h eq 838 1026 (by decide +kernel)
include s h eq in
private theorem c78 : Cut (present s) (2^849) 0 := oneCut s h eq 849 1026 (by decide +kernel)
include s h eq in
private theorem c79 : Cut (present s) (2^850) 0 := oneCut s h eq 850 1026 (by decide +kernel)
include s h eq in
private theorem c80 : Cut (present s) (2^851) 0 := oneCut s h eq 851 1026 (by decide +kernel)
include s h eq in
private theorem c81 : Cut (present s) (2^852) 0 := oneCut s h eq 852 5164 (by decide +kernel)
include s h eq in
private theorem c82 : Cut (present s) (2^853) 0 := oneCut s h eq 853 5164 (by decide +kernel)
include s h eq in
private theorem c83 : Cut (present s) (2^854) 0 := oneCut s h eq 854 5164 (by decide +kernel)
include s h eq in
private theorem c84 : Cut (present s) (2^874) 0 := oneCut s h eq 874 5123 (by decide +kernel)
include s h eq in
private theorem c85 : Cut (present s) (2^880) 0 := oneCut s h eq 880 5156 (by decide +kernel)
include s h eq in
private theorem c86 : Cut (present s) (2^901) 0 := oneCut s h eq 901 4396 (by decide +kernel)
include s h eq in
private theorem c87 : Cut (present s) (2^904) 0 := oneCut s h eq 904 4396 (by decide +kernel)
include s h eq in
private theorem c88 : Cut (present s) (2^915) 0 := oneCut s h eq 915 5170 (by decide +kernel)
include s h eq in
private theorem c89 : Cut (present s) (2^916) 0 := oneCut s h eq 916 5170 (by decide +kernel)
include s h eq in
private theorem c90 : Cut (present s) (2^917) 0 := oneCut s h eq 917 5170 (by decide +kernel)
include s h eq in
private theorem c91 : Cut (present s) (2^919) 0 := oneCut s h eq 919 5138 (by decide +kernel)
include s h eq in
private theorem c92 : Cut (present s) (2^922) 0 := oneCut s h eq 922 1026 (by decide +kernel)
include s h eq in
private theorem c93 : Cut (present s) (2^925) 0 := oneCut s h eq 925 4404 (by decide +kernel)
include s h eq in
private theorem c94 : Cut (present s) (2^928) 0 := oneCut s h eq 928 4404 (by decide +kernel)
include s h eq in
private theorem c95 : Cut (present s) (2^936) 0 := oneCut s h eq 936 5172 (by decide +kernel)
include s h eq in
private theorem c96 : Cut (present s) (2^937) 0 := oneCut s h eq 937 5172 (by decide +kernel)
include s h eq in
private theorem c97 : Cut (present s) (2^938) 0 := oneCut s h eq 938 5172 (by decide +kernel)
include s h eq in
private theorem c98 : Cut (present s) (2^943) 0 := oneCut s h eq 943 5170 (by decide +kernel)
include s h eq in
private theorem c99 : Cut (present s) (2^946) 0 := oneCut s h eq 946 1026 (by decide +kernel)
include s h eq in
private theorem c100 : Cut (present s) (2^949) 0 := oneCut s h eq 949 4156 (by decide +kernel)
include s h eq in
private theorem c101 : Cut (present s) (2^970) 0 := oneCut s h eq 970 5123 (by decide +kernel)
include s h eq in
private theorem c102 : Cut (present s) (2^987) 0 := oneCut s h eq 987 1088 (by decide +kernel)
include s h eq in
private theorem c103 : Cut (present s) (2^988) 0 := oneCut s h eq 988 1088 (by decide +kernel)
include s h eq in
private theorem c104 : Cut (present s) (2^989) 0 := oneCut s h eq 989 1088 (by decide +kernel)
include s h eq in
private theorem c105 : Cut (present s) (2^994) 0 := oneCut s h eq 994 5123 (by decide +kernel)
include s h eq in
private theorem c106 : Cut (present s) (2^997) 0 := oneCut s h eq 997 5132 (by decide +kernel)
include s h eq in
private theorem c107 : Cut (present s) (2^1000) 0 := oneCut s h eq 1000 4173 (by decide +kernel)
include s h eq in
private theorem c108 : Cut (present s) (2^1011) 0 := oneCut s h eq 1011 5187 (by decide +kernel)
include s h eq in
private theorem c109 : Cut (present s) (2^1012) 0 := oneCut s h eq 1012 5187 (by decide +kernel)
include s h eq in
private theorem c110 : Cut (present s) (2^1013) 0 := oneCut s h eq 1013 5187 (by decide +kernel)
include s h eq in
private theorem c111 : Cut (present s) (2^1018) 0 := oneCut s h eq 1018 1026 (by decide +kernel)
include s h eq in
private theorem c112 : Cut (present s) (2^1032) 0 := oneCut s h eq 1032 5704 (by decide +kernel)
include s h eq in
private theorem c113 : Cut (present s) (2^1033) 0 := oneCut s h eq 1033 5704 (by decide +kernel)
include s h eq in
private theorem c114 : Cut (present s) (2^1035) 0 := oneCut s h eq 1035 1088 (by decide +kernel)
include s h eq in
private theorem c115 : Cut (present s) (2^1036) 0 := oneCut s h eq 1036 1088 (by decide +kernel)
include s h eq in
private theorem c116 : Cut (present s) (2^1037) 0 := oneCut s h eq 1037 1088 (by decide +kernel)
include s h eq in
private theorem c117 : Cut (present s) (2^1042) 0 := oneCut s h eq 1042 1026 (by decide +kernel)
include s h eq in
private theorem c118 : Cut (present s) (2^1045) 0 := oneCut s h eq 1045 5164 (by decide +kernel)
include s h eq in
private theorem c119 : Cut (present s) (2^1081) 0 := oneCut s h eq 1081 5196 (by decide +kernel)
include s h eq in
private theorem c120 : Cut (present s) (2^1084) 0 := oneCut s h eq 1084 1088 (by decide +kernel)
include s h eq in
private theorem c121 : Cut (present s) (2^1105) 0 := oneCut s h eq 1105 5424 (by decide +kernel)
include s h eq in
private theorem c122 : Cut (present s) (2^1575) 0 := oneCut s h eq 1575 5196 (by decide +kernel)
include s h eq in
private theorem c123 : Cut (present s) (2^1576) 0 := oneCut s h eq 1576 5196 (by decide +kernel)
include s h eq in
private theorem c124 : Cut (present s) (2^1578) 0 := oneCut s h eq 1578 5644 (by decide +kernel)
include s h eq in
private theorem c125 : Cut (present s) (2^1579) 0 := oneCut s h eq 1579 5644 (by decide +kernel)
include s h eq in
private theorem c126 : Cut (present s) (2^1593) 0 := oneCut s h eq 1593 5123 (by decide +kernel)
include s h eq in
private theorem c127 : Cut (present s) (2^1594) 0 := oneCut s h eq 1594 5123 (by decide +kernel)
include s h eq in
private theorem c128 : Cut (present s) (2^1602) 0 := oneCut s h eq 1602 5170 (by decide +kernel)
include s h eq in
private theorem c129 : Cut (present s) (2^1603) 0 := oneCut s h eq 1603 5170 (by decide +kernel)
include s h eq in
private theorem c130 : Cut (present s) (2^1605) 0 := oneCut s h eq 1605 5139 (by decide +kernel)
include s h eq in
private theorem c131 : Cut (present s) (2^1606) 0 := oneCut s h eq 1606 5139 (by decide +kernel)
include s h eq in
private theorem c132 : Cut (present s) (2^1647) 0 := oneCut s h eq 1647 5668 (by decide +kernel)
include s h eq in
private theorem c133 : Cut (present s) (2^1648) 0 := oneCut s h eq 1648 5668 (by decide +kernel)
include s h eq in
private theorem c134 : Cut (present s) (2^1650) 0 := oneCut s h eq 1650 5172 (by decide +kernel)
include s h eq in
private theorem c135 : Cut (present s) (2^1651) 0 := oneCut s h eq 1651 5172 (by decide +kernel)
include s h eq in
private theorem c136 : Cut (present s) (2^1737) 0 := oneCut s h eq 1737 5123 (by decide +kernel)
include s h eq in
private theorem c137 : Cut (present s) (2^1738) 0 := oneCut s h eq 1738 5123 (by decide +kernel)
include s h eq in
private theorem c138 : Cut (present s) (2^1743) 0 := oneCut s h eq 1743 5193 (by decide +kernel)
include s h eq in
private theorem c139 : Cut (present s) (2^1744) 0 := oneCut s h eq 1744 5193 (by decide +kernel)
include s h eq in
private theorem c140 : Cut (present s) (2^1749) 0 := oneCut s h eq 1749 5187 (by decide +kernel)
include s h eq in
private theorem c141 : Cut (present s) (2^1750) 0 := oneCut s h eq 1750 5187 (by decide +kernel)
include s h eq in
private theorem c142 : Cut (present s) (2^2037) 0 := oneCut s h eq 2037 5172 (by decide +kernel)
include s h eq in
private theorem c143 : Cut (present s) (2^2133) 0 := oneCut s h eq 2133 1025 (by decide +kernel)
include s h eq in
private theorem c144 : Cut (present s) (2^2219) 0 := oneCut s h eq 2219 1025 (by decide +kernel)
include s h eq in
private theorem c145 : Cut (present s) (2^2350) 0 := oneCut s h eq 2350 5196 (by decide +kernel)
include s h eq in
private theorem c146 : Cut (present s) (2^2374) 0 := oneCut s h eq 2374 1026 (by decide +kernel)
include s h eq in
private theorem c147 : Cut (present s) (2^2387) 0 := oneCut s h eq 2387 1026 (by decide +kernel)
include s h eq in
private theorem c148 : Cut (present s) (2^511 ||| 2^512) 0 := pairCut s h eq 512 511 8913032 (by decide +kernel)
include s h eq in
private theorem c149 : Cut (present s) (2^511 ||| 2^677) 0 := pairCut s h eq 677 511 75502657 (by decide +kernel)
include s h eq in
private theorem c150 : Cut (present s) (2^511 ||| 2^680) 0 := pairCut s h eq 680 511 142611473 (by decide +kernel)
include s h eq in
private theorem c151 : Cut (present s) (2^511 ||| 2^704) 0 := pairCut s h eq 704 511 8913032 (by decide +kernel)
include s h eq in
private theorem c152 : Cut (present s) (2^462 ||| 2^511) 0 := pairCut s h eq 462 511 8913032 (by decide +kernel)
include s h eq in
private theorem c153 : Cut (present s) (2^501 ||| 2^511) 0 := pairCut s h eq 501 511 338039974 (by decide +kernel)
include s h eq in
private theorem c154 : Cut (present s) (2^507 ||| 2^511) 0 := pairCut s h eq 507 511 8913032 (by decide +kernel)
include s h eq in
private theorem c155 : Cut (present s) (2^510 ||| 2^511) 0 := pairCut s h eq 510 511 8913032 (by decide +kernel)
include s h eq in
private theorem c156 : Cut (present s) (2^511 ||| 2^513) 0 := pairCut s h eq 513 511 8913032 (by decide +kernel)
include s h eq in
private theorem c157 : Cut (present s) (2^511 ||| 2^531) 0 := pairCut s h eq 531 511 338826257 (by decide +kernel)
include s h eq in
private theorem c158 : Cut (present s) (2^596 ||| 2^1747) 0 := pairCut s h eq 1747 596 201332745 (by decide +kernel)
include s h eq in
private theorem c159 : Cut (present s) (2^450 ||| 2^596) 0 := pairCut s h eq 450 596 8650884 (by decide +kernel)
include s h eq in
private theorem c160 : Cut (present s) (2^531 ||| 2^596) 0 := pairCut s h eq 531 596 75502609 (by decide +kernel)
include s h eq in
private theorem c161 : Cut (present s) (2^594 ||| 2^596) 0 := pairCut s h eq 594 596 8650884 (by decide +kernel)
include s h eq in
private theorem c162 : Cut (present s) (2^596 ||| 2^627) 0 := pairCut s h eq 627 596 339940369 (by decide +kernel)
include s h eq in
private theorem c163 : Cut (present s) (2^596 ||| 2^636) 0 := pairCut s h eq 636 596 8650884 (by decide +kernel)
include s h eq in
private theorem c164 : Cut (present s) (2^596 ||| 2^642) 0 := pairCut s h eq 642 596 8650884 (by decide +kernel)
include s h eq in
private theorem c165 : Cut (present s) (2^596 ||| 2^654) 0 := pairCut s h eq 654 596 75502617 (by decide +kernel)
include s h eq in
private theorem c166 : Cut (present s) (2^511 ||| 2^675) 0 := pairCut s h eq 675 511 142611521 (by decide +kernel)
include s h eq in
private theorem c167 : Cut (present s) (2^596 ||| 2^678) 0 := pairCut s h eq 678 596 142611473 (by decide +kernel)
include s h eq in
private theorem c168 : Cut (present s) (2^596 ||| 2^687) 0 := pairCut s h eq 687 596 8650884 (by decide +kernel)
include s h eq in
private theorem c169 : Cut (present s) (2^596 ||| 2^702) 0 := pairCut s h eq 702 596 340532233 (by decide +kernel)
include s h eq in
private theorem c170 : Cut (present s) (2^596 ||| 2^723) 0 := pairCut s h eq 723 596 75502609 (by decide +kernel)
include s h eq in
private theorem c171 : Cut (present s) (2^722 ||| 2^855) 0 := pairCut s h eq 855 722 75502860 (by decide +kernel)
include s h eq in
private theorem c172 : Cut (present s) (2^722 ||| 2^939) 0 := pairCut s h eq 939 722 3145776 (by decide +kernel)
include s h eq in
private theorem c173 : Cut (present s) (2^722 ||| 2^1582) 0 := pairCut s h eq 1582 722 75502605 (by decide +kernel)
include s h eq in
private theorem c174 : Cut (present s) (2^722 ||| 2^1642) 0 := pairCut s h eq 1642 722 338826243 (by decide +kernel)
include s h eq in
private theorem c175 : Cut (present s) (2^501 ||| 2^722) 0 := pairCut s h eq 501 722 338957315 (by decide +kernel)
include s h eq in
private theorem c176 : Cut (present s) (2^513 ||| 2^722) 0 := pairCut s h eq 513 722 75502595 (by decide +kernel)
include s h eq in
private theorem c177 : Cut (present s) (2^531 ||| 2^722) 0 := pairCut s h eq 531 722 3145776 (by decide +kernel)
include s h eq in
private theorem c178 : Cut (present s) (2^594 ||| 2^722) 0 := pairCut s h eq 594 722 142611465 (by decide +kernel)
include s h eq in
private theorem c179 : Cut (present s) (2^627 ||| 2^722) 0 := pairCut s h eq 627 722 340857859 (by decide +kernel)
include s h eq in
private theorem c180 : Cut (present s) (2^654 ||| 2^722) 0 := pairCut s h eq 654 722 68162776 (by decide +kernel)
include s h eq in
private theorem c181 : Cut (present s) (2^678 ||| 2^722) 0 := pairCut s h eq 678 722 142613521 (by decide +kernel)
include s h eq in
private theorem c182 : Cut (present s) (2^687 ||| 2^722) 0 := pairCut s h eq 687 722 342103053 (by decide +kernel)
include s h eq in
private theorem c183 : Cut (present s) (2^511 ||| 2^702) 0 := pairCut s h eq 702 511 8913032 (by decide +kernel)
include s h eq in
private theorem c184 : Cut (present s) (2^722 ||| 2^723) 0 := pairCut s h eq 723 722 3145776 (by decide +kernel)
include s h eq in
private theorem c185 : Cut (present s) (2^722 ||| 2^814) 0 := pairCut s h eq 814 722 75502595 (by decide +kernel)
include s h eq in
private theorem c186 : Cut (present s) (2^450 ||| 2^831) 0 := pairCut s h eq 831 450 135277622 (by decide +kernel)
include s h eq in
private theorem c187 : Cut (present s) (2^450 ||| 2^846) 0 := pairCut s h eq 846 450 67247122 (by decide +kernel)
include s h eq in
private theorem c188 : Cut (present s) (2^450 ||| 2^1569) 0 := pairCut s h eq 1569 450 403903561 (by decide +kernel)
include s h eq in
private theorem c189 : Cut (present s) (2^450 ||| 2^1581) 0 := pairCut s h eq 1581 450 403903561 (by decide +kernel)
include s h eq in
private theorem c190 : Cut (present s) (2^833 ||| 2^843) 0 := pairCut s h eq 833 843 83891234 (by decide +kernel)
include s h eq in
private theorem c191 : Cut (present s) (2^843 ||| 2^845) 0 := pairCut s h eq 845 843 286855449 (by decide +kernel)
include s h eq in
private theorem c192 : Cut (present s) (2^843 ||| 2^848) 0 := pairCut s h eq 848 843 83893250 (by decide +kernel)
include s h eq in
private theorem c193 : Cut (present s) (2^843 ||| 2^893) 0 := pairCut s h eq 893 843 83895398 (by decide +kernel)
include s h eq in
private theorem c194 : Cut (present s) (2^843 ||| 2^1034) 0 := pairCut s h eq 1034 843 83893314 (by decide +kernel)
include s h eq in
private theorem c195 : Cut (present s) (2^845 ||| 2^891) 0 := pairCut s h eq 845 891 151000130 (by decide +kernel)
include s h eq in
private theorem c196 : Cut (present s) (2^848 ||| 2^891) 0 := pairCut s h eq 848 891 83891218 (by decide +kernel)
include s h eq in
private theorem c197 : Cut (present s) (2^891 ||| 2^893) 0 := pairCut s h eq 893 891 18874656 (by decide +kernel)
include s h eq in
private theorem c198 : Cut (present s) (2^450 ||| 2^1034) 0 := pairCut s h eq 1034 450 135271496 (by decide +kernel)
include s h eq in
private theorem c199 : Cut (present s) (2^450 ||| 2^833 ||| 2^1557) 0 := manyCut s h eq {450,833,1557} {3,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c200 : Cut (present s) (2^833 ||| 2^1599) 0 := pairCut s h eq 1599 833 201332770 (by decide +kernel)
include s h eq in
private theorem c201 : Cut (present s) (2^450 ||| 2^1641) 0 := pairCut s h eq 1641 450 336795796 (by decide +kernel)
include s h eq in
private theorem c202 : Cut (present s) (2^891 ||| 2^1653) 0 := pairCut s h eq 1653 891 69213476 (by decide +kernel)
include s h eq in
private theorem c203 : Cut (present s) (2^833 ||| 2^1746) 0 := pairCut s h eq 1746 833 83891784 (by decide +kernel)
include s h eq in
private theorem c204 : Cut (present s) (2^636 ||| 2^831) 0 := pairCut s h eq 831 636 201331746 (by decide +kernel)
include s h eq in
private theorem c205 : Cut (present s) (2^636 ||| 2^855) 0 := pairCut s h eq 855 636 67378316 (by decide +kernel)
include s h eq in
private theorem c206 : Cut (present s) (2^636 ||| 2^833) 0 := pairCut s h eq 833 636 75502626 (by decide +kernel)
include s h eq in
private theorem c207 : Cut (present s) (2^722 ||| 2^859) 0 := pairCut s h eq 859 722 338826502 (by decide +kernel)
include s h eq in
private theorem c208 : Cut (present s) (2^845 ||| 2^846) 0 := pairCut s h eq 845 846 151002114 (by decide +kernel)
include s h eq in
private theorem c209 : Cut (present s) (2^846 ||| 2^848) 0 := pairCut s h eq 848 846 67245330 (by decide +kernel)
include s h eq in
private theorem c210 : Cut (present s) (2^846 ||| 2^893) 0 := pairCut s h eq 893 846 83892242 (by decide +kernel)
include s h eq in
private theorem c211 : Cut (present s) (2^722 ||| 2^941) 0 := pairCut s h eq 941 722 3145776 (by decide +kernel)
include s h eq in
private theorem c212 : Cut (present s) (2^636 ||| 2^722 ||| 2^1034) 0 := manyCut s h eq {636,722,1034} {0,1} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c213 : Cut (present s) (2^642 ||| 2^846) 0 := pairCut s h eq 846 642 67247122 (by decide +kernel)
include s h eq in
private theorem c214 : Cut (present s) (2^831 ||| 2^833) 0 := pairCut s h eq 833 831 17039620 (by decide +kernel)
include s h eq in
private theorem c215 : Cut (present s) (2^831 ||| 2^845) 0 := pairCut s h eq 845 831 151000130 (by decide +kernel)
include s h eq in
private theorem c216 : Cut (present s) (2^831 ||| 2^1034) 0 := pairCut s h eq 1034 831 83891272 (by decide +kernel)
include s h eq in
private theorem c217 : Cut (present s) (2^831 ||| 2^1746) 0 := pairCut s h eq 1746 831 83891784 (by decide +kernel)
include s h eq in
private theorem c218 : Cut (present s) (2^831 ||| 2^832) 0 := pairCut s h eq 832 831 17039620 (by decide +kernel)
include s h eq in
private theorem c219 : Cut (present s) (2^831 ||| 2^844) 0 := pairCut s h eq 844 831 151000130 (by decide +kernel)
include s h eq in
private theorem c220 : Cut (present s) (2^941 ||| 2^1747) 0 := pairCut s h eq 941 1747 340137264 (by decide +kernel)
include s h eq in
private theorem c221 : Cut (present s) (2^847 ||| 2^848) 0 := pairCut s h eq 847 848 67246354 (by decide +kernel)
include s h eq in
private theorem c222 : Cut (present s) (2^848 ||| 2^892) 0 := pairCut s h eq 892 848 151001106 (by decide +kernel)
include s h eq in
private theorem c223 : Cut (present s) (2^848 ||| 2^895) 0 := pairCut s h eq 895 848 83893506 (by decide +kernel)
include s h eq in
private theorem c224 : Cut (present s) (2^848 ||| 2^898) 0 := pairCut s h eq 898 848 67247362 (by decide +kernel)
include s h eq in
private theorem c225 : Cut (present s) (2^831 ||| 2^940) 0 := pairCut s h eq 940 831 338959394 (by decide +kernel)
include s h eq in
private theorem c226 : Cut (present s) (2^848 ||| 2^991) 0 := pairCut s h eq 991 848 340401218 (by decide +kernel)
include s h eq in
private theorem c227 : Cut (present s) (2^848 ||| 2^1015) 0 := pairCut s h eq 1015 848 67245330 (by decide +kernel)
include s h eq in
private theorem c228 : Cut (present s) (2^831 ||| 2^1021) 0 := pairCut s h eq 1021 831 17039620 (by decide +kernel)
include s h eq in
private theorem c229 : Cut (present s) (2^831 ||| 2^1024) 0 := pairCut s h eq 1024 831 17039620 (by decide +kernel)
include s h eq in
private theorem c230 : Cut (present s) (2^848 ||| 2^1039) 0 := pairCut s h eq 1039 848 67246354 (by decide +kernel)
include s h eq in
private theorem c231 : Cut (present s) (2^848 ||| 2^1060) 0 := pairCut s h eq 1060 848 83891265 (by decide +kernel)
include s h eq in
private theorem c232 : Cut (present s) (2^848 ||| 2^1108) 0 := pairCut s h eq 1108 848 338826848 (by decide +kernel)
include s h eq in
private theorem c233 : Cut (present s) (2^847 ||| 2^893) 0 := pairCut s h eq 847 893 151000082 (by decide +kernel)
include s h eq in
private theorem c234 : Cut (present s) (2^892 ||| 2^893) 0 := pairCut s h eq 892 893 18874656 (by decide +kernel)
include s h eq in
private theorem c235 : Cut (present s) (2^893 ||| 2^895) 0 := pairCut s h eq 895 893 18874656 (by decide +kernel)
include s h eq in
private theorem c236 : Cut (present s) (2^893 ||| 2^898) 0 := pairCut s h eq 898 893 18874656 (by decide +kernel)
include s h eq in
private theorem c237 : Cut (present s) (2^893 ||| 2^991) 0 := pairCut s h eq 991 893 340333634 (by decide +kernel)
include s h eq in
private theorem c238 : Cut (present s) (2^893 ||| 2^1015) 0 := pairCut s h eq 1015 893 83891218 (by decide +kernel)
include s h eq in
private theorem c239 : Cut (present s) (2^893 ||| 2^1039) 0 := pairCut s h eq 1039 893 83891266 (by decide +kernel)
include s h eq in
private theorem c240 : Cut (present s) (2^893 ||| 2^1060) 0 := pairCut s h eq 1060 893 18874656 (by decide +kernel)
include s h eq in
private theorem c241 : Cut (present s) (2^893 ||| 2^1108) 0 := pairCut s h eq 1108 893 18874656 (by decide +kernel)
include s h eq in
private theorem c242 : Cut (present s) (2^844 ||| 2^891) 0 := pairCut s h eq 844 891 151000130 (by decide +kernel)
include s h eq in
private theorem c243 : Cut (present s) (2^847 ||| 2^891) 0 := pairCut s h eq 847 891 151000082 (by decide +kernel)
include s h eq in
private theorem c244 : Cut (present s) (2^891 ||| 2^892) 0 := pairCut s h eq 892 891 18874656 (by decide +kernel)
include s h eq in
private theorem c245 : Cut (present s) (2^891 ||| 2^895) 0 := pairCut s h eq 895 891 18874656 (by decide +kernel)
include s h eq in
private theorem c246 : Cut (present s) (2^891 ||| 2^898) 0 := pairCut s h eq 898 891 18874656 (by decide +kernel)
include s h eq in
private theorem c247 : Cut (present s) (2^891 ||| 2^940) 0 := pairCut s h eq 940 891 18874656 (by decide +kernel)
include s h eq in
private theorem c248 : Cut (present s) (2^722 ||| 2^976) 0 := pairCut s h eq 976 722 71309360 (by decide +kernel)
include s h eq in
private theorem c249 : Cut (present s) (2^891 ||| 2^991) 0 := pairCut s h eq 991 891 340333634 (by decide +kernel)
include s h eq in
private theorem c250 : Cut (present s) (2^891 ||| 2^1015) 0 := pairCut s h eq 1015 891 83891218 (by decide +kernel)
include s h eq in
private theorem c251 : Cut (present s) (2^832 ||| 2^833) 0 := pairCut s h eq 832 833 17039620 (by decide +kernel)
include s h eq in
private theorem c252 : Cut (present s) (2^833 ||| 2^1021) 0 := pairCut s h eq 1021 833 17039620 (by decide +kernel)
include s h eq in
private theorem c253 : Cut (present s) (2^833 ||| 2^1024) 0 := pairCut s h eq 1024 833 17039620 (by decide +kernel)
include s h eq in
private theorem c254 : Cut (present s) (2^833 ||| 2^1039) 0 := pairCut s h eq 1039 833 83891266 (by decide +kernel)
include s h eq in
private theorem c255 : Cut (present s) (2^891 ||| 2^1060) 0 := pairCut s h eq 1060 891 18874656 (by decide +kernel)
include s h eq in
private theorem c256 : Cut (present s) (2^833 ||| 2^1108) 0 := pairCut s h eq 1108 833 83891298 (by decide +kernel)
include s h eq in
private theorem c257 : Cut (present s) (2^642 ||| 2^1746) 0 := pairCut s h eq 1746 642 201333769 (by decide +kernel)
include s h eq in
private theorem c258 : Cut (present s) (2^1034 ||| 2^1570) 0 := pairCut s h eq 1570 1034 340333571 (by decide +kernel)
include s h eq in
private theorem c259 : Cut (present s) (2^832 ||| 2^1034) 0 := pairCut s h eq 832 1034 151000098 (by decide +kernel)
include s h eq in
private theorem c260 : Cut (present s) (2^844 ||| 2^1034) 0 := pairCut s h eq 844 1034 151002178 (by decide +kernel)
include s h eq in
private theorem c261 : Cut (present s) (2^898 ||| 2^1034) 0 := pairCut s h eq 898 1034 83891203 (by decide +kernel)
include s h eq in
private theorem c262 : Cut (present s) (2^991 ||| 2^1034) 0 := pairCut s h eq 991 1034 4718664 (by decide +kernel)
include s h eq in
private theorem c263 : Cut (present s) (2^1015 ||| 2^1034) 0 := pairCut s h eq 1015 1034 340923395 (by decide +kernel)
include s h eq in
private theorem c264 : Cut (present s) (2^722 ||| 2^1021 ||| 2^1034) 0 := manyCut s h eq {722,1021,1034} {0,1} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c265 : Cut (present s) (2^642 ||| 2^722 ||| 2^1024 ||| 2^1034) 0 := manyCut s h eq {642,722,1024,1034} {4,6} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c266 : Cut (present s) (2^1034 ||| 2^1039) 0 := pairCut s h eq 1039 1034 4718664 (by decide +kernel)
include s h eq in
private theorem c267 : Cut (present s) (2^1034 ||| 2^1108) 0 := pairCut s h eq 1108 1034 71308656 (by decide +kernel)
include s h eq in
private theorem c268 : Cut (present s) (2^595 ||| 2^596) 0 := pairCut s h eq 596 595 8650884 (by decide +kernel)
include s h eq in
private theorem c269 : Cut (present s) (2^595 ||| 2^680) 0 := pairCut s h eq 680 595 142611473 (by decide +kernel)
include s h eq in
private theorem c270 : Cut (present s) (2^595 ||| 2^704) 0 := pairCut s h eq 704 595 340530380 (by decide +kernel)
include s h eq in
private theorem c271 : Cut (present s) (2^595 ||| 2^722) 0 := pairCut s h eq 722 595 75502640 (by decide +kernel)
include s h eq in
private theorem c272 : Cut (present s) (2^450 ||| 2^595) 0 := pairCut s h eq 450 595 8650884 (by decide +kernel)
include s h eq in
private theorem c273 : Cut (present s) (2^501 ||| 2^595) 0 := pairCut s h eq 501 595 8650884 (by decide +kernel)
include s h eq in
private theorem c274 : Cut (present s) (2^595 ||| 2^1747) 0 := pairCut s h eq 1747 595 201332745 (by decide +kernel)
include s h eq in
private theorem c275 : Cut (present s) (2^462 ||| 2^512) 0 := pairCut s h eq 462 512 8913032 (by decide +kernel)
include s h eq in
private theorem c276 : Cut (present s) (2^507 ||| 2^512) 0 := pairCut s h eq 507 512 8913032 (by decide +kernel)
include s h eq in
private theorem c277 : Cut (present s) (2^510 ||| 2^512) 0 := pairCut s h eq 510 512 8913032 (by decide +kernel)
include s h eq in
private theorem c278 : Cut (present s) (2^512 ||| 2^513) 0 := pairCut s h eq 513 512 8913032 (by decide +kernel)
include s h eq in
private theorem c279 : Cut (present s) (2^512 ||| 2^531) 0 := pairCut s h eq 531 512 338826257 (by decide +kernel)
include s h eq in
private theorem c280 : Cut (present s) (2^594 ||| 2^595) 0 := pairCut s h eq 594 595 8650884 (by decide +kernel)
include s h eq in
private theorem c281 : Cut (present s) (2^512 ||| 2^627) 0 := pairCut s h eq 627 512 75502609 (by decide +kernel)
include s h eq in
private theorem c282 : Cut (present s) (2^595 ||| 2^636) 0 := pairCut s h eq 636 595 8650884 (by decide +kernel)
include s h eq in
private theorem c283 : Cut (present s) (2^595 ||| 2^642) 0 := pairCut s h eq 642 595 8650884 (by decide +kernel)
include s h eq in
private theorem c284 : Cut (present s) (2^512 ||| 2^654) 0 := pairCut s h eq 654 512 8913032 (by decide +kernel)
include s h eq in
private theorem c285 : Cut (present s) (2^512 ||| 2^675) 0 := pairCut s h eq 675 512 142611521 (by decide +kernel)
include s h eq in
private theorem c286 : Cut (present s) (2^512 ||| 2^678) 0 := pairCut s h eq 678 512 142611473 (by decide +kernel)
include s h eq in
private theorem c287 : Cut (present s) (2^512 ||| 2^687) 0 := pairCut s h eq 687 512 338433093 (by decide +kernel)
include s h eq in
private theorem c288 : Cut (present s) (2^512 ||| 2^723) 0 := pairCut s h eq 723 512 75502609 (by decide +kernel)
include s h eq in
private theorem c289 : Cut (present s) (2^462 ||| 2^677) 0 := pairCut s h eq 462 677 75502610 (by decide +kernel)
include s h eq in
private theorem c290 : Cut (present s) (2^507 ||| 2^677) 0 := pairCut s h eq 507 677 75504769 (by decide +kernel)
include s h eq in
private theorem c291 : Cut (present s) (2^510 ||| 2^677) 0 := pairCut s h eq 510 677 142612545 (by decide +kernel)
include s h eq in
private theorem c292 : Cut (present s) (2^513 ||| 2^677) 0 := pairCut s h eq 513 677 67181697 (by decide +kernel)
include s h eq in
private theorem c293 : Cut (present s) (2^531 ||| 2^677) 0 := pairCut s h eq 531 677 338762769 (by decide +kernel)
include s h eq in
private theorem c294 : Cut (present s) (2^627 ||| 2^677) 0 := pairCut s h eq 627 677 67179713 (by decide +kernel)
include s h eq in
private theorem c295 : Cut (present s) (2^654 ||| 2^677) 0 := pairCut s h eq 654 677 340334104 (by decide +kernel)
include s h eq in
private theorem c296 : Cut (present s) (2^675 ||| 2^677) 0 := pairCut s h eq 675 677 67180737 (by decide +kernel)
include s h eq in
private theorem c297 : Cut (present s) (2^677 ||| 2^678) 0 := pairCut s h eq 678 677 142613505 (by decide +kernel)
include s h eq in
private theorem c298 : Cut (present s) (2^677 ||| 2^687) 0 := pairCut s h eq 687 677 67179717 (by decide +kernel)
include s h eq in
private theorem c299 : Cut (present s) (2^595 ||| 2^702) 0 := pairCut s h eq 702 595 340532233 (by decide +kernel)
include s h eq in
private theorem c300 : Cut (present s) (2^677 ||| 2^723) 0 := pairCut s h eq 723 677 67180737 (by decide +kernel)
include s h eq in
private theorem c301 : Cut (present s) (2^512 ||| 2^676) 0 := pairCut s h eq 512 676 75503681 (by decide +kernel)
include s h eq in
private theorem c302 : Cut (present s) (2^676 ||| 2^677) 0 := pairCut s h eq 677 676 67179713 (by decide +kernel)
include s h eq in
private theorem c303 : Cut (present s) (2^676 ||| 2^680) 0 := pairCut s h eq 680 676 142613505 (by decide +kernel)
include s h eq in
private theorem c304 : Cut (present s) (2^462 ||| 2^676) 0 := pairCut s h eq 462 676 75502610 (by decide +kernel)
include s h eq in
private theorem c305 : Cut (present s) (2^501 ||| 2^676) 0 := pairCut s h eq 501 676 67181697 (by decide +kernel)
include s h eq in
private theorem c306 : Cut (present s) (2^507 ||| 2^676) 0 := pairCut s h eq 507 676 75504769 (by decide +kernel)
include s h eq in
private theorem c307 : Cut (present s) (2^510 ||| 2^676) 0 := pairCut s h eq 510 676 142612545 (by decide +kernel)
include s h eq in
private theorem c308 : Cut (present s) (2^513 ||| 2^676) 0 := pairCut s h eq 513 676 67181697 (by decide +kernel)
include s h eq in
private theorem c309 : Cut (present s) (2^531 ||| 2^676) 0 := pairCut s h eq 531 676 338762769 (by decide +kernel)
include s h eq in
private theorem c310 : Cut (present s) (2^627 ||| 2^676) 0 := pairCut s h eq 627 676 67179713 (by decide +kernel)
include s h eq in
private theorem c311 : Cut (present s) (2^675 ||| 2^676) 0 := pairCut s h eq 675 676 67180737 (by decide +kernel)
include s h eq in
private theorem c312 : Cut (present s) (2^450 ||| 2^704) 0 := pairCut s h eq 450 704 338827337 (by decide +kernel)
include s h eq in
private theorem c313 : Cut (present s) (2^462 ||| 2^704) 0 := pairCut s h eq 462 704 8913032 (by decide +kernel)
include s h eq in
private theorem c314 : Cut (present s) (2^501 ||| 2^704) 0 := pairCut s h eq 501 704 338039974 (by decide +kernel)
include s h eq in
private theorem c315 : Cut (present s) (2^507 ||| 2^704) 0 := pairCut s h eq 507 704 8913032 (by decide +kernel)
include s h eq in
private theorem c316 : Cut (present s) (2^510 ||| 2^704) 0 := pairCut s h eq 510 704 8913032 (by decide +kernel)
include s h eq in
private theorem c317 : Cut (present s) (2^513 ||| 2^704) 0 := pairCut s h eq 513 704 8913032 (by decide +kernel)
include s h eq in
private theorem c318 : Cut (present s) (2^531 ||| 2^704) 0 := pairCut s h eq 531 704 338826257 (by decide +kernel)
include s h eq in
private theorem c319 : Cut (present s) (2^594 ||| 2^704) 0 := pairCut s h eq 594 704 348920012 (by decide +kernel)
include s h eq in
private theorem c320 : Cut (present s) (2^627 ||| 2^704) 0 := pairCut s h eq 627 704 339940369 (by decide +kernel)
include s h eq in
private theorem c321 : Cut (present s) (2^636 ||| 2^704) 0 := pairCut s h eq 636 704 75503820 (by decide +kernel)
include s h eq in
private theorem c322 : Cut (present s) (2^642 ||| 2^704) 0 := pairCut s h eq 642 704 75503820 (by decide +kernel)
include s h eq in
private theorem c323 : Cut (present s) (2^654 ||| 2^704) 0 := pairCut s h eq 654 704 4718664 (by decide +kernel)
include s h eq in
private theorem c324 : Cut (present s) (2^678 ||| 2^704) 0 := pairCut s h eq 678 704 283250914 (by decide +kernel)
include s h eq in
private theorem c325 : Cut (present s) (2^687 ||| 2^704) 0 := pairCut s h eq 687 704 275517548 (by decide +kernel)
include s h eq in
private theorem c326 : Cut (present s) (2^702 ||| 2^704) 0 := pairCut s h eq 702 704 4718664 (by decide +kernel)
include s h eq in
private theorem c327 : Cut (present s) (2^704 ||| 2^723) 0 := pairCut s h eq 723 704 75502609 (by decide +kernel)
include s h eq in
private theorem c328 : Cut (present s) (2^676 ||| 2^702 ||| 2^722) 0 := manyCut s h eq {676,702,722} {5,6} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c329 : Cut (present s) (2^512 ||| 2^679) 0 := pairCut s h eq 512 679 75506717 (by decide +kernel)
include s h eq in
private theorem c330 : Cut (present s) (2^596 ||| 2^679) 0 := pairCut s h eq 596 679 75502601 (by decide +kernel)
include s h eq in
private theorem c331 : Cut (present s) (2^677 ||| 2^679) 0 := pairCut s h eq 677 679 75504641 (by decide +kernel)
include s h eq in
private theorem c332 : Cut (present s) (2^679 ||| 2^680) 0 := pairCut s h eq 680 679 283250914 (by decide +kernel)
include s h eq in
private theorem c333 : Cut (present s) (2^679 ||| 2^704) 0 := pairCut s h eq 704 679 283250914 (by decide +kernel)
include s h eq in
private theorem c334 : Cut (present s) (2^679 ||| 2^722) 0 := pairCut s h eq 722 679 75504657 (by decide +kernel)
include s h eq in
private theorem c335 : Cut (present s) (2^512 ||| 2^691) 0 := pairCut s h eq 512 691 75503788 (by decide +kernel)
include s h eq in
private theorem c336 : Cut (present s) (2^596 ||| 2^691) 0 := pairCut s h eq 596 691 275124326 (by decide +kernel)
include s h eq in
private theorem c337 : Cut (present s) (2^680 ||| 2^691) 0 := pairCut s h eq 680 691 275124326 (by decide +kernel)
include s h eq in
private theorem c338 : Cut (present s) (2^691 ||| 2^704) 0 := pairCut s h eq 704 691 275124326 (by decide +kernel)
include s h eq in
private theorem c339 : Cut (present s) (2^691 ||| 2^846) 0 := pairCut s h eq 846 691 67246244 (by decide +kernel)
include s h eq in
private theorem c340 : Cut (present s) (2^450 ||| 2^691) 0 := pairCut s h eq 450 691 8650884 (by decide +kernel)
include s h eq in
private theorem c341 : Cut (present s) (2^462 ||| 2^691) 0 := pairCut s h eq 462 691 75503908 (by decide +kernel)
include s h eq in
private theorem c342 : Cut (present s) (2^501 ||| 2^691) 0 := pairCut s h eq 501 691 2359332 (by decide +kernel)
include s h eq in
private theorem c343 : Cut (present s) (2^507 ||| 2^691) 0 := pairCut s h eq 507 691 75503788 (by decide +kernel)
include s h eq in
private theorem c344 : Cut (present s) (2^510 ||| 2^691) 0 := pairCut s h eq 510 691 346429612 (by decide +kernel)
include s h eq in
private theorem c345 : Cut (present s) (2^513 ||| 2^691) 0 := pairCut s h eq 513 691 75503788 (by decide +kernel)
include s h eq in
private theorem c346 : Cut (present s) (2^531 ||| 2^691) 0 := pairCut s h eq 531 691 338826257 (by decide +kernel)
include s h eq in
private theorem c347 : Cut (present s) (2^594 ||| 2^691) 0 := pairCut s h eq 594 691 275124326 (by decide +kernel)
include s h eq in
private theorem c348 : Cut (present s) (2^627 ||| 2^691) 0 := pairCut s h eq 627 691 339940369 (by decide +kernel)
include s h eq in
private theorem c349 : Cut (present s) (2^636 ||| 2^691) 0 := pairCut s h eq 636 691 8650884 (by decide +kernel)
include s h eq in
private theorem c350 : Cut (present s) (2^642 ||| 2^691) 0 := pairCut s h eq 642 691 275124326 (by decide +kernel)
include s h eq in
private theorem c351 : Cut (present s) (2^654 ||| 2^691) 0 := pairCut s h eq 654 691 75502617 (by decide +kernel)
include s h eq in
private theorem c352 : Cut (present s) (2^678 ||| 2^691) 0 := pairCut s h eq 678 691 275124326 (by decide +kernel)
include s h eq in
private theorem c353 : Cut (present s) (2^687 ||| 2^691) 0 := pairCut s h eq 687 691 2359332 (by decide +kernel)
include s h eq in
private theorem c354 : Cut (present s) (2^691 ||| 2^702) 0 := pairCut s h eq 702 691 275124326 (by decide +kernel)
include s h eq in
private theorem c355 : Cut (present s) (2^691 ||| 2^723) 0 := pairCut s h eq 723 691 75502609 (by decide +kernel)
include s h eq in
private theorem c356 : Cut (present s) (2^675 ||| 2^691 ||| 2^722) 0 := manyCut s h eq {675,691,722} {5,6} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c357 : Cut (present s) (2^703 ||| 2^704) 0 := pairCut s h eq 704 703 4718664 (by decide +kernel)
include s h eq in
private theorem c358 : Cut (present s) (2^703 ||| 2^833) 0 := pairCut s h eq 833 703 337778888 (by decide +kernel)
include s h eq in
private theorem c359 : Cut (present s) (2^703 ||| 2^1558) 0 := pairCut s h eq 1558 703 167778504 (by decide +kernel)
include s h eq in
private theorem c360 : Cut (present s) (2^703 ||| 2^1570) 0 := pairCut s h eq 1570 703 339942984 (by decide +kernel)
include s h eq in
private theorem c361 : Cut (present s) (2^703 ||| 2^1582) 0 := pairCut s h eq 1582 703 67640460 (by decide +kernel)
include s h eq in
private theorem c362 : Cut (present s) (2^703 ||| 2^1600) 0 := pairCut s h eq 1600 703 341973192 (by decide +kernel)
include s h eq in
private theorem c363 : Cut (present s) (2^703 ||| 2^1642) 0 := pairCut s h eq 1642 703 338827340 (by decide +kernel)
include s h eq in
private theorem c364 : Cut (present s) (2^703 ||| 2^1654) 0 := pairCut s h eq 1654 703 69212360 (by decide +kernel)
include s h eq in
private theorem c365 : Cut (present s) (2^703 ||| 2^1747) 0 := pairCut s h eq 1747 703 342367816 (by decide +kernel)
include s h eq in
private theorem c366 : Cut (present s) (2^680 ||| 2^1747) (2^691) := propagate (add 682 (c47 s h eq) (add 586 (c30 s h eq) (add 490 (c13 s h eq) (add 685 (c50 s h eq) (add 721 (c59 s h eq) (add 499 (c17 s h eq) (add 727 (c61 s h eq) (add 631 (c42 s h eq) (add 535 (c22 s h eq) (add 697 (c53 s h eq) (add 607 (c36 s h eq) (add 703 (c365 s h eq) (add 595 (c274 s h eq) (add 511 (c150 s h eq) (add 676 (c303 s h eq) (add 679 (c332 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c367 : Cut (present s) (2^691) (2^704 ||| 2^642 ||| 2^596) := propagate (add 516 (c19 s h eq) (add 648 (c45 s h eq) (add 522 (c20 s h eq) (add 405 (c8 s h eq) (add 534 (c21 s h eq) (add 537 (c24 s h eq) (add 540 (c25 s h eq) (add 417 (c9 s h eq) (add 546 (c26 s h eq) (add 552 (c27 s h eq) (add 681 (c46 s h eq) (add 426 (c10 s h eq) (add 684 (c49 s h eq) (add 558 (c28 s h eq) (add 696 (c52 s h eq) (add 441 (c11 s h eq) (add 699 (c55 s h eq) (add 705 (c56 s h eq) (add 708 (c57 s h eq) (add 585 (c29 s h eq) (add 591 (c32 s h eq) (add 720 (c58 s h eq) (add 2133 (c143 s h eq) (add 597 (c33 s h eq) (add 726 (c60 s h eq) (add 729 (c63 s h eq) (add 603 (c34 s h eq) (add 732 (c64 s h eq) (add 606 (c35 s h eq) (add 609 (c38 s h eq) (add 612 (c39 s h eq) (add 489 (c12 s h eq) (add 618 (c40 s h eq) (add 495 (c15 s h eq) (add 498 (c16 s h eq) (add 2037 (c142 s h eq) (add 630 (c41 s h eq) (add 633 (c44 s h eq) (add 2219 (c144 s h eq) (add 683 (c48 s h eq) (add 491 (c14 s h eq) (add 587 (c31 s h eq) (add 686 (c51 s h eq) (add 728 (c62 s h eq) (add 500 (c18 s h eq) (add 698 (c54 s h eq) (add 632 (c43 s h eq) (add 608 (c37 s h eq) (add 536 (c23 s h eq) (add 512 (c335 s h eq) (add 680 (c337 s h eq) (add 450 (c340 s h eq) (add 462 (c341 s h eq) (add 501 (c342 s h eq) (add 507 (c343 s h eq) (add 510 (c344 s h eq) (add 513 (c345 s h eq) (add 531 (c346 s h eq) (add 594 (c347 s h eq) (add 627 (c348 s h eq) (add 636 (c349 s h eq) (add 654 (c351 s h eq) (add 678 (c352 s h eq) (add 687 (c353 s h eq) (add 702 (c354 s h eq) (add 723 (c355 s h eq) (add 675 (c0 s h) (add 677 (c296 s h eq) (add 722 (c356 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c368 : Cut (present s) (2^512 ||| 2^1747) (2^691) := propagate (add 682 (c47 s h eq) (add 586 (c30 s h eq) (add 490 (c13 s h eq) (add 685 (c50 s h eq) (add 721 (c59 s h eq) (add 499 (c17 s h eq) (add 727 (c61 s h eq) (add 631 (c42 s h eq) (add 535 (c22 s h eq) (add 697 (c53 s h eq) (add 607 (c36 s h eq) (add 703 (c365 s h eq) (add 595 (c274 s h eq) (add 511 (c148 s h eq) (add 676 (c301 s h eq) (add 679 (c329 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c369 : Cut (present s) (2^677 ||| 2^1747) (2^691) := propagate (add 682 (c47 s h eq) (add 586 (c30 s h eq) (add 490 (c13 s h eq) (add 685 (c50 s h eq) (add 721 (c59 s h eq) (add 499 (c17 s h eq) (add 727 (c61 s h eq) (add 631 (c42 s h eq) (add 535 (c22 s h eq) (add 697 (c53 s h eq) (add 607 (c36 s h eq) (add 703 (c365 s h eq) (add 595 (c274 s h eq) (add 511 (c149 s h eq) (add 676 (c302 s h eq) (add 679 (c331 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c370 : Cut (present s) (2^843) (2^1034 ||| 2^941 ||| 2^833) := propagate (add 803 (c68 s h eq) (add 809 (c71 s h eq) (add 938 (c97 s h eq) (add 1037 (c116 s h eq) (add 2387 (c147 s h eq) (add 1013 (c110 s h eq) (add 851 (c80 s h eq) (add 989 (c104 s h eq) (add 917 (c90 s h eq) (add 854 (c83 s h eq) (add 827 (c75 s h eq) (add 845 (c191 s h eq) (add 848 (c192 s h eq) (add 893 (c193 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c371 : Cut (present s) (2^846) (2^1034 ||| 2^941 ||| 2^893 ||| 2^833) := propagate (add 803 (c68 s h eq) (add 809 (c71 s h eq) (add 938 (c97 s h eq) (add 1037 (c116 s h eq) (add 2387 (c147 s h eq) (add 1013 (c110 s h eq) (add 851 (c80 s h eq) (add 989 (c104 s h eq) (add 917 (c90 s h eq) (add 854 (c83 s h eq) (add 827 (c75 s h eq) (add 845 (c208 s h eq) (add 848 (c209 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c372 : Cut (present s) (2^722 ||| 2^1746) (2^1034 ||| 2^941 ||| 2^893) := propagate (add 801 (c66 s h eq) (add 807 (c69 s h eq) (add 936 (c95 s h eq) (add 1035 (c114 s h eq) (add 1032 (c112 s h eq) (add 849 (c78 s h eq) (add 1011 (c108 s h eq) (add 915 (c88 s h eq) (add 852 (c81 s h eq) (add 825 (c73 s h eq) (add 987 (c102 s h eq) (add 803 (c68 s h eq) (add 809 (c71 s h eq) (add 938 (c97 s h eq) (add 1037 (c116 s h eq) (add 2387 (c147 s h eq) (add 1013 (c110 s h eq) (add 851 (c80 s h eq) (add 989 (c104 s h eq) (add 917 (c90 s h eq) (add 854 (c83 s h eq) (add 827 (c75 s h eq) (add 833 (c203 s h eq) (add 843 (c370 s h eq) (add 939 (c172 s h eq) (add 855 (c171 s h eq) (add 831 (c217 s h eq) (add 846 (c371 s h eq) (add 891 (c3 s h) (add 845 (c195 s h eq) (add 848 (c196 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c373 : Cut (present s) (2^722 ||| 2^1746) (2^1034 ||| 2^941) := propagate (add 801 (c66 s h eq) (add 807 (c69 s h eq) (add 936 (c95 s h eq) (add 1035 (c114 s h eq) (add 1032 (c112 s h eq) (add 849 (c78 s h eq) (add 1011 (c108 s h eq) (add 915 (c88 s h eq) (add 852 (c81 s h eq) (add 825 (c73 s h eq) (add 987 (c102 s h eq) (add 939 (c172 s h eq) (add 855 (c171 s h eq) (add 831 (c217 s h eq) (add 833 (c203 s h eq) (add 843 (c370 s h eq) (add 893 (c372 s h eq) (add 891 (c197 s h eq) (add 846 (c210 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c374 : Cut (present s) (2^893) (2^939 ||| 2^855 ||| 2^843 ||| 2^831) := propagate (add 801 (c66 s h eq) (add 807 (c69 s h eq) (add 936 (c95 s h eq) (add 1035 (c114 s h eq) (add 1032 (c112 s h eq) (add 849 (c78 s h eq) (add 1011 (c108 s h eq) (add 915 (c88 s h eq) (add 852 (c81 s h eq) (add 825 (c73 s h eq) (add 987 (c102 s h eq) (add 891 (c197 s h eq) (add 846 (c210 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c375 : Cut (present s) (2^511) (2^723 ||| 2^687 ||| 2^678 ||| 2^654 ||| 2^642 ||| 2^636 ||| 2^627 ||| 2^594 ||| 2^531 ||| 2^513 ||| 2^501 ||| 2^450) := propagate (add 516 (c19 s h eq) (add 648 (c45 s h eq) (add 522 (c20 s h eq) (add 405 (c8 s h eq) (add 534 (c21 s h eq) (add 537 (c24 s h eq) (add 540 (c25 s h eq) (add 417 (c9 s h eq) (add 546 (c26 s h eq) (add 552 (c27 s h eq) (add 681 (c46 s h eq) (add 426 (c10 s h eq) (add 684 (c49 s h eq) (add 558 (c28 s h eq) (add 696 (c52 s h eq) (add 441 (c11 s h eq) (add 699 (c55 s h eq) (add 705 (c56 s h eq) (add 708 (c57 s h eq) (add 585 (c29 s h eq) (add 591 (c32 s h eq) (add 720 (c58 s h eq) (add 2133 (c143 s h eq) (add 597 (c33 s h eq) (add 726 (c60 s h eq) (add 729 (c63 s h eq) (add 603 (c34 s h eq) (add 732 (c64 s h eq) (add 606 (c35 s h eq) (add 609 (c38 s h eq) (add 612 (c39 s h eq) (add 489 (c12 s h eq) (add 618 (c40 s h eq) (add 495 (c15 s h eq) (add 498 (c16 s h eq) (add 2037 (c142 s h eq) (add 630 (c41 s h eq) (add 633 (c44 s h eq) (add 462 (c152 s h eq) (add 507 (c154 s h eq) (add 510 (c155 s h eq) (add 675 (c166 s h eq) (add 702 (c183 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c376 : Cut (present s) (2^1746 ||| 2^1747) (2^704) := propagate (add 2219 (c144 s h eq) (add 683 (c48 s h eq) (add 491 (c14 s h eq) (add 587 (c31 s h eq) (add 686 (c51 s h eq) (add 728 (c62 s h eq) (add 500 (c18 s h eq) (add 698 (c54 s h eq) (add 632 (c43 s h eq) (add 608 (c37 s h eq) (add 536 (c23 s h eq) (add 682 (c47 s h eq) (add 586 (c30 s h eq) (add 490 (c13 s h eq) (add 685 (c50 s h eq) (add 721 (c59 s h eq) (add 499 (c17 s h eq) (add 727 (c61 s h eq) (add 631 (c42 s h eq) (add 535 (c22 s h eq) (add 697 (c53 s h eq) (add 607 (c36 s h eq) (add 516 (c19 s h eq) (add 648 (c45 s h eq) (add 522 (c20 s h eq) (add 405 (c8 s h eq) (add 534 (c21 s h eq) (add 537 (c24 s h eq) (add 540 (c25 s h eq) (add 417 (c9 s h eq) (add 546 (c26 s h eq) (add 552 (c27 s h eq) (add 681 (c46 s h eq) (add 426 (c10 s h eq) (add 684 (c49 s h eq) (add 558 (c28 s h eq) (add 696 (c52 s h eq) (add 441 (c11 s h eq) (add 699 (c55 s h eq) (add 705 (c56 s h eq) (add 708 (c57 s h eq) (add 585 (c29 s h eq) (add 591 (c32 s h eq) (add 720 (c58 s h eq) (add 2133 (c143 s h eq) (add 597 (c33 s h eq) (add 726 (c60 s h eq) (add 729 (c63 s h eq) (add 603 (c34 s h eq) (add 732 (c64 s h eq) (add 606 (c35 s h eq) (add 609 (c38 s h eq) (add 612 (c39 s h eq) (add 489 (c12 s h eq) (add 618 (c40 s h eq) (add 495 (c15 s h eq) (add 498 (c16 s h eq) (add 2037 (c142 s h eq) (add 630 (c41 s h eq) (add 633 (c44 s h eq) (add 642 (c257 s h eq) (add 703 (c365 s h eq) (add 595 (c274 s h eq) (add 941 (c220 s h eq) (add 596 (c158 s h eq) (add 691 (c367 s h eq) (add 680 (c366 s h eq) (add 512 (c368 s h eq) (add 677 (c369 s h eq) (add 722 (c2 s h) (add 501 (c175 s h eq) (add 513 (c176 s h eq) (add 531 (c177 s h eq) (add 594 (c178 s h eq) (add 627 (c179 s h eq) (add 654 (c180 s h eq) (add 678 (c181 s h eq) (add 687 (c182 s h eq) (add 723 (c184 s h eq) (add 679 (c334 s h eq) (add 1034 (c373 s h eq) (add 450 (c198 s h eq) (add 636 (c212 s h eq) (add 511 (c375 s h eq) (add 676 (c1 s h) (add 462 (c304 s h eq) (add 507 (c306 s h eq) (add 510 (c307 s h eq) (add 675 (c311 s h eq) (add 702 (c328 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c377 : Cut (present s) (2^1746 ||| 2^1747) 0 := propagate (add 682 (c47 s h eq) (add 586 (c30 s h eq) (add 490 (c13 s h eq) (add 685 (c50 s h eq) (add 721 (c59 s h eq) (add 499 (c17 s h eq) (add 727 (c61 s h eq) (add 631 (c42 s h eq) (add 535 (c22 s h eq) (add 697 (c53 s h eq) (add 607 (c36 s h eq) (add 516 (c19 s h eq) (add 648 (c45 s h eq) (add 522 (c20 s h eq) (add 405 (c8 s h eq) (add 534 (c21 s h eq) (add 537 (c24 s h eq) (add 540 (c25 s h eq) (add 417 (c9 s h eq) (add 546 (c26 s h eq) (add 552 (c27 s h eq) (add 681 (c46 s h eq) (add 426 (c10 s h eq) (add 684 (c49 s h eq) (add 558 (c28 s h eq) (add 696 (c52 s h eq) (add 441 (c11 s h eq) (add 699 (c55 s h eq) (add 705 (c56 s h eq) (add 708 (c57 s h eq) (add 585 (c29 s h eq) (add 591 (c32 s h eq) (add 720 (c58 s h eq) (add 2133 (c143 s h eq) (add 597 (c33 s h eq) (add 726 (c60 s h eq) (add 729 (c63 s h eq) (add 603 (c34 s h eq) (add 732 (c64 s h eq) (add 606 (c35 s h eq) (add 609 (c38 s h eq) (add 612 (c39 s h eq) (add 489 (c12 s h eq) (add 618 (c40 s h eq) (add 495 (c15 s h eq) (add 498 (c16 s h eq) (add 2037 (c142 s h eq) (add 630 (c41 s h eq) (add 633 (c44 s h eq) (add 703 (c365 s h eq) (add 595 (c274 s h eq) (add 642 (c257 s h eq) (add 704 (c376 s h eq) (add 511 (c151 s h eq) (add 450 (c312 s h eq) (add 462 (c313 s h eq) (add 501 (c314 s h eq) (add 507 (c315 s h eq) (add 510 (c316 s h eq) (add 513 (c317 s h eq) (add 531 (c318 s h eq) (add 594 (c319 s h eq) (add 627 (c320 s h eq) (add 636 (c321 s h eq) (add 654 (c323 s h eq) (add 678 (c324 s h eq) (add 687 (c325 s h eq) (add 702 (c326 s h eq) (add 723 (c327 s h eq) (add 679 (c333 s h eq) (add 691 (c338 s h eq) (add 676 (c1 s h) (add 675 (c0 s h) (add 0 (c311 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c378 : Cut (present s) (2^594) (2^680 ||| 2^677 ||| 2^596 ||| 2^512) := propagate (add 2219 (c144 s h eq) (add 683 (c48 s h eq) (add 491 (c14 s h eq) (add 587 (c31 s h eq) (add 686 (c51 s h eq) (add 728 (c62 s h eq) (add 500 (c18 s h eq) (add 698 (c54 s h eq) (add 632 (c43 s h eq) (add 608 (c37 s h eq) (add 536 (c23 s h eq) (add 722 (c178 s h eq) (add 704 (c319 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c379 : Cut (present s) (2^843) (2^1034 ||| 2^941) := propagate (add 833 (c190 s h eq) (add 0 (c370 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c380 : Cut (present s) (2^450 ||| 2^833) (2^1746 ||| 2^1653) := propagate (add 1575 (c122 s h eq) (add 1578 (c124 s h eq) (add 1593 (c126 s h eq) (add 1602 (c128 s h eq) (add 1605 (c130 s h eq) (add 1737 (c136 s h eq) (add 1743 (c138 s h eq) (add 2133 (c143 s h eq) (add 1749 (c140 s h eq) (add 2037 (c142 s h eq) (add 1647 (c132 s h eq) (add 1650 (c134 s h eq) (add 1641 (c201 s h eq) (add 1581 (c189 s h eq) (add 1569 (c188 s h eq) (add 1557 (c199 s h eq) (add 1599 (c200 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c381 : Cut (present s) (2^450 ||| 2^1747) (2^691) := propagate (add 2219 (c144 s h eq) (add 683 (c48 s h eq) (add 491 (c14 s h eq) (add 587 (c31 s h eq) (add 686 (c51 s h eq) (add 728 (c62 s h eq) (add 500 (c18 s h eq) (add 698 (c54 s h eq) (add 632 (c43 s h eq) (add 608 (c37 s h eq) (add 536 (c23 s h eq) (add 801 (c66 s h eq) (add 807 (c69 s h eq) (add 936 (c95 s h eq) (add 1035 (c114 s h eq) (add 1032 (c112 s h eq) (add 849 (c78 s h eq) (add 1011 (c108 s h eq) (add 915 (c88 s h eq) (add 852 (c81 s h eq) (add 825 (c73 s h eq) (add 987 (c102 s h eq) (add 803 (c68 s h eq) (add 809 (c71 s h eq) (add 938 (c97 s h eq) (add 1037 (c116 s h eq) (add 2387 (c147 s h eq) (add 1013 (c110 s h eq) (add 851 (c80 s h eq) (add 989 (c104 s h eq) (add 917 (c90 s h eq) (add 854 (c83 s h eq) (add 827 (c75 s h eq) (add 677 (c369 s h eq) (add 512 (c368 s h eq) (add 680 (c366 s h eq) (add 1746 (c377 s h eq) (add 941 (c220 s h eq) (add 596 (c158 s h eq) (add 831 (c186 s h eq) (add 846 (c187 s h eq) (add 1034 (c198 s h eq) (add 704 (c312 s h eq) (add 722 (c2 s h) (add 855 (c171 s h eq) (add 939 (c172 s h eq) (add 843 (c379 s h eq) (add 891 (c3 s h) (add 845 (c195 s h eq) (add 848 (c196 s h eq) (add 1653 (c202 s h eq) (add 833 (c380 s h eq) (add 893 (c374 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c382 : Cut (present s) (2^1747) 44125239156276724827798239694805439567694064815016133284009361881224813631793972159178572771179043598997515631320905025383159787589273516979820500427295953506322351585171077064083995168971078347421696804767474695274496 := propagate (add 516 (c19 s h eq) (add 648 (c45 s h eq) (add 522 (c20 s h eq) (add 405 (c8 s h eq) (add 534 (c21 s h eq) (add 537 (c24 s h eq) (add 540 (c25 s h eq) (add 417 (c9 s h eq) (add 546 (c26 s h eq) (add 552 (c27 s h eq) (add 681 (c46 s h eq) (add 426 (c10 s h eq) (add 684 (c49 s h eq) (add 558 (c28 s h eq) (add 696 (c52 s h eq) (add 441 (c11 s h eq) (add 699 (c55 s h eq) (add 705 (c56 s h eq) (add 708 (c57 s h eq) (add 585 (c29 s h eq) (add 591 (c32 s h eq) (add 720 (c58 s h eq) (add 2133 (c143 s h eq) (add 597 (c33 s h eq) (add 726 (c60 s h eq) (add 729 (c63 s h eq) (add 603 (c34 s h eq) (add 732 (c64 s h eq) (add 606 (c35 s h eq) (add 609 (c38 s h eq) (add 612 (c39 s h eq) (add 489 (c12 s h eq) (add 618 (c40 s h eq) (add 495 (c15 s h eq) (add 498 (c16 s h eq) (add 2037 (c142 s h eq) (add 630 (c41 s h eq) (add 633 (c44 s h eq) (add 682 (c47 s h eq) (add 586 (c30 s h eq) (add 490 (c13 s h eq) (add 685 (c50 s h eq) (add 721 (c59 s h eq) (add 499 (c17 s h eq) (add 727 (c61 s h eq) (add 631 (c42 s h eq) (add 535 (c22 s h eq) (add 697 (c53 s h eq) (add 607 (c36 s h eq) (add 2219 (c144 s h eq) (add 683 (c48 s h eq) (add 491 (c14 s h eq) (add 587 (c31 s h eq) (add 686 (c51 s h eq) (add 728 (c62 s h eq) (add 500 (c18 s h eq) (add 698 (c54 s h eq) (add 632 (c43 s h eq) (add 608 (c37 s h eq) (add 536 (c23 s h eq) (add 450 (c381 s h eq) (add 596 (c158 s h eq) (add 680 (c366 s h eq) (add 512 (c368 s h eq) (add 677 (c369 s h eq) (add 594 (c378 s h eq) (add 703 (c365 s h eq) (add 595 (c274 s h eq) (add 511 (c375 s h eq) (add 462 (c0 s h) (add 676 (c304 s h eq) (add 704 (c313 s h eq) (add 679 (c1 s h) (add 722 (c2 s h) (add 0 (c334 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c383 : Cut (present s) (2^501) (2^680 ||| 2^677 ||| 2^596 ||| 2^512) := propagate (add 2219 (c144 s h eq) (add 683 (c48 s h eq) (add 491 (c14 s h eq) (add 587 (c31 s h eq) (add 686 (c51 s h eq) (add 728 (c62 s h eq) (add 500 (c18 s h eq) (add 698 (c54 s h eq) (add 632 (c43 s h eq) (add 608 (c37 s h eq) (add 536 (c23 s h eq) (add 722 (c175 s h eq) (add 704 (c314 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c384 : Cut (present s) (2^507 ||| 2^1747) (2^691 ||| 2^511) := propagate (add 682 (c47 s h eq) (add 586 (c30 s h eq) (add 490 (c13 s h eq) (add 685 (c50 s h eq) (add 721 (c59 s h eq) (add 499 (c17 s h eq) (add 727 (c61 s h eq) (add 631 (c42 s h eq) (add 535 (c22 s h eq) (add 697 (c53 s h eq) (add 607 (c36 s h eq) (add 2219 (c144 s h eq) (add 683 (c48 s h eq) (add 491 (c14 s h eq) (add 587 (c31 s h eq) (add 686 (c51 s h eq) (add 728 (c62 s h eq) (add 500 (c18 s h eq) (add 698 (c54 s h eq) (add 632 (c43 s h eq) (add 608 (c37 s h eq) (add 536 (c23 s h eq) (add 677 (c369 s h eq) (add 512 (c368 s h eq) (add 680 (c366 s h eq) (add 703 (c365 s h eq) (add 595 (c274 s h eq) (add 596 (c158 s h eq) (add 676 (c306 s h eq) (add 704 (c315 s h eq) (add 679 (c1 s h) (add 722 (c2 s h) (add 0 (c334 s h eq) (nil (present s))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c385 : Cut (present s) (2^1747) (2^723 ||| 2^702 ||| 2^691 ||| 2^687 ||| 2^678 ||| 2^675 ||| 2^654 ||| 2^642 ||| 2^636 ||| 2^627 ||| 2^531 ||| 2^513) := propagate (add 682 (c47 s h eq) (add 586 (c30 s h eq) (add 490 (c13 s h eq) (add 685 (c50 s h eq) (add 721 (c59 s h eq) (add 499 (c17 s h eq) (add 727 (c61 s h eq) (add 631 (c42 s h eq) (add 535 (c22 s h eq) (add 697 (c53 s h eq) (add 607 (c36 s h eq) (add 2219 (c144 s h eq) (add 683 (c48 s h eq) (add 491 (c14 s h eq) (add 587 (c31 s h eq) (add 686 (c51 s h eq) (add 728 (c62 s h eq) (add 500 (c18 s h eq) (add 698 (c54 s h eq) (add 632 (c43 s h eq) (add 608 (c37 s h eq) (add 536 (c23 s h eq) (add 596 (c158 s h eq) (add 680 (c366 s h eq) (add 512 (c368 s h eq) (add 677 (c369 s h eq) (add 501 (c383 s h eq) (add 450 (c381 s h eq) (add 594 (c378 s h eq) (add 703 (c365 s h eq) (add 595 (c274 s h eq) (add 511 (c375 s h eq) (add 507 (c384 s h eq) (add 510 (c382 s h eq) (add 676 (c307 s h eq) (add 704 (c316 s h eq) (add 679 (c1 s h) (add 722 (c2 s h) (add 0 (c334 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c386 : Cut (present s) (2^513) (2^680 ||| 2^677 ||| 2^596 ||| 2^512) := propagate (add 2219 (c144 s h eq) (add 683 (c48 s h eq) (add 491 (c14 s h eq) (add 587 (c31 s h eq) (add 686 (c51 s h eq) (add 728 (c62 s h eq) (add 500 (c18 s h eq) (add 698 (c54 s h eq) (add 632 (c43 s h eq) (add 608 (c37 s h eq) (add 536 (c23 s h eq) (add 722 (c176 s h eq) (add 704 (c317 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c387 : Cut (present s) (2^531) (2^680 ||| 2^677 ||| 2^596 ||| 2^512) := propagate (add 2219 (c144 s h eq) (add 683 (c48 s h eq) (add 491 (c14 s h eq) (add 587 (c31 s h eq) (add 686 (c51 s h eq) (add 728 (c62 s h eq) (add 500 (c18 s h eq) (add 698 (c54 s h eq) (add 632 (c43 s h eq) (add 608 (c37 s h eq) (add 536 (c23 s h eq) (add 722 (c177 s h eq) (add 704 (c318 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c388 : Cut (present s) (2^627) (2^680 ||| 2^677 ||| 2^596 ||| 2^512) := propagate (add 2219 (c144 s h eq) (add 683 (c48 s h eq) (add 491 (c14 s h eq) (add 587 (c31 s h eq) (add 686 (c51 s h eq) (add 728 (c62 s h eq) (add 500 (c18 s h eq) (add 698 (c54 s h eq) (add 632 (c43 s h eq) (add 608 (c37 s h eq) (add 536 (c23 s h eq) (add 722 (c179 s h eq) (add 704 (c320 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c389 : Cut (present s) (2^636 ||| 2^1747) (2^691) := propagate (add 2219 (c144 s h eq) (add 683 (c48 s h eq) (add 491 (c14 s h eq) (add 587 (c31 s h eq) (add 686 (c51 s h eq) (add 728 (c62 s h eq) (add 500 (c18 s h eq) (add 698 (c54 s h eq) (add 632 (c43 s h eq) (add 608 (c37 s h eq) (add 536 (c23 s h eq) (add 801 (c66 s h eq) (add 807 (c69 s h eq) (add 936 (c95 s h eq) (add 1035 (c114 s h eq) (add 1032 (c112 s h eq) (add 849 (c78 s h eq) (add 1011 (c108 s h eq) (add 915 (c88 s h eq) (add 852 (c81 s h eq) (add 825 (c73 s h eq) (add 987 (c102 s h eq) (add 803 (c68 s h eq) (add 809 (c71 s h eq) (add 938 (c97 s h eq) (add 1037 (c116 s h eq) (add 2387 (c147 s h eq) (add 1013 (c110 s h eq) (add 851 (c80 s h eq) (add 989 (c104 s h eq) (add 917 (c90 s h eq) (add 854 (c83 s h eq) (add 827 (c75 s h eq) (add 677 (c369 s h eq) (add 512 (c368 s h eq) (add 680 (c366 s h eq) (add 941 (c220 s h eq) (add 596 (c158 s h eq) (add 831 (c204 s h eq) (add 855 (c205 s h eq) (add 833 (c206 s h eq) (add 704 (c321 s h eq) (add 722 (c2 s h) (add 939 (c172 s h eq) (add 1034 (c212 s h eq) (add 843 (c379 s h eq) (add 893 (c374 s h eq) (add 846 (c371 s h eq) (add 891 (c3 s h) (add 845 (c195 s h eq) (add 848 (c196 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c390 : Cut (present s) (2^654) (2^680 ||| 2^677 ||| 2^596 ||| 2^512) := propagate (add 2219 (c144 s h eq) (add 683 (c48 s h eq) (add 491 (c14 s h eq) (add 587 (c31 s h eq) (add 686 (c51 s h eq) (add 728 (c62 s h eq) (add 500 (c18 s h eq) (add 698 (c54 s h eq) (add 632 (c43 s h eq) (add 608 (c37 s h eq) (add 536 (c23 s h eq) (add 722 (c180 s h eq) (add 704 (c323 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c391 : Cut (present s) (2^679) (2^680 ||| 2^677 ||| 2^596 ||| 2^512) := propagate (add 2219 (c144 s h eq) (add 683 (c48 s h eq) (add 491 (c14 s h eq) (add 587 (c31 s h eq) (add 686 (c51 s h eq) (add 728 (c62 s h eq) (add 500 (c18 s h eq) (add 698 (c54 s h eq) (add 632 (c43 s h eq) (add 608 (c37 s h eq) (add 536 (c23 s h eq) (add 704 (c333 s h eq) (add 722 (c334 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c392 : Cut (present s) (2^1747) (2^723 ||| 2^702 ||| 2^691 ||| 2^687 ||| 2^678 ||| 2^642) := propagate (add 682 (c47 s h eq) (add 586 (c30 s h eq) (add 490 (c13 s h eq) (add 685 (c50 s h eq) (add 721 (c59 s h eq) (add 499 (c17 s h eq) (add 727 (c61 s h eq) (add 631 (c42 s h eq) (add 535 (c22 s h eq) (add 697 (c53 s h eq) (add 607 (c36 s h eq) (add 596 (c158 s h eq) (add 680 (c366 s h eq) (add 512 (c368 s h eq) (add 677 (c369 s h eq) (add 679 (c391 s h eq) (add 654 (c390 s h eq) (add 636 (c389 s h eq) (add 627 (c388 s h eq) (add 531 (c387 s h eq) (add 513 (c386 s h eq) (add 501 (c383 s h eq) (add 450 (c381 s h eq) (add 594 (c378 s h eq) (add 703 (c365 s h eq) (add 595 (c274 s h eq) (add 675 (c385 s h eq) (add 511 (c375 s h eq) (add 676 (c311 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c393 : Cut (present s) (2^678) (2^680 ||| 2^677 ||| 2^596 ||| 2^512) := propagate (add 2219 (c144 s h eq) (add 683 (c48 s h eq) (add 491 (c14 s h eq) (add 587 (c31 s h eq) (add 686 (c51 s h eq) (add 728 (c62 s h eq) (add 500 (c18 s h eq) (add 698 (c54 s h eq) (add 632 (c43 s h eq) (add 608 (c37 s h eq) (add 536 (c23 s h eq) (add 722 (c181 s h eq) (add 704 (c324 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c394 : Cut (present s) (2^687) (2^680 ||| 2^677 ||| 2^596 ||| 2^512) := propagate (add 2219 (c144 s h eq) (add 683 (c48 s h eq) (add 491 (c14 s h eq) (add 587 (c31 s h eq) (add 686 (c51 s h eq) (add 728 (c62 s h eq) (add 500 (c18 s h eq) (add 698 (c54 s h eq) (add 632 (c43 s h eq) (add 608 (c37 s h eq) (add 536 (c23 s h eq) (add 722 (c182 s h eq) (add 704 (c325 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c395 : Cut (present s) (2^1747) (2^723 ||| 2^691 ||| 2^642) := propagate (add 682 (c47 s h eq) (add 586 (c30 s h eq) (add 490 (c13 s h eq) (add 685 (c50 s h eq) (add 721 (c59 s h eq) (add 499 (c17 s h eq) (add 727 (c61 s h eq) (add 631 (c42 s h eq) (add 535 (c22 s h eq) (add 697 (c53 s h eq) (add 607 (c36 s h eq) (add 2219 (c144 s h eq) (add 683 (c48 s h eq) (add 491 (c14 s h eq) (add 587 (c31 s h eq) (add 686 (c51 s h eq) (add 728 (c62 s h eq) (add 500 (c18 s h eq) (add 698 (c54 s h eq) (add 632 (c43 s h eq) (add 608 (c37 s h eq) (add 536 (c23 s h eq) (add 596 (c158 s h eq) (add 680 (c366 s h eq) (add 512 (c368 s h eq) (add 677 (c369 s h eq) (add 687 (c394 s h eq) (add 678 (c393 s h eq) (add 679 (c391 s h eq) (add 654 (c390 s h eq) (add 636 (c389 s h eq) (add 627 (c388 s h eq) (add 531 (c387 s h eq) (add 513 (c386 s h eq) (add 501 (c383 s h eq) (add 450 (c381 s h eq) (add 594 (c378 s h eq) (add 703 (c365 s h eq) (add 595 (c274 s h eq) (add 702 (c392 s h eq) (add 511 (c375 s h eq) (add 704 (c326 s h eq) (add 676 (c1 s h) (add 722 (c2 s h) (add 0 (c328 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c396 : Cut (present s) (2^723) (2^680 ||| 2^677 ||| 2^596 ||| 2^512) := propagate (add 2219 (c144 s h eq) (add 683 (c48 s h eq) (add 491 (c14 s h eq) (add 587 (c31 s h eq) (add 686 (c51 s h eq) (add 728 (c62 s h eq) (add 500 (c18 s h eq) (add 698 (c54 s h eq) (add 632 (c43 s h eq) (add 608 (c37 s h eq) (add 536 (c23 s h eq) (add 722 (c184 s h eq) (add 704 (c327 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c397 : Cut (present s) (2^722 ||| 2^891) (2^1034 ||| 2^941) := propagate (add 803 (c68 s h eq) (add 809 (c71 s h eq) (add 938 (c97 s h eq) (add 1037 (c116 s h eq) (add 2387 (c147 s h eq) (add 1013 (c110 s h eq) (add 851 (c80 s h eq) (add 989 (c104 s h eq) (add 917 (c90 s h eq) (add 854 (c83 s h eq) (add 827 (c75 s h eq) (add 901 (c86 s h eq) (add 904 (c87 s h eq) (add 1033 (c113 s h eq) (add 1036 (c115 s h eq) (add 1042 (c117 s h eq) (add 916 (c89 s h eq) (add 1045 (c118 s h eq) (add 790 (c65 s h eq) (add 919 (c91 s h eq) (add 922 (c92 s h eq) (add 925 (c93 s h eq) (add 928 (c94 s h eq) (add 802 (c67 s h eq) (add 808 (c70 s h eq) (add 937 (c96 s h eq) (add 811 (c72 s h eq) (add 2350 (c145 s h eq) (add 943 (c98 s h eq) (add 946 (c99 s h eq) (add 949 (c100 s h eq) (add 1081 (c119 s h eq) (add 826 (c74 s h eq) (add 1084 (c120 s h eq) (add 835 (c76 s h eq) (add 2374 (c146 s h eq) (add 838 (c77 s h eq) (add 970 (c101 s h eq) (add 1105 (c121 s h eq) (add 850 (c79 s h eq) (add 853 (c82 s h eq) (add 988 (c103 s h eq) (add 994 (c105 s h eq) (add 997 (c106 s h eq) (add 1000 (c107 s h eq) (add 874 (c84 s h eq) (add 880 (c85 s h eq) (add 1012 (c109 s h eq) (add 1018 (c111 s h eq) (add 976 (c248 s h eq) (add 859 (c207 s h eq) (add 814 (c185 s h eq) (add 845 (c195 s h eq) (add 848 (c196 s h eq) (add 893 (c197 s h eq) (add 844 (c242 s h eq) (add 847 (c243 s h eq) (add 892 (c244 s h eq) (add 895 (c245 s h eq) (add 898 (c246 s h eq) (add 940 (c247 s h eq) (add 991 (c249 s h eq) (add 1015 (c250 s h eq) (add 1060 (c255 s h eq) (add 833 (c5 s h) (add 832 (c251 s h eq) (add 1021 (c252 s h eq) (add 1024 (c253 s h eq) (add 1039 (c254 s h eq) (add 1108 (c256 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c398 : Cut (present s) (2^722 ||| 2^831 ||| 2^848) 0 := propagate (add 901 (c86 s h eq) (add 904 (c87 s h eq) (add 1033 (c113 s h eq) (add 1036 (c115 s h eq) (add 1042 (c117 s h eq) (add 916 (c89 s h eq) (add 1045 (c118 s h eq) (add 790 (c65 s h eq) (add 919 (c91 s h eq) (add 922 (c92 s h eq) (add 925 (c93 s h eq) (add 928 (c94 s h eq) (add 802 (c67 s h eq) (add 808 (c70 s h eq) (add 937 (c96 s h eq) (add 811 (c72 s h eq) (add 2350 (c145 s h eq) (add 943 (c98 s h eq) (add 946 (c99 s h eq) (add 949 (c100 s h eq) (add 1081 (c119 s h eq) (add 826 (c74 s h eq) (add 1084 (c120 s h eq) (add 835 (c76 s h eq) (add 2374 (c146 s h eq) (add 838 (c77 s h eq) (add 970 (c101 s h eq) (add 1105 (c121 s h eq) (add 850 (c79 s h eq) (add 853 (c82 s h eq) (add 988 (c103 s h eq) (add 994 (c105 s h eq) (add 997 (c106 s h eq) (add 1000 (c107 s h eq) (add 874 (c84 s h eq) (add 880 (c85 s h eq) (add 1012 (c109 s h eq) (add 1018 (c111 s h eq) (add 1024 (c229 s h eq) (add 1021 (c228 s h eq) (add 940 (c225 s h eq) (add 844 (c219 s h eq) (add 832 (c218 s h eq) (add 976 (c248 s h eq) (add 859 (c207 s h eq) (add 814 (c185 s h eq) (add 847 (c221 s h eq) (add 892 (c222 s h eq) (add 895 (c223 s h eq) (add 898 (c224 s h eq) (add 991 (c226 s h eq) (add 1015 (c227 s h eq) (add 1039 (c230 s h eq) (add 1060 (c231 s h eq) (add 1108 (c232 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c399 : Cut (present s) (2^722) (2^1034 ||| 2^941 ||| 2^846) := propagate (add 801 (c66 s h eq) (add 807 (c69 s h eq) (add 936 (c95 s h eq) (add 1035 (c114 s h eq) (add 1032 (c112 s h eq) (add 849 (c78 s h eq) (add 1011 (c108 s h eq) (add 915 (c88 s h eq) (add 852 (c81 s h eq) (add 825 (c73 s h eq) (add 987 (c102 s h eq) (add 803 (c68 s h eq) (add 809 (c71 s h eq) (add 938 (c97 s h eq) (add 1037 (c116 s h eq) (add 2387 (c147 s h eq) (add 1013 (c110 s h eq) (add 851 (c80 s h eq) (add 989 (c104 s h eq) (add 917 (c90 s h eq) (add 854 (c83 s h eq) (add 827 (c75 s h eq) (add 901 (c86 s h eq) (add 904 (c87 s h eq) (add 1033 (c113 s h eq) (add 1036 (c115 s h eq) (add 1042 (c117 s h eq) (add 916 (c89 s h eq) (add 1045 (c118 s h eq) (add 790 (c65 s h eq) (add 919 (c91 s h eq) (add 922 (c92 s h eq) (add 925 (c93 s h eq) (add 928 (c94 s h eq) (add 802 (c67 s h eq) (add 808 (c70 s h eq) (add 937 (c96 s h eq) (add 811 (c72 s h eq) (add 2350 (c145 s h eq) (add 943 (c98 s h eq) (add 946 (c99 s h eq) (add 949 (c100 s h eq) (add 1081 (c119 s h eq) (add 826 (c74 s h eq) (add 1084 (c120 s h eq) (add 835 (c76 s h eq) (add 2374 (c146 s h eq) (add 838 (c77 s h eq) (add 970 (c101 s h eq) (add 1105 (c121 s h eq) (add 850 (c79 s h eq) (add 853 (c82 s h eq) (add 988 (c103 s h eq) (add 994 (c105 s h eq) (add 997 (c106 s h eq) (add 1000 (c107 s h eq) (add 874 (c84 s h eq) (add 880 (c85 s h eq) (add 1012 (c109 s h eq) (add 1018 (c111 s h eq) (add 976 (c248 s h eq) (add 859 (c207 s h eq) (add 814 (c185 s h eq) (add 939 (c172 s h eq) (add 855 (c171 s h eq) (add 843 (c379 s h eq) (add 891 (c397 s h eq) (add 831 (c3 s h) (add 833 (c214 s h eq) (add 845 (c215 s h eq) (add 832 (c218 s h eq) (add 844 (c219 s h eq) (add 940 (c225 s h eq) (add 1021 (c228 s h eq) (add 1024 (c229 s h eq) (add 848 (c398 s h eq) (add 893 (c5 s h) (add 847 (c233 s h eq) (add 892 (c234 s h eq) (add 895 (c235 s h eq) (add 898 (c236 s h eq) (add 991 (c237 s h eq) (add 1015 (c238 s h eq) (add 1039 (c239 s h eq) (add 1060 (c240 s h eq) (add 1108 (c241 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c400 : Cut (present s) (2^1747) (2^691) := propagate (add 2219 (c144 s h eq) (add 683 (c48 s h eq) (add 491 (c14 s h eq) (add 587 (c31 s h eq) (add 686 (c51 s h eq) (add 728 (c62 s h eq) (add 500 (c18 s h eq) (add 698 (c54 s h eq) (add 632 (c43 s h eq) (add 608 (c37 s h eq) (add 536 (c23 s h eq) (add 801 (c66 s h eq) (add 807 (c69 s h eq) (add 936 (c95 s h eq) (add 1035 (c114 s h eq) (add 1032 (c112 s h eq) (add 849 (c78 s h eq) (add 1011 (c108 s h eq) (add 915 (c88 s h eq) (add 852 (c81 s h eq) (add 825 (c73 s h eq) (add 987 (c102 s h eq) (add 901 (c86 s h eq) (add 904 (c87 s h eq) (add 1033 (c113 s h eq) (add 1036 (c115 s h eq) (add 1042 (c117 s h eq) (add 916 (c89 s h eq) (add 1045 (c118 s h eq) (add 790 (c65 s h eq) (add 919 (c91 s h eq) (add 922 (c92 s h eq) (add 925 (c93 s h eq) (add 928 (c94 s h eq) (add 802 (c67 s h eq) (add 808 (c70 s h eq) (add 937 (c96 s h eq) (add 811 (c72 s h eq) (add 2350 (c145 s h eq) (add 943 (c98 s h eq) (add 946 (c99 s h eq) (add 949 (c100 s h eq) (add 1081 (c119 s h eq) (add 826 (c74 s h eq) (add 1084 (c120 s h eq) (add 835 (c76 s h eq) (add 2374 (c146 s h eq) (add 838 (c77 s h eq) (add 970 (c101 s h eq) (add 1105 (c121 s h eq) (add 850 (c79 s h eq) (add 853 (c82 s h eq) (add 988 (c103 s h eq) (add 994 (c105 s h eq) (add 997 (c106 s h eq) (add 1000 (c107 s h eq) (add 874 (c84 s h eq) (add 880 (c85 s h eq) (add 1012 (c109 s h eq) (add 1018 (c111 s h eq) (add 941 (c220 s h eq) (add 596 (c158 s h eq) (add 680 (c366 s h eq) (add 512 (c368 s h eq) (add 677 (c369 s h eq) (add 723 (c396 s h eq) (add 642 (c395 s h eq) (add 846 (c213 s h eq) (add 704 (c322 s h eq) (add 722 (c2 s h) (add 855 (c171 s h eq) (add 939 (c172 s h eq) (add 814 (c185 s h eq) (add 859 (c207 s h eq) (add 976 (c248 s h eq) (add 1034 (c399 s h eq) (add 843 (c194 s h eq) (add 831 (c216 s h eq) (add 832 (c259 s h eq) (add 844 (c260 s h eq) (add 898 (c261 s h eq) (add 991 (c262 s h eq) (add 1015 (c263 s h eq) (add 1021 (c264 s h eq) (add 1024 (c265 s h eq) (add 1039 (c266 s h eq) (add 1108 (c267 s h eq) (add 891 (c3 s h) (add 847 (c243 s h eq) (add 892 (c244 s h eq) (add 895 (c245 s h eq) (add 940 (c247 s h eq) (add 1060 (c255 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c401 : Cut (present s) (2^1747) 0 := propagate (add 596 (c158 s h eq) (add 691 (c400 s h eq) (add 704 (c338 s h eq) (add 642 (c350 s h eq) (add 0 (c367 s h eq) (nil (present s))))))) (by decide +kernel)
include s h eq in
private theorem c402 : Cut (present s) (2^676 ||| 2^722 ||| 2^1034) (2^702 ||| 2^642) := propagate (add 516 (c19 s h eq) (add 648 (c45 s h eq) (add 522 (c20 s h eq) (add 405 (c8 s h eq) (add 534 (c21 s h eq) (add 537 (c24 s h eq) (add 540 (c25 s h eq) (add 417 (c9 s h eq) (add 546 (c26 s h eq) (add 552 (c27 s h eq) (add 681 (c46 s h eq) (add 426 (c10 s h eq) (add 684 (c49 s h eq) (add 558 (c28 s h eq) (add 696 (c52 s h eq) (add 441 (c11 s h eq) (add 699 (c55 s h eq) (add 705 (c56 s h eq) (add 708 (c57 s h eq) (add 585 (c29 s h eq) (add 591 (c32 s h eq) (add 720 (c58 s h eq) (add 2133 (c143 s h eq) (add 597 (c33 s h eq) (add 726 (c60 s h eq) (add 729 (c63 s h eq) (add 603 (c34 s h eq) (add 732 (c64 s h eq) (add 606 (c35 s h eq) (add 609 (c38 s h eq) (add 612 (c39 s h eq) (add 489 (c12 s h eq) (add 618 (c40 s h eq) (add 495 (c15 s h eq) (add 498 (c16 s h eq) (add 2037 (c142 s h eq) (add 630 (c41 s h eq) (add 633 (c44 s h eq) (add 636 (c212 s h eq) (add 450 (c198 s h eq) (add 723 (c184 s h eq) (add 687 (c182 s h eq) (add 678 (c181 s h eq) (add 654 (c180 s h eq) (add 627 (c179 s h eq) (add 594 (c178 s h eq) (add 531 (c177 s h eq) (add 513 (c176 s h eq) (add 501 (c175 s h eq) (add 462 (c304 s h eq) (add 507 (c306 s h eq) (add 510 (c307 s h eq) (add 675 (c311 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c403 : Cut (present s) (2^703 ||| 2^722) (2^1570) := propagate (add 1576 (c123 s h eq) (add 1579 (c125 s h eq) (add 2350 (c145 s h eq) (add 1594 (c127 s h eq) (add 1603 (c129 s h eq) (add 1606 (c131 s h eq) (add 2374 (c146 s h eq) (add 1738 (c137 s h eq) (add 1744 (c139 s h eq) (add 1747 (c401 s h eq) (add 1750 (c141 s h eq) (add 1651 (c135 s h eq) (add 1648 (c133 s h eq) (add 1642 (c174 s h eq) (add 1582 (c173 s h eq) (add 1558 (c359 s h eq) (add 1600 (c362 s h eq) (add 1654 (c364 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c404 : Cut (present s) (2^722 ||| 2^1034) (2^704 ||| 2^642 ||| 2^596) := propagate (add 682 (c47 s h eq) (add 586 (c30 s h eq) (add 490 (c13 s h eq) (add 685 (c50 s h eq) (add 721 (c59 s h eq) (add 499 (c17 s h eq) (add 727 (c61 s h eq) (add 631 (c42 s h eq) (add 535 (c22 s h eq) (add 697 (c53 s h eq) (add 607 (c36 s h eq) (add 1570 (c258 s h eq) (add 703 (c403 s h eq) (add 636 (c212 s h eq) (add 450 (c198 s h eq) (add 679 (c334 s h eq) (add 595 (c271 s h eq) (add 723 (c184 s h eq) (add 687 (c182 s h eq) (add 678 (c181 s h eq) (add 654 (c180 s h eq) (add 627 (c179 s h eq) (add 594 (c178 s h eq) (add 531 (c177 s h eq) (add 513 (c176 s h eq) (add 501 (c175 s h eq) (add 511 (c375 s h eq) (add 691 (c367 s h eq) (add 676 (c1 s h) (add 702 (c328 s h eq) (add 0 (c402 s h eq) (nil (present s))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c405 : Cut (present s) (2^722 ||| 2^1034) (2^704 ||| 2^596) := propagate (add 801 (c66 s h eq) (add 807 (c69 s h eq) (add 936 (c95 s h eq) (add 1035 (c114 s h eq) (add 1032 (c112 s h eq) (add 849 (c78 s h eq) (add 1011 (c108 s h eq) (add 915 (c88 s h eq) (add 852 (c81 s h eq) (add 825 (c73 s h eq) (add 987 (c102 s h eq) (add 901 (c86 s h eq) (add 904 (c87 s h eq) (add 1033 (c113 s h eq) (add 1036 (c115 s h eq) (add 1042 (c117 s h eq) (add 916 (c89 s h eq) (add 1045 (c118 s h eq) (add 790 (c65 s h eq) (add 919 (c91 s h eq) (add 922 (c92 s h eq) (add 925 (c93 s h eq) (add 928 (c94 s h eq) (add 802 (c67 s h eq) (add 808 (c70 s h eq) (add 937 (c96 s h eq) (add 811 (c72 s h eq) (add 2350 (c145 s h eq) (add 943 (c98 s h eq) (add 946 (c99 s h eq) (add 949 (c100 s h eq) (add 1081 (c119 s h eq) (add 826 (c74 s h eq) (add 1084 (c120 s h eq) (add 835 (c76 s h eq) (add 2374 (c146 s h eq) (add 838 (c77 s h eq) (add 970 (c101 s h eq) (add 1105 (c121 s h eq) (add 850 (c79 s h eq) (add 853 (c82 s h eq) (add 988 (c103 s h eq) (add 994 (c105 s h eq) (add 997 (c106 s h eq) (add 1000 (c107 s h eq) (add 874 (c84 s h eq) (add 880 (c85 s h eq) (add 1012 (c109 s h eq) (add 1018 (c111 s h eq) (add 976 (c248 s h eq) (add 859 (c207 s h eq) (add 814 (c185 s h eq) (add 939 (c172 s h eq) (add 855 (c171 s h eq) (add 843 (c194 s h eq) (add 831 (c216 s h eq) (add 832 (c259 s h eq) (add 844 (c260 s h eq) (add 898 (c261 s h eq) (add 991 (c262 s h eq) (add 1015 (c263 s h eq) (add 1021 (c264 s h eq) (add 1039 (c266 s h eq) (add 1108 (c267 s h eq) (add 642 (c404 s h eq) (add 846 (c213 s h eq) (add 1024 (c265 s h eq) (add 891 (c3 s h) (add 847 (c243 s h eq) (add 892 (c244 s h eq) (add 895 (c245 s h eq) (add 940 (c247 s h eq) (add 1060 (c255 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c406 : Cut (present s) (2^722) (2^1034) := propagate (add 803 (c68 s h eq) (add 809 (c71 s h eq) (add 938 (c97 s h eq) (add 1037 (c116 s h eq) (add 2387 (c147 s h eq) (add 1013 (c110 s h eq) (add 851 (c80 s h eq) (add 989 (c104 s h eq) (add 917 (c90 s h eq) (add 854 (c83 s h eq) (add 827 (c75 s h eq) (add 682 (c47 s h eq) (add 586 (c30 s h eq) (add 490 (c13 s h eq) (add 685 (c50 s h eq) (add 721 (c59 s h eq) (add 499 (c17 s h eq) (add 727 (c61 s h eq) (add 631 (c42 s h eq) (add 535 (c22 s h eq) (add 697 (c53 s h eq) (add 607 (c36 s h eq) (add 516 (c19 s h eq) (add 648 (c45 s h eq) (add 522 (c20 s h eq) (add 405 (c8 s h eq) (add 534 (c21 s h eq) (add 537 (c24 s h eq) (add 540 (c25 s h eq) (add 417 (c9 s h eq) (add 546 (c26 s h eq) (add 552 (c27 s h eq) (add 681 (c46 s h eq) (add 426 (c10 s h eq) (add 684 (c49 s h eq) (add 558 (c28 s h eq) (add 696 (c52 s h eq) (add 441 (c11 s h eq) (add 699 (c55 s h eq) (add 705 (c56 s h eq) (add 708 (c57 s h eq) (add 585 (c29 s h eq) (add 591 (c32 s h eq) (add 720 (c58 s h eq) (add 2133 (c143 s h eq) (add 597 (c33 s h eq) (add 726 (c60 s h eq) (add 729 (c63 s h eq) (add 603 (c34 s h eq) (add 732 (c64 s h eq) (add 606 (c35 s h eq) (add 609 (c38 s h eq) (add 612 (c39 s h eq) (add 489 (c12 s h eq) (add 618 (c40 s h eq) (add 495 (c15 s h eq) (add 498 (c16 s h eq) (add 2037 (c142 s h eq) (add 630 (c41 s h eq) (add 633 (c44 s h eq) (add 679 (c334 s h eq) (add 595 (c271 s h eq) (add 941 (c211 s h eq) (add 723 (c184 s h eq) (add 687 (c182 s h eq) (add 678 (c181 s h eq) (add 654 (c180 s h eq) (add 627 (c179 s h eq) (add 594 (c178 s h eq) (add 531 (c177 s h eq) (add 513 (c176 s h eq) (add 501 (c175 s h eq) (add 846 (c399 s h eq) (add 450 (c187 s h eq) (add 845 (c208 s h eq) (add 848 (c209 s h eq) (add 893 (c210 s h eq) (add 642 (c213 s h eq) (add 691 (c339 s h eq) (add 833 (c5 s h) (add 636 (c206 s h eq) (add 703 (c358 s h eq) (add 511 (c375 s h eq) (add 676 (c1 s h) (add 462 (c304 s h eq) (add 507 (c306 s h eq) (add 510 (c307 s h eq) (add 675 (c311 s h eq) (add 702 (c328 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c407 : Cut (present s) (2^596 ||| 2^722) 0 := propagate (add 682 (c47 s h eq) (add 586 (c30 s h eq) (add 490 (c13 s h eq) (add 685 (c50 s h eq) (add 721 (c59 s h eq) (add 499 (c17 s h eq) (add 727 (c61 s h eq) (add 631 (c42 s h eq) (add 535 (c22 s h eq) (add 697 (c53 s h eq) (add 607 (c36 s h eq) (add 1034 (c406 s h eq) (add 1570 (c258 s h eq) (add 703 (c403 s h eq) (add 636 (c212 s h eq) (add 450 (c198 s h eq) (add 679 (c334 s h eq) (add 595 (c271 s h eq) (add 723 (c184 s h eq) (add 687 (c182 s h eq) (add 678 (c181 s h eq) (add 654 (c180 s h eq) (add 627 (c179 s h eq) (add 594 (c178 s h eq) (add 531 (c177 s h eq) (add 513 (c176 s h eq) (add 501 (c175 s h eq) (add 642 (c164 s h eq) (add 702 (c169 s h eq) (add 691 (c336 s h eq) (add 511 (c375 s h eq) (add 676 (c402 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c408 : Cut (present s) (2^722) 0 := propagate (add 682 (c47 s h eq) (add 586 (c30 s h eq) (add 490 (c13 s h eq) (add 685 (c50 s h eq) (add 721 (c59 s h eq) (add 499 (c17 s h eq) (add 727 (c61 s h eq) (add 631 (c42 s h eq) (add 535 (c22 s h eq) (add 697 (c53 s h eq) (add 607 (c36 s h eq) (add 595 (c271 s h eq) (add 679 (c334 s h eq) (add 1034 (c406 s h eq) (add 1570 (c258 s h eq) (add 703 (c403 s h eq) (add 596 (c407 s h eq) (add 704 (c405 s h eq) (add 511 (c151 s h eq) (add 642 (c322 s h eq) (add 702 (c326 s h eq) (add 691 (c338 s h eq) (add 676 (c1 s h) (add 0 (c402 s h eq) (nil (present s)))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c409 : Cut (present s) (2^704) (2^642 ||| 2^450) := propagate (add 682 (c47 s h eq) (add 586 (c30 s h eq) (add 490 (c13 s h eq) (add 685 (c50 s h eq) (add 721 (c59 s h eq) (add 499 (c17 s h eq) (add 727 (c61 s h eq) (add 631 (c42 s h eq) (add 535 (c22 s h eq) (add 697 (c53 s h eq) (add 607 (c36 s h eq) (add 516 (c19 s h eq) (add 648 (c45 s h eq) (add 522 (c20 s h eq) (add 405 (c8 s h eq) (add 534 (c21 s h eq) (add 537 (c24 s h eq) (add 540 (c25 s h eq) (add 417 (c9 s h eq) (add 546 (c26 s h eq) (add 552 (c27 s h eq) (add 681 (c46 s h eq) (add 426 (c10 s h eq) (add 684 (c49 s h eq) (add 558 (c28 s h eq) (add 696 (c52 s h eq) (add 441 (c11 s h eq) (add 699 (c55 s h eq) (add 705 (c56 s h eq) (add 708 (c57 s h eq) (add 585 (c29 s h eq) (add 591 (c32 s h eq) (add 720 (c58 s h eq) (add 2133 (c143 s h eq) (add 597 (c33 s h eq) (add 726 (c60 s h eq) (add 729 (c63 s h eq) (add 603 (c34 s h eq) (add 732 (c64 s h eq) (add 606 (c35 s h eq) (add 609 (c38 s h eq) (add 612 (c39 s h eq) (add 489 (c12 s h eq) (add 618 (c40 s h eq) (add 495 (c15 s h eq) (add 498 (c16 s h eq) (add 2037 (c142 s h eq) (add 630 (c41 s h eq) (add 633 (c44 s h eq) (add 511 (c151 s h eq) (add 595 (c270 s h eq) (add 462 (c313 s h eq) (add 501 (c314 s h eq) (add 507 (c315 s h eq) (add 510 (c316 s h eq) (add 513 (c317 s h eq) (add 531 (c318 s h eq) (add 594 (c319 s h eq) (add 627 (c320 s h eq) (add 636 (c321 s h eq) (add 654 (c323 s h eq) (add 678 (c324 s h eq) (add 687 (c325 s h eq) (add 702 (c326 s h eq) (add 723 (c327 s h eq) (add 679 (c333 s h eq) (add 691 (c338 s h eq) (add 703 (c357 s h eq) (add 676 (c1 s h) (add 675 (c0 s h) (add 0 (c311 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c410 : Cut (present s) (2^676) (2^642 ||| 2^450) := propagate (add 2219 (c144 s h eq) (add 722 (c408 s h eq) (add 683 (c48 s h eq) (add 491 (c14 s h eq) (add 587 (c31 s h eq) (add 686 (c51 s h eq) (add 728 (c62 s h eq) (add 500 (c18 s h eq) (add 698 (c54 s h eq) (add 632 (c43 s h eq) (add 608 (c37 s h eq) (add 536 (c23 s h eq) (add 516 (c19 s h eq) (add 648 (c45 s h eq) (add 522 (c20 s h eq) (add 405 (c8 s h eq) (add 534 (c21 s h eq) (add 537 (c24 s h eq) (add 540 (c25 s h eq) (add 417 (c9 s h eq) (add 546 (c26 s h eq) (add 552 (c27 s h eq) (add 681 (c46 s h eq) (add 426 (c10 s h eq) (add 684 (c49 s h eq) (add 558 (c28 s h eq) (add 696 (c52 s h eq) (add 441 (c11 s h eq) (add 699 (c55 s h eq) (add 705 (c56 s h eq) (add 708 (c57 s h eq) (add 585 (c29 s h eq) (add 591 (c32 s h eq) (add 720 (c58 s h eq) (add 2133 (c143 s h eq) (add 597 (c33 s h eq) (add 726 (c60 s h eq) (add 729 (c63 s h eq) (add 603 (c34 s h eq) (add 732 (c64 s h eq) (add 606 (c35 s h eq) (add 609 (c38 s h eq) (add 612 (c39 s h eq) (add 489 (c12 s h eq) (add 618 (c40 s h eq) (add 495 (c15 s h eq) (add 498 (c16 s h eq) (add 2037 (c142 s h eq) (add 630 (c41 s h eq) (add 633 (c44 s h eq) (add 704 (c409 s h eq) (add 512 (c301 s h eq) (add 677 (c302 s h eq) (add 680 (c303 s h eq) (add 462 (c304 s h eq) (add 501 (c305 s h eq) (add 507 (c306 s h eq) (add 510 (c307 s h eq) (add 513 (c308 s h eq) (add 531 (c309 s h eq) (add 627 (c310 s h eq) (add 675 (c311 s h eq) (add 596 (c2 s h) (add 594 (c161 s h eq) (add 636 (c163 s h eq) (add 654 (c165 s h eq) (add 678 (c167 s h eq) (add 687 (c168 s h eq) (add 702 (c169 s h eq) (add 723 (c170 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c411 : Cut (present s) (2^462 ||| 2^595) (2^704) := propagate (add 2219 (c144 s h eq) (add 722 (c408 s h eq) (add 683 (c48 s h eq) (add 491 (c14 s h eq) (add 587 (c31 s h eq) (add 686 (c51 s h eq) (add 728 (c62 s h eq) (add 500 (c18 s h eq) (add 698 (c54 s h eq) (add 632 (c43 s h eq) (add 608 (c37 s h eq) (add 536 (c23 s h eq) (add 680 (c269 s h eq) (add 596 (c268 s h eq) (add 512 (c275 s h eq) (add 677 (c289 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c412 : Cut (present s) (2^507 ||| 2^595) (2^704) := propagate (add 2219 (c144 s h eq) (add 722 (c408 s h eq) (add 683 (c48 s h eq) (add 491 (c14 s h eq) (add 587 (c31 s h eq) (add 686 (c51 s h eq) (add 728 (c62 s h eq) (add 500 (c18 s h eq) (add 698 (c54 s h eq) (add 632 (c43 s h eq) (add 608 (c37 s h eq) (add 536 (c23 s h eq) (add 680 (c269 s h eq) (add 596 (c268 s h eq) (add 512 (c276 s h eq) (add 677 (c290 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c413 : Cut (present s) (2^510 ||| 2^595) (2^704) := propagate (add 2219 (c144 s h eq) (add 722 (c408 s h eq) (add 683 (c48 s h eq) (add 491 (c14 s h eq) (add 587 (c31 s h eq) (add 686 (c51 s h eq) (add 728 (c62 s h eq) (add 500 (c18 s h eq) (add 698 (c54 s h eq) (add 632 (c43 s h eq) (add 608 (c37 s h eq) (add 536 (c23 s h eq) (add 680 (c269 s h eq) (add 596 (c268 s h eq) (add 512 (c277 s h eq) (add 677 (c291 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c414 : Cut (present s) 0 44125281237366288678775413147094237576980898185508492055632652732232658633803716410631930067628694221993493755334038265769278760569204272259541995920946520152755760262625687761475550782917879110875950667093778712494080 := propagate (add 682 (c47 s h eq) (add 586 (c30 s h eq) (add 490 (c13 s h eq) (add 685 (c50 s h eq) (add 721 (c59 s h eq) (add 499 (c17 s h eq) (add 727 (c61 s h eq) (add 631 (c42 s h eq) (add 535 (c22 s h eq) (add 697 (c53 s h eq) (add 607 (c36 s h eq) (add 516 (c19 s h eq) (add 648 (c45 s h eq) (add 522 (c20 s h eq) (add 405 (c8 s h eq) (add 534 (c21 s h eq) (add 537 (c24 s h eq) (add 540 (c25 s h eq) (add 417 (c9 s h eq) (add 546 (c26 s h eq) (add 552 (c27 s h eq) (add 681 (c46 s h eq) (add 426 (c10 s h eq) (add 684 (c49 s h eq) (add 558 (c28 s h eq) (add 696 (c52 s h eq) (add 441 (c11 s h eq) (add 699 (c55 s h eq) (add 705 (c56 s h eq) (add 708 (c57 s h eq) (add 585 (c29 s h eq) (add 591 (c32 s h eq) (add 720 (c58 s h eq) (add 2133 (c143 s h eq) (add 597 (c33 s h eq) (add 726 (c60 s h eq) (add 729 (c63 s h eq) (add 603 (c34 s h eq) (add 732 (c64 s h eq) (add 606 (c35 s h eq) (add 609 (c38 s h eq) (add 612 (c39 s h eq) (add 489 (c12 s h eq) (add 618 (c40 s h eq) (add 495 (c15 s h eq) (add 498 (c16 s h eq) (add 2037 (c142 s h eq) (add 630 (c41 s h eq) (add 633 (c44 s h eq) (add 2219 (c144 s h eq) (add 722 (c408 s h eq) (add 683 (c48 s h eq) (add 491 (c14 s h eq) (add 587 (c31 s h eq) (add 686 (c51 s h eq) (add 728 (c62 s h eq) (add 500 (c18 s h eq) (add 698 (c54 s h eq) (add 632 (c43 s h eq) (add 608 (c37 s h eq) (add 536 (c23 s h eq) (add 676 (c410 s h eq) (add 704 (c409 s h eq) (add 511 (c375 s h eq) (add 595 (c1 s h) (add 596 (c268 s h eq) (add 680 (c269 s h eq) (add 462 (c411 s h eq) (add 507 (c412 s h eq) (add 510 (c413 s h eq) (add 675 (c0 s h) (add 512 (c285 s h eq) (add 677 (c296 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c415 : Cut (present s) (2^594) (2^704 ||| 2^703 ||| 2^691 ||| 2^679 ||| 2^676) := propagate (add 682 (c47 s h eq) (add 586 (c30 s h eq) (add 490 (c13 s h eq) (add 685 (c50 s h eq) (add 721 (c59 s h eq) (add 499 (c17 s h eq) (add 727 (c61 s h eq) (add 631 (c42 s h eq) (add 535 (c22 s h eq) (add 697 (c53 s h eq) (add 607 (c36 s h eq) (add 2219 (c144 s h eq) (add 722 (c408 s h eq) (add 683 (c48 s h eq) (add 491 (c14 s h eq) (add 587 (c31 s h eq) (add 686 (c51 s h eq) (add 728 (c62 s h eq) (add 500 (c18 s h eq) (add 698 (c54 s h eq) (add 632 (c43 s h eq) (add 608 (c37 s h eq) (add 536 (c23 s h eq) (add 596 (c161 s h eq) (add 595 (c280 s h eq) (add 511 (c1 s h) (add 512 (c148 s h eq) (add 677 (c149 s h eq) (add 680 (c150 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c416 : Cut (present s) (2^501) (2^703 ||| 2^691 ||| 2^679 ||| 2^676) := propagate (add 682 (c47 s h eq) (add 586 (c30 s h eq) (add 490 (c13 s h eq) (add 685 (c50 s h eq) (add 721 (c59 s h eq) (add 499 (c17 s h eq) (add 727 (c61 s h eq) (add 631 (c42 s h eq) (add 535 (c22 s h eq) (add 697 (c53 s h eq) (add 607 (c36 s h eq) (add 511 (c153 s h eq) (add 595 (c273 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c417 : Cut (present s) (2^513) (2^703 ||| 2^691 ||| 2^679 ||| 2^676) := propagate (add 682 (c47 s h eq) (add 586 (c30 s h eq) (add 490 (c13 s h eq) (add 685 (c50 s h eq) (add 721 (c59 s h eq) (add 499 (c17 s h eq) (add 727 (c61 s h eq) (add 631 (c42 s h eq) (add 535 (c22 s h eq) (add 697 (c53 s h eq) (add 607 (c36 s h eq) (add 511 (c156 s h eq) (add 512 (c278 s h eq) (add 677 (c292 s h eq) (add 595 (c1 s h) (add 596 (c268 s h eq) (add 680 (c269 s h eq) (add 0 (c386 s h eq) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c418 : Cut (present s) (2^531) (2^704 ||| 2^703 ||| 2^691 ||| 2^679 ||| 2^676) := propagate (add 682 (c47 s h eq) (add 586 (c30 s h eq) (add 490 (c13 s h eq) (add 685 (c50 s h eq) (add 721 (c59 s h eq) (add 499 (c17 s h eq) (add 727 (c61 s h eq) (add 631 (c42 s h eq) (add 535 (c22 s h eq) (add 697 (c53 s h eq) (add 607 (c36 s h eq) (add 2219 (c144 s h eq) (add 722 (c408 s h eq) (add 683 (c48 s h eq) (add 491 (c14 s h eq) (add 587 (c31 s h eq) (add 686 (c51 s h eq) (add 728 (c62 s h eq) (add 500 (c18 s h eq) (add 698 (c54 s h eq) (add 632 (c43 s h eq) (add 608 (c37 s h eq) (add 536 (c23 s h eq) (add 511 (c157 s h eq) (add 596 (c160 s h eq) (add 512 (c279 s h eq) (add 677 (c293 s h eq) (add 595 (c1 s h) (add 680 (c2 s h) (add 0 (c269 s h eq) (nil (present s)))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c419 : Cut (present s) (2^680) (2^703 ||| 2^691 ||| 2^679 ||| 2^676) := propagate (add 682 (c47 s h eq) (add 586 (c30 s h eq) (add 490 (c13 s h eq) (add 685 (c50 s h eq) (add 721 (c59 s h eq) (add 499 (c17 s h eq) (add 727 (c61 s h eq) (add 631 (c42 s h eq) (add 535 (c22 s h eq) (add 697 (c53 s h eq) (add 607 (c36 s h eq) (add 511 (c150 s h eq) (add 595 (c269 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c420 : Cut (present s) (2^596) (2^723 ||| 2^703 ||| 2^702 ||| 2^691 ||| 2^687 ||| 2^679 ||| 2^678 ||| 2^654 ||| 2^642 ||| 2^450) := propagate (add 704 (c409 s h eq) (add 676 (c410 s h eq) (add 531 (c418 s h eq) (add 513 (c417 s h eq) (add 501 (c416 s h eq) (add 594 (c415 s h eq) (add 627 (c162 s h eq) (add 636 (c163 s h eq) (add 0 (c414 s h eq) (nil (present s))))))))))) (by decide +kernel)
include s h eq in
private theorem c421 : Cut (present s) (2^512) (2^723 ||| 2^703 ||| 2^702 ||| 2^691 ||| 2^687 ||| 2^679 ||| 2^678 ||| 2^654 ||| 2^642 ||| 2^450) := propagate (add 682 (c47 s h eq) (add 586 (c30 s h eq) (add 490 (c13 s h eq) (add 685 (c50 s h eq) (add 721 (c59 s h eq) (add 499 (c17 s h eq) (add 727 (c61 s h eq) (add 631 (c42 s h eq) (add 535 (c22 s h eq) (add 697 (c53 s h eq) (add 607 (c36 s h eq) (add 704 (c409 s h eq) (add 676 (c410 s h eq) (add 531 (c418 s h eq) (add 513 (c417 s h eq) (add 501 (c416 s h eq) (add 594 (c415 s h eq) (add 511 (c148 s h eq) (add 627 (c281 s h eq) (add 595 (c1 s h) (add 636 (c414 s h eq) (add 0 (c282 s h eq) (nil (present s)))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c422 : Cut (present s) 0 (2^723 ||| 2^703 ||| 2^702 ||| 2^691 ||| 2^687 ||| 2^679 ||| 2^678 ||| 2^654 ||| 2^642 ||| 2^450) := propagate (add 2219 (c144 s h eq) (add 722 (c408 s h eq) (add 683 (c48 s h eq) (add 491 (c14 s h eq) (add 587 (c31 s h eq) (add 686 (c51 s h eq) (add 728 (c62 s h eq) (add 500 (c18 s h eq) (add 698 (c54 s h eq) (add 632 (c43 s h eq) (add 608 (c37 s h eq) (add 536 (c23 s h eq) (add 682 (c47 s h eq) (add 586 (c30 s h eq) (add 490 (c13 s h eq) (add 685 (c50 s h eq) (add 721 (c59 s h eq) (add 499 (c17 s h eq) (add 727 (c61 s h eq) (add 631 (c42 s h eq) (add 535 (c22 s h eq) (add 697 (c53 s h eq) (add 607 (c36 s h eq) (add 676 (c410 s h eq) (add 680 (c419 s h eq) (add 704 (c409 s h eq) (add 531 (c418 s h eq) (add 513 (c417 s h eq) (add 501 (c416 s h eq) (add 594 (c415 s h eq) (add 596 (c420 s h eq) (add 512 (c421 s h eq) (add 677 (c2 s h) (add 511 (c149 s h eq) (add 627 (c294 s h eq) (add 595 (c1 s h) (add 636 (c414 s h eq) (add 0 (c282 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c423 : Cut (present s) (2^654) (2^680) := propagate (add 596 (c165 s h eq) (add 512 (c284 s h eq) (add 677 (c295 s h eq) (add 0 (c390 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c424 : Cut (present s) (2^678) (2^680) := propagate (add 596 (c167 s h eq) (add 512 (c286 s h eq) (add 677 (c297 s h eq) (add 0 (c393 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c425 : Cut (present s) (2^687) (2^680) := propagate (add 596 (c168 s h eq) (add 512 (c287 s h eq) (add 677 (c298 s h eq) (add 0 (c394 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c426 : Cut (present s) (2^702) (2^703 ||| 2^691 ||| 2^679 ||| 2^676) := propagate (add 682 (c47 s h eq) (add 586 (c30 s h eq) (add 490 (c13 s h eq) (add 685 (c50 s h eq) (add 721 (c59 s h eq) (add 499 (c17 s h eq) (add 727 (c61 s h eq) (add 631 (c42 s h eq) (add 535 (c22 s h eq) (add 697 (c53 s h eq) (add 607 (c36 s h eq) (add 511 (c183 s h eq) (add 595 (c299 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c427 : Cut (present s) 0 (2^703 ||| 2^691 ||| 2^679 ||| 2^642 ||| 2^450) := propagate (add 676 (c410 s h eq) (add 680 (c419 s h eq) (add 654 (c423 s h eq) (add 678 (c424 s h eq) (add 687 (c425 s h eq) (add 702 (c426 s h eq) (add 723 (c422 s h eq) (add 596 (c170 s h eq) (add 512 (c288 s h eq) (add 677 (c300 s h eq) (add 0 (c396 s h eq) (nil (present s))))))))))))) (by decide +kernel)
include s h eq in
private theorem c428 : Cut (present s) (2^679) 0 := propagate (add 512 (c329 s h eq) (add 596 (c330 s h eq) (add 677 (c331 s h eq) (add 680 (c332 s h eq) (add 0 (c391 s h eq) (nil (present s))))))) (by decide +kernel)
include s h eq in
private theorem c429 : Cut (present s) (2^703) (2^1570) := propagate (add 1576 (c123 s h eq) (add 1579 (c125 s h eq) (add 2350 (c145 s h eq) (add 1594 (c127 s h eq) (add 1603 (c129 s h eq) (add 1606 (c131 s h eq) (add 2374 (c146 s h eq) (add 1738 (c137 s h eq) (add 1744 (c139 s h eq) (add 1747 (c401 s h eq) (add 1750 (c141 s h eq) (add 1651 (c135 s h eq) (add 1648 (c133 s h eq) (add 1558 (c359 s h eq) (add 1582 (c361 s h eq) (add 1600 (c362 s h eq) (add 1642 (c363 s h eq) (add 1654 (c364 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c430 : Cut (present s) (2^676) (2^704 ||| 2^596) := propagate (add 2219 (c144 s h eq) (add 722 (c408 s h eq) (add 683 (c48 s h eq) (add 491 (c14 s h eq) (add 587 (c31 s h eq) (add 686 (c51 s h eq) (add 728 (c62 s h eq) (add 500 (c18 s h eq) (add 698 (c54 s h eq) (add 632 (c43 s h eq) (add 608 (c37 s h eq) (add 536 (c23 s h eq) (add 512 (c301 s h eq) (add 677 (c302 s h eq) (add 680 (c303 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c431 : Cut (present s) (2^595) (2^703 ||| 2^691) := propagate (add 679 (c428 s h eq) (add 450 (c272 s h eq) (add 642 (c283 s h eq) (add 0 (c427 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c432 : Cut (present s) 0 (2^704 ||| 2^703 ||| 2^691 ||| 2^596) := propagate (add 679 (c428 s h eq) (add 682 (c47 s h eq) (add 586 (c30 s h eq) (add 490 (c13 s h eq) (add 685 (c50 s h eq) (add 721 (c59 s h eq) (add 499 (c17 s h eq) (add 727 (c61 s h eq) (add 631 (c42 s h eq) (add 535 (c22 s h eq) (add 697 (c53 s h eq) (add 607 (c36 s h eq) (add 2219 (c144 s h eq) (add 722 (c408 s h eq) (add 683 (c48 s h eq) (add 491 (c14 s h eq) (add 587 (c31 s h eq) (add 686 (c51 s h eq) (add 728 (c62 s h eq) (add 500 (c18 s h eq) (add 698 (c54 s h eq) (add 632 (c43 s h eq) (add 608 (c37 s h eq) (add 536 (c23 s h eq) (add 595 (c431 s h eq) (add 676 (c430 s h eq) (add 680 (c419 s h eq) (add 511 (c1 s h) (add 512 (c148 s h eq) (add 677 (c149 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c433 : Cut (present s) (2^704) 0 := propagate (add 450 (c312 s h eq) (add 642 (c322 s h eq) (add 0 (c409 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c434 : Cut (present s) 0 (2^703 ||| 2^691) := propagate (add 679 (c428 s h eq) (add 704 (c433 s h eq) (add 596 (c432 s h eq) (add 450 (c159 s h eq) (add 642 (c164 s h eq) (add 0 (c427 s h eq) (nil (present s)))))))) (by decide +kernel)
include s h eq in
private theorem c435 : Cut (present s) (2^703) 0 := propagate (add 1570 (c360 s h eq) (add 0 (c429 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c436 : Cut (present s) 0 (2^691) := propagate (add 703 (c435 s h eq) (add 0 (c434 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c437 : Cut (present s) (2^596) 0 := propagate (add 691 (c436 s h eq) (add 0 (c336 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c438 : Cut (present s) (2^642) 0 := propagate (add 691 (c436 s h eq) (add 0 (c350 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c439 : Cut (present s) 0 0 := propagate (add 691 (c436 s h eq) (add 596 (c437 s h eq) (add 642 (c438 s h eq) (add 704 (c433 s h eq) (add 0 (c367 s h eq) (nil (present s))))))) (by decide +kernel)
include s h eq in
theorem close : False := c439 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch16x145
