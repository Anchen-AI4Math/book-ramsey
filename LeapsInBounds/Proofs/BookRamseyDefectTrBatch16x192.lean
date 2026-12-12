module
public import LeapsInBounds.Proofs.BookRamseyDefectTrColorCut
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch16x192
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {r d : Mat} (s : Layout r 16) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 17247767616)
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
private theorem c8 : Cut (present s) (2^426) 0 := oneCut s h eq 426 5134 (by decide +kernel)
include s h eq in
private theorem c9 : Cut (present s) (2^441) 0 := oneCut s h eq 441 5265 (by decide +kernel)
include s h eq in
private theorem c10 : Cut (present s) (2^450) 0 := oneCut s h eq 450 1040 (by decide +kernel)
include s h eq in
private theorem c11 : Cut (present s) (2^462) 0 := oneCut s h eq 462 5130 (by decide +kernel)
include s h eq in
private theorem c12 : Cut (present s) (2^495) 0 := oneCut s h eq 495 5253 (by decide +kernel)
include s h eq in
private theorem c13 : Cut (present s) (2^498) 0 := oneCut s h eq 498 5158 (by decide +kernel)
include s h eq in
private theorem c14 : Cut (present s) (2^499) 0 := oneCut s h eq 499 5158 (by decide +kernel)
include s h eq in
private theorem c15 : Cut (present s) (2^500) 0 := oneCut s h eq 500 5158 (by decide +kernel)
include s h eq in
private theorem c16 : Cut (present s) (2^510) 0 := oneCut s h eq 510 1032 (by decide +kernel)
include s h eq in
private theorem c17 : Cut (present s) (2^511) 0 := oneCut s h eq 511 1032 (by decide +kernel)
include s h eq in
private theorem c18 : Cut (present s) (2^512) 0 := oneCut s h eq 512 1032 (by decide +kernel)
include s h eq in
private theorem c19 : Cut (present s) (2^513) 0 := oneCut s h eq 513 1032 (by decide +kernel)
include s h eq in
private theorem c20 : Cut (present s) (2^516) 0 := oneCut s h eq 516 5156 (by decide +kernel)
include s h eq in
private theorem c21 : Cut (present s) (2^522) 0 := oneCut s h eq 522 4142 (by decide +kernel)
include s h eq in
private theorem c22 : Cut (present s) (2^534) 0 := oneCut s h eq 534 9278 (by decide +kernel)
include s h eq in
private theorem c23 : Cut (present s) (2^535) 0 := oneCut s h eq 535 9278 (by decide +kernel)
include s h eq in
private theorem c24 : Cut (present s) (2^536) 0 := oneCut s h eq 536 9278 (by decide +kernel)
include s h eq in
private theorem c25 : Cut (present s) (2^540) 0 := oneCut s h eq 540 1028 (by decide +kernel)
include s h eq in
private theorem c26 : Cut (present s) (2^546) 0 := oneCut s h eq 546 4150 (by decide +kernel)
include s h eq in
private theorem c27 : Cut (present s) (2^552) 0 := oneCut s h eq 552 5164 (by decide +kernel)
include s h eq in
private theorem c28 : Cut (present s) (2^558) 0 := oneCut s h eq 558 4154 (by decide +kernel)
include s h eq in
private theorem c29 : Cut (present s) (2^585) 0 := oneCut s h eq 585 5185 (by decide +kernel)
include s h eq in
private theorem c30 : Cut (present s) (2^586) 0 := oneCut s h eq 586 5185 (by decide +kernel)
include s h eq in
private theorem c31 : Cut (present s) (2^587) 0 := oneCut s h eq 587 5185 (by decide +kernel)
include s h eq in
private theorem c32 : Cut (present s) (2^591) 0 := oneCut s h eq 591 5185 (by decide +kernel)
include s h eq in
private theorem c33 : Cut (present s) (2^597) 0 := oneCut s h eq 597 5201 (by decide +kernel)
include s h eq in
private theorem c34 : Cut (present s) (2^603) 0 := oneCut s h eq 603 5185 (by decide +kernel)
include s h eq in
private theorem c35 : Cut (present s) (2^627) 0 := oneCut s h eq 627 5137 (by decide +kernel)
include s h eq in
private theorem c36 : Cut (present s) (2^630) 0 := oneCut s h eq 630 1040 (by decide +kernel)
include s h eq in
private theorem c37 : Cut (present s) (2^631) 0 := oneCut s h eq 631 1040 (by decide +kernel)
include s h eq in
private theorem c38 : Cut (present s) (2^632) 0 := oneCut s h eq 632 1040 (by decide +kernel)
include s h eq in
private theorem c39 : Cut (present s) (2^633) 0 := oneCut s h eq 633 1040 (by decide +kernel)
include s h eq in
private theorem c40 : Cut (present s) (2^636) 0 := oneCut s h eq 636 1040 (by decide +kernel)
include s h eq in
private theorem c41 : Cut (present s) (2^642) 0 := oneCut s h eq 642 4182 (by decide +kernel)
include s h eq in
private theorem c42 : Cut (present s) (2^654) 0 := oneCut s h eq 654 1040 (by decide +kernel)
include s h eq in
private theorem c43 : Cut (present s) (2^675) 0 := oneCut s h eq 675 5185 (by decide +kernel)
include s h eq in
private theorem c44 : Cut (present s) (2^676) 0 := oneCut s h eq 676 5185 (by decide +kernel)
include s h eq in
private theorem c45 : Cut (present s) (2^677) 0 := oneCut s h eq 677 5185 (by decide +kernel)
include s h eq in
private theorem c46 : Cut (present s) (2^684) 0 := oneCut s h eq 684 5412 (by decide +kernel)
include s h eq in
private theorem c47 : Cut (present s) (2^685) 0 := oneCut s h eq 685 5284 (by decide +kernel)
include s h eq in
private theorem c48 : Cut (present s) (2^686) 0 := oneCut s h eq 686 5284 (by decide +kernel)
include s h eq in
private theorem c49 : Cut (present s) (2^687) 0 := oneCut s h eq 687 5189 (by decide +kernel)
include s h eq in
private theorem c50 : Cut (present s) (2^691) 0 := oneCut s h eq 691 4198 (by decide +kernel)
include s h eq in
private theorem c51 : Cut (present s) (2^696) 0 := oneCut s h eq 696 5672 (by decide +kernel)
include s h eq in
private theorem c52 : Cut (present s) (2^697) 0 := oneCut s h eq 697 5672 (by decide +kernel)
include s h eq in
private theorem c53 : Cut (present s) (2^702) 0 := oneCut s h eq 702 1032 (by decide +kernel)
include s h eq in
private theorem c54 : Cut (present s) (2^703) 0 := oneCut s h eq 703 1032 (by decide +kernel)
include s h eq in
private theorem c55 : Cut (present s) (2^704) 0 := oneCut s h eq 704 1032 (by decide +kernel)
include s h eq in
private theorem c56 : Cut (present s) (2^705) 0 := oneCut s h eq 705 1032 (by decide +kernel)
include s h eq in
private theorem c57 : Cut (present s) (2^708) 0 := oneCut s h eq 708 5164 (by decide +kernel)
include s h eq in
private theorem c58 : Cut (present s) (2^723) 0 := oneCut s h eq 723 5185 (by decide +kernel)
include s h eq in
private theorem c59 : Cut (present s) (2^726) 0 := oneCut s h eq 726 1040 (by decide +kernel)
include s h eq in
private theorem c60 : Cut (present s) (2^727) 0 := oneCut s h eq 727 1040 (by decide +kernel)
include s h eq in
private theorem c61 : Cut (present s) (2^728) 0 := oneCut s h eq 728 1040 (by decide +kernel)
include s h eq in
private theorem c62 : Cut (present s) (2^729) 0 := oneCut s h eq 729 1040 (by decide +kernel)
include s h eq in
private theorem c63 : Cut (present s) (2^732) 0 := oneCut s h eq 732 4212 (by decide +kernel)
include s h eq in
private theorem c64 : Cut (present s) (2^811) 0 := oneCut s h eq 811 5134 (by decide +kernel)
include s h eq in
private theorem c65 : Cut (present s) (2^831) 0 := oneCut s h eq 831 5396 (by decide +kernel)
include s h eq in
private theorem c66 : Cut (present s) (2^833) 0 := oneCut s h eq 833 5396 (by decide +kernel)
include s h eq in
private theorem c67 : Cut (present s) (2^835) 0 := oneCut s h eq 835 5126 (by decide +kernel)
include s h eq in
private theorem c68 : Cut (present s) (2^838) 0 := oneCut s h eq 838 5142 (by decide +kernel)
include s h eq in
private theorem c69 : Cut (present s) (2^846) 0 := oneCut s h eq 846 1026 (by decide +kernel)
include s h eq in
private theorem c70 : Cut (present s) (2^847) 0 := oneCut s h eq 847 1026 (by decide +kernel)
include s h eq in
private theorem c71 : Cut (present s) (2^848) 0 := oneCut s h eq 848 1026 (by decide +kernel)
include s h eq in
private theorem c72 : Cut (present s) (2^849) 0 := oneCut s h eq 849 1026 (by decide +kernel)
include s h eq in
private theorem c73 : Cut (present s) (2^850) 0 := oneCut s h eq 850 1026 (by decide +kernel)
include s h eq in
private theorem c74 : Cut (present s) (2^851) 0 := oneCut s h eq 851 1026 (by decide +kernel)
include s h eq in
private theorem c75 : Cut (present s) (2^852) 0 := oneCut s h eq 852 5158 (by decide +kernel)
include s h eq in
private theorem c76 : Cut (present s) (2^853) 0 := oneCut s h eq 853 5158 (by decide +kernel)
include s h eq in
private theorem c77 : Cut (present s) (2^854) 0 := oneCut s h eq 854 5158 (by decide +kernel)
include s h eq in
private theorem c78 : Cut (present s) (2^859) 0 := oneCut s h eq 859 4126 (by decide +kernel)
include s h eq in
private theorem c79 : Cut (present s) (2^880) 0 := oneCut s h eq 880 5156 (by decide +kernel)
include s h eq in
private theorem c80 : Cut (present s) (2^891) 0 := oneCut s h eq 891 5416 (by decide +kernel)
include s h eq in
private theorem c81 : Cut (present s) (2^893) 0 := oneCut s h eq 893 5416 (by decide +kernel)
include s h eq in
private theorem c82 : Cut (present s) (2^895) 0 := oneCut s h eq 895 5130 (by decide +kernel)
include s h eq in
private theorem c83 : Cut (present s) (2^898) 0 := oneCut s h eq 898 5162 (by decide +kernel)
include s h eq in
private theorem c84 : Cut (present s) (2^901) 0 := oneCut s h eq 901 4396 (by decide +kernel)
include s h eq in
private theorem c85 : Cut (present s) (2^904) 0 := oneCut s h eq 904 4396 (by decide +kernel)
include s h eq in
private theorem c86 : Cut (present s) (2^919) 0 := oneCut s h eq 919 5158 (by decide +kernel)
include s h eq in
private theorem c87 : Cut (present s) (2^925) 0 := oneCut s h eq 925 4404 (by decide +kernel)
include s h eq in
private theorem c88 : Cut (present s) (2^928) 0 := oneCut s h eq 928 4404 (by decide +kernel)
include s h eq in
private theorem c89 : Cut (present s) (2^936) 0 := oneCut s h eq 936 5158 (by decide +kernel)
include s h eq in
private theorem c90 : Cut (present s) (2^937) 0 := oneCut s h eq 937 5158 (by decide +kernel)
include s h eq in
private theorem c91 : Cut (present s) (2^938) 0 := oneCut s h eq 938 5158 (by decide +kernel)
include s h eq in
private theorem c92 : Cut (present s) (2^943) 0 := oneCut s h eq 943 4154 (by decide +kernel)
include s h eq in
private theorem c93 : Cut (present s) (2^946) 0 := oneCut s h eq 946 4154 (by decide +kernel)
include s h eq in
private theorem c94 : Cut (present s) (2^949) 0 := oneCut s h eq 949 4156 (by decide +kernel)
include s h eq in
private theorem c95 : Cut (present s) (2^970) 0 := oneCut s h eq 970 5185 (by decide +kernel)
include s h eq in
private theorem c96 : Cut (present s) (2^976) 0 := oneCut s h eq 976 5185 (by decide +kernel)
include s h eq in
private theorem c97 : Cut (present s) (2^987) 0 := oneCut s h eq 987 5185 (by decide +kernel)
include s h eq in
private theorem c98 : Cut (present s) (2^988) 0 := oneCut s h eq 988 5185 (by decide +kernel)
include s h eq in
private theorem c99 : Cut (present s) (2^989) 0 := oneCut s h eq 989 5185 (by decide +kernel)
include s h eq in
private theorem c100 : Cut (present s) (2^994) 0 := oneCut s h eq 994 5187 (by decide +kernel)
include s h eq in
private theorem c101 : Cut (present s) (2^1011) 0 := oneCut s h eq 1011 1088 (by decide +kernel)
include s h eq in
private theorem c102 : Cut (present s) (2^1012) 0 := oneCut s h eq 1012 1088 (by decide +kernel)
include s h eq in
private theorem c103 : Cut (present s) (2^1013) 0 := oneCut s h eq 1013 1088 (by decide +kernel)
include s h eq in
private theorem c104 : Cut (present s) (2^1015) 0 := oneCut s h eq 1015 5186 (by decide +kernel)
include s h eq in
private theorem c105 : Cut (present s) (2^1018) 0 := oneCut s h eq 1018 1088 (by decide +kernel)
include s h eq in
private theorem c106 : Cut (present s) (2^1021) 0 := oneCut s h eq 1021 5204 (by decide +kernel)
include s h eq in
private theorem c107 : Cut (present s) (2^1024) 0 := oneCut s h eq 1024 4181 (by decide +kernel)
include s h eq in
private theorem c108 : Cut (present s) (2^1035) 0 := oneCut s h eq 1035 1088 (by decide +kernel)
include s h eq in
private theorem c109 : Cut (present s) (2^1036) 0 := oneCut s h eq 1036 1088 (by decide +kernel)
include s h eq in
private theorem c110 : Cut (present s) (2^1037) 0 := oneCut s h eq 1037 1088 (by decide +kernel)
include s h eq in
private theorem c111 : Cut (present s) (2^1039) 0 := oneCut s h eq 1039 1026 (by decide +kernel)
include s h eq in
private theorem c112 : Cut (present s) (2^1042) 0 := oneCut s h eq 1042 1026 (by decide +kernel)
include s h eq in
private theorem c113 : Cut (present s) (2^1045) 0 := oneCut s h eq 1045 5204 (by decide +kernel)
include s h eq in
private theorem c114 : Cut (present s) (2^1060) 0 := oneCut s h eq 1060 5185 (by decide +kernel)
include s h eq in
private theorem c115 : Cut (present s) (2^1081) 0 := oneCut s h eq 1081 5416 (by decide +kernel)
include s h eq in
private theorem c116 : Cut (present s) (2^1105) 0 := oneCut s h eq 1105 5488 (by decide +kernel)
include s h eq in
private theorem c117 : Cut (present s) (2^1108) 0 := oneCut s h eq 1108 1088 (by decide +kernel)
include s h eq in
private theorem c118 : Cut (present s) (2^1569) 0 := oneCut s h eq 1569 5642 (by decide +kernel)
include s h eq in
private theorem c119 : Cut (present s) (2^1570) 0 := oneCut s h eq 1570 5642 (by decide +kernel)
include s h eq in
private theorem c120 : Cut (present s) (2^1578) 0 := oneCut s h eq 1578 5162 (by decide +kernel)
include s h eq in
private theorem c121 : Cut (present s) (2^1579) 0 := oneCut s h eq 1579 5162 (by decide +kernel)
include s h eq in
private theorem c122 : Cut (present s) (2^1602) 0 := oneCut s h eq 1602 1040 (by decide +kernel)
include s h eq in
private theorem c123 : Cut (present s) (2^1603) 0 := oneCut s h eq 1603 1040 (by decide +kernel)
include s h eq in
private theorem c124 : Cut (present s) (2^1605) 0 := oneCut s h eq 1605 1040 (by decide +kernel)
include s h eq in
private theorem c125 : Cut (present s) (2^1606) 0 := oneCut s h eq 1606 1040 (by decide +kernel)
include s h eq in
private theorem c126 : Cut (present s) (2^1647) 0 := oneCut s h eq 1647 5668 (by decide +kernel)
include s h eq in
private theorem c127 : Cut (present s) (2^1648) 0 := oneCut s h eq 1648 5668 (by decide +kernel)
include s h eq in
private theorem c128 : Cut (present s) (2^1650) 0 := oneCut s h eq 1650 5158 (by decide +kernel)
include s h eq in
private theorem c129 : Cut (present s) (2^1651) 0 := oneCut s h eq 1651 5158 (by decide +kernel)
include s h eq in
private theorem c130 : Cut (present s) (2^1737) 0 := oneCut s h eq 1737 5185 (by decide +kernel)
include s h eq in
private theorem c131 : Cut (present s) (2^1738) 0 := oneCut s h eq 1738 5185 (by decide +kernel)
include s h eq in
private theorem c132 : Cut (present s) (2^1743) 0 := oneCut s h eq 1743 5185 (by decide +kernel)
include s h eq in
private theorem c133 : Cut (present s) (2^1744) 0 := oneCut s h eq 1744 5185 (by decide +kernel)
include s h eq in
private theorem c134 : Cut (present s) (2^1749) 0 := oneCut s h eq 1749 5201 (by decide +kernel)
include s h eq in
private theorem c135 : Cut (present s) (2^1750) 0 := oneCut s h eq 1750 5201 (by decide +kernel)
include s h eq in
private theorem c136 : Cut (present s) (2^2037) 0 := oneCut s h eq 2037 5164 (by decide +kernel)
include s h eq in
private theorem c137 : Cut (present s) (2^2133) 0 := oneCut s h eq 2133 1040 (by decide +kernel)
include s h eq in
private theorem c138 : Cut (present s) (2^2219) 0 := oneCut s h eq 2219 5201 (by decide +kernel)
include s h eq in
private theorem c139 : Cut (present s) (2^2350) 0 := oneCut s h eq 2350 5162 (by decide +kernel)
include s h eq in
private theorem c140 : Cut (present s) (2^2374) 0 := oneCut s h eq 2374 1040 (by decide +kernel)
include s h eq in
private theorem c141 : Cut (present s) (2^2387) 0 := oneCut s h eq 2387 1026 (by decide +kernel)
include s h eq in
private theorem c142 : Cut (present s) (2^490 ||| 2^491) 0 := pairCut s h eq 491 490 75504641 (by decide +kernel)
include s h eq in
private theorem c143 : Cut (present s) (2^490 ||| 2^596) 0 := pairCut s h eq 596 490 75502868 (by decide +kernel)
include s h eq in
private theorem c144 : Cut (present s) (2^490 ||| 2^680) 0 := pairCut s h eq 680 490 142617625 (by decide +kernel)
include s h eq in
private theorem c145 : Cut (present s) (2^490 ||| 2^683) 0 := pairCut s h eq 683 490 67181569 (by decide +kernel)
include s h eq in
private theorem c146 : Cut (present s) (2^490 ||| 2^722) 0 := pairCut s h eq 722 490 75502676 (by decide +kernel)
include s h eq in
private theorem c147 : Cut (present s) (2^417 ||| 2^490) 0 := pairCut s h eq 417 490 336272393 (by decide +kernel)
include s h eq in
private theorem c148 : Cut (present s) (2^489 ||| 2^490) 0 := pairCut s h eq 489 490 142613505 (by decide +kernel)
include s h eq in
private theorem c149 : Cut (present s) (2^490 ||| 2^501) 0 := pairCut s h eq 501 490 279318694 (by decide +kernel)
include s h eq in
private theorem c150 : Cut (present s) (2^490 ||| 2^531) 0 := pairCut s h eq 531 490 75504769 (by decide +kernel)
include s h eq in
private theorem c151 : Cut (present s) (2^490 ||| 2^537) 0 := pairCut s h eq 537 490 75504769 (by decide +kernel)
include s h eq in
private theorem c152 : Cut (present s) (2^608 ||| 2^803) 0 := pairCut s h eq 803 608 67247114 (by decide +kernel)
include s h eq in
private theorem c153 : Cut (present s) (2^608 ||| 2^809) 0 := pairCut s h eq 809 608 75502884 (by decide +kernel)
include s h eq in
private theorem c154 : Cut (present s) (2^608 ||| 2^941) 0 := pairCut s h eq 941 608 338302244 (by decide +kernel)
include s h eq in
private theorem c155 : Cut (present s) (2^608 ||| 2^801) 0 := pairCut s h eq 801 608 67247114 (by decide +kernel)
include s h eq in
private theorem c156 : Cut (present s) (2^608 ||| 2^807) 0 := pairCut s h eq 807 608 134747428 (by decide +kernel)
include s h eq in
private theorem c157 : Cut (present s) (2^608 ||| 2^855) 0 := pairCut s h eq 855 608 75502868 (by decide +kernel)
include s h eq in
private theorem c158 : Cut (present s) (2^608 ||| 2^939) 0 := pairCut s h eq 939 608 338302244 (by decide +kernel)
include s h eq in
private theorem c159 : Cut (present s) (2^490 ||| 2^1593) 0 := pairCut s h eq 1593 490 469964368 (by decide +kernel)
include s h eq in
private theorem c160 : Cut (present s) (2^490 ||| 2^1594) 0 := pairCut s h eq 1594 490 201332304 (by decide +kernel)
include s h eq in
private theorem c161 : Cut (present s) (2^490 ||| 2^1642) 0 := pairCut s h eq 1642 490 201333768 (by decide +kernel)
include s h eq in
private theorem c162 : Cut (present s) (2^490 ||| 2^681) 0 := pairCut s h eq 681 490 67181569 (by decide +kernel)
include s h eq in
private theorem c163 : Cut (present s) (2^801 ||| 2^827) 0 := pairCut s h eq 801 827 67247106 (by decide +kernel)
include s h eq in
private theorem c164 : Cut (present s) (2^807 ||| 2^827) 0 := pairCut s h eq 807 827 83892290 (by decide +kernel)
include s h eq in
private theorem c165 : Cut (present s) (2^825 ||| 2^827) 0 := pairCut s h eq 825 827 271323180 (by decide +kernel)
include s h eq in
private theorem c166 : Cut (present s) (2^827 ||| 2^843) 0 := pairCut s h eq 843 827 17826064 (by decide +kernel)
include s h eq in
private theorem c167 : Cut (present s) (2^827 ||| 2^855) 0 := pairCut s h eq 855 827 17826064 (by decide +kernel)
include s h eq in
private theorem c168 : Cut (present s) (2^827 ||| 2^915) 0 := pairCut s h eq 915 827 17826064 (by decide +kernel)
include s h eq in
private theorem c169 : Cut (present s) (2^827 ||| 2^1032) 0 := pairCut s h eq 1032 827 17826064 (by decide +kernel)
include s h eq in
private theorem c170 : Cut (present s) (2^801 ||| 2^845) 0 := pairCut s h eq 801 845 83896422 (by decide +kernel)
include s h eq in
private theorem c171 : Cut (present s) (2^807 ||| 2^845) 0 := pairCut s h eq 807 845 83895398 (by decide +kernel)
include s h eq in
private theorem c172 : Cut (present s) (2^825 ||| 2^845) 0 := pairCut s h eq 825 845 17826064 (by decide +kernel)
include s h eq in
private theorem c173 : Cut (present s) (2^843 ||| 2^845) 0 := pairCut s h eq 843 845 1572888 (by decide +kernel)
include s h eq in
private theorem c174 : Cut (present s) (2^845 ||| 2^855) 0 := pairCut s h eq 855 845 1572888 (by decide +kernel)
include s h eq in
private theorem c175 : Cut (present s) (2^845 ||| 2^915) 0 := pairCut s h eq 915 845 17826064 (by decide +kernel)
include s h eq in
private theorem c176 : Cut (present s) (2^845 ||| 2^1032) 0 := pairCut s h eq 1032 845 1572888 (by decide +kernel)
include s h eq in
private theorem c177 : Cut (present s) (2^801 ||| 2^917) 0 := pairCut s h eq 801 917 83891210 (by decide +kernel)
include s h eq in
private theorem c178 : Cut (present s) (2^825 ||| 2^917) 0 := pairCut s h eq 825 917 17826064 (by decide +kernel)
include s h eq in
private theorem c179 : Cut (present s) (2^843 ||| 2^917) 0 := pairCut s h eq 843 917 17826064 (by decide +kernel)
include s h eq in
private theorem c180 : Cut (present s) (2^855 ||| 2^917) 0 := pairCut s h eq 855 917 17826064 (by decide +kernel)
include s h eq in
private theorem c181 : Cut (present s) (2^915 ||| 2^917) 0 := pairCut s h eq 915 917 17826064 (by decide +kernel)
include s h eq in
private theorem c182 : Cut (present s) (2^917 ||| 2^939) 0 := pairCut s h eq 939 917 17826064 (by decide +kernel)
include s h eq in
private theorem c183 : Cut (present s) (2^917 ||| 2^1032) 0 := pairCut s h eq 1032 917 17826064 (by decide +kernel)
include s h eq in
private theorem c184 : Cut (present s) (2^807 ||| 2^1034) 0 := pairCut s h eq 807 1034 83892290 (by decide +kernel)
include s h eq in
private theorem c185 : Cut (present s) (2^825 ||| 2^1034) 0 := pairCut s h eq 825 1034 17826064 (by decide +kernel)
include s h eq in
private theorem c186 : Cut (present s) (2^843 ||| 2^1034) 0 := pairCut s h eq 843 1034 1572888 (by decide +kernel)
include s h eq in
private theorem c187 : Cut (present s) (2^855 ||| 2^1034) 0 := pairCut s h eq 855 1034 1572888 (by decide +kernel)
include s h eq in
private theorem c188 : Cut (present s) (2^915 ||| 2^1034) 0 := pairCut s h eq 915 1034 17826064 (by decide +kernel)
include s h eq in
private theorem c189 : Cut (present s) (2^1032 ||| 2^1034) 0 := pairCut s h eq 1032 1034 1572888 (by decide +kernel)
include s h eq in
private theorem c190 : Cut (present s) (2^698 ||| 2^941) 0 := pairCut s h eq 941 698 2621480 (by decide +kernel)
include s h eq in
private theorem c191 : Cut (present s) (2^698 ||| 2^855) 0 := pairCut s h eq 855 698 75502868 (by decide +kernel)
include s h eq in
private theorem c192 : Cut (present s) (2^698 ||| 2^939) 0 := pairCut s h eq 939 698 2621480 (by decide +kernel)
include s h eq in
private theorem c193 : Cut (present s) (2^698 ||| 2^1600) 0 := pairCut s h eq 1600 698 75502613 (by decide +kernel)
include s h eq in
private theorem c194 : Cut (present s) (2^405 ||| 2^698) 0 := pairCut s h eq 405 698 75503656 (by decide +kernel)
include s h eq in
private theorem c195 : Cut (present s) (2^507 ||| 2^698) 0 := pairCut s h eq 507 698 2621480 (by decide +kernel)
include s h eq in
private theorem c196 : Cut (present s) (2^594 ||| 2^698) 0 := pairCut s h eq 594 698 142611473 (by decide +kernel)
include s h eq in
private theorem c197 : Cut (present s) (2^609 ||| 2^698) 0 := pairCut s h eq 609 698 67640329 (by decide +kernel)
include s h eq in
private theorem c198 : Cut (present s) (2^490 ||| 2^618) 0 := pairCut s h eq 618 490 75502620 (by decide +kernel)
include s h eq in
private theorem c199 : Cut (present s) (2^648 ||| 2^698) 0 := pairCut s h eq 648 698 341316824 (by decide +kernel)
include s h eq in
private theorem c200 : Cut (present s) (2^678 ||| 2^698) 0 := pairCut s h eq 678 698 142617625 (by decide +kernel)
include s h eq in
private theorem c201 : Cut (present s) (2^698 ||| 2^699) 0 := pairCut s h eq 699 698 2621480 (by decide +kernel)
include s h eq in
private theorem c202 : Cut (present s) (2^490 ||| 2^720) 0 := pairCut s h eq 720 490 142611540 (by decide +kernel)
include s h eq in
private theorem c203 : Cut (present s) (2^606 ||| 2^803) 0 := pairCut s h eq 803 606 67247114 (by decide +kernel)
include s h eq in
private theorem c204 : Cut (present s) (2^606 ||| 2^809) 0 := pairCut s h eq 809 606 75502884 (by decide +kernel)
include s h eq in
private theorem c205 : Cut (present s) (2^606 ||| 2^801) 0 := pairCut s h eq 801 606 67247114 (by decide +kernel)
include s h eq in
private theorem c206 : Cut (present s) (2^606 ||| 2^807) 0 := pairCut s h eq 807 606 134747428 (by decide +kernel)
include s h eq in
private theorem c207 : Cut (present s) (2^698 ||| 2^814) 0 := pairCut s h eq 814 698 338302214 (by decide +kernel)
include s h eq in
private theorem c208 : Cut (present s) (2^803 ||| 2^825) 0 := pairCut s h eq 803 825 67247106 (by decide +kernel)
include s h eq in
private theorem c209 : Cut (present s) (2^809 ||| 2^825) 0 := pairCut s h eq 809 825 83892290 (by decide +kernel)
include s h eq in
private theorem c210 : Cut (present s) (2^803 ||| 2^843) 0 := pairCut s h eq 803 843 83896422 (by decide +kernel)
include s h eq in
private theorem c211 : Cut (present s) (2^809 ||| 2^843) 0 := pairCut s h eq 809 843 83895398 (by decide +kernel)
include s h eq in
private theorem c212 : Cut (present s) (2^803 ||| 2^915) 0 := pairCut s h eq 803 915 83891210 (by decide +kernel)
include s h eq in
private theorem c213 : Cut (present s) (2^807 ||| 2^1575) 0 := pairCut s h eq 807 1575 201333792 (by decide +kernel)
include s h eq in
private theorem c214 : Cut (present s) (2^1575 ||| 2^1654) 0 := pairCut s h eq 1654 1575 338433580 (by decide +kernel)
include s h eq in
private theorem c215 : Cut (present s) (2^698 ||| 2^832) 0 := pairCut s h eq 832 698 75502613 (by decide +kernel)
include s h eq in
private theorem c216 : Cut (present s) (2^1032 ||| 2^1558) 0 := pairCut s h eq 1032 1558 100668752 (by decide +kernel)
include s h eq in
private theorem c217 : Cut (present s) (2^801 ||| 2^803) 0 := pairCut s h eq 803 801 67245322 (by decide +kernel)
include s h eq in
private theorem c218 : Cut (present s) (2^790 ||| 2^801) 0 := pairCut s h eq 790 801 83893506 (by decide +kernel)
include s h eq in
private theorem c219 : Cut (present s) (2^801 ||| 2^802) 0 := pairCut s h eq 802 801 67246346 (by decide +kernel)
include s h eq in
private theorem c220 : Cut (present s) (2^801 ||| 2^826) 0 := pairCut s h eq 826 801 67247106 (by decide +kernel)
include s h eq in
private theorem c221 : Cut (present s) (2^801 ||| 2^844) 0 := pairCut s h eq 844 801 151004262 (by decide +kernel)
include s h eq in
private theorem c222 : Cut (present s) (2^801 ||| 2^874) 0 := pairCut s h eq 874 801 83893506 (by decide +kernel)
include s h eq in
private theorem c223 : Cut (present s) (2^801 ||| 2^916) 0 := pairCut s h eq 916 801 151001098 (by decide +kernel)
include s h eq in
private theorem c224 : Cut (present s) (2^801 ||| 2^922) 0 := pairCut s h eq 922 801 67247362 (by decide +kernel)
include s h eq in
private theorem c225 : Cut (present s) (2^940 ||| 2^1558) 0 := pairCut s h eq 940 1558 288887096 (by decide +kernel)
include s h eq in
private theorem c226 : Cut (present s) (2^801 ||| 2^991) 0 := pairCut s h eq 991 801 67245322 (by decide +kernel)
include s h eq in
private theorem c227 : Cut (present s) (2^490 ||| 2^801 ||| 2^809 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {490,801,809,1557,1558} {4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c228 : Cut (present s) (2^612 ||| 2^809 ||| 2^1575) 0 := manyCut s h eq {612,809,1575} {2,3} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c229 : Cut (present s) (2^801 ||| 2^1581) 0 := pairCut s h eq 1581 801 67640330 (by decide +kernel)
include s h eq in
private theorem c230 : Cut (present s) (2^801 ||| 2^1593) 0 := pairCut s h eq 1593 801 134354512 (by decide +kernel)
include s h eq in
private theorem c231 : Cut (present s) (2^809 ||| 2^1599) 0 := pairCut s h eq 1599 809 336926288 (by decide +kernel)
include s h eq in
private theorem c232 : Cut (present s) (2^490 ||| 2^801 ||| 2^1641) 0 := manyCut s h eq {490,801,1641} {2,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c233 : Cut (present s) (2^801 ||| 2^1653) 0 := pairCut s h eq 1653 801 83891748 (by decide +kernel)
include s h eq in
private theorem c234 : Cut (present s) (2^1034 ||| 2^1599) 0 := pairCut s h eq 1599 1034 68163650 (by decide +kernel)
include s h eq in
private theorem c235 : Cut (present s) (2^801 ||| 2^1746) 0 := pairCut s h eq 1746 801 83891792 (by decide +kernel)
include s h eq in
private theorem c236 : Cut (present s) (2^808 ||| 2^1034) 0 := pairCut s h eq 808 1034 151001154 (by decide +kernel)
include s h eq in
private theorem c237 : Cut (present s) (2^826 ||| 2^1034) 0 := pairCut s h eq 826 1034 17826064 (by decide +kernel)
include s h eq in
private theorem c238 : Cut (present s) (2^916 ||| 2^1034) 0 := pairCut s h eq 916 1034 17826064 (by decide +kernel)
include s h eq in
private theorem c239 : Cut (present s) (2^922 ||| 2^1034) 0 := pairCut s h eq 922 1034 17826064 (by decide +kernel)
include s h eq in
private theorem c240 : Cut (present s) (2^997 ||| 2^1034) 0 := pairCut s h eq 997 1034 83897382 (by decide +kernel)
include s h eq in
private theorem c241 : Cut (present s) (2^612 ||| 2^1000 ||| 2^1034) 0 := manyCut s h eq {612,1000,1034} {2,3,4,6} {1} 1 (by decide +kernel)
include s h eq in
private theorem c242 : Cut (present s) (2^807 ||| 2^809) 0 := pairCut s h eq 809 807 17039620 (by decide +kernel)
include s h eq in
private theorem c243 : Cut (present s) (2^612 ||| 2^807 ||| 2^1581) 0 := manyCut s h eq {612,807,1581} {2,3} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c244 : Cut (present s) (2^807 ||| 2^1599) 0 := pairCut s h eq 1599 807 336926288 (by decide +kernel)
include s h eq in
private theorem c245 : Cut (present s) (2^790 ||| 2^807) 0 := pairCut s h eq 790 807 17039620 (by decide +kernel)
include s h eq in
private theorem c246 : Cut (present s) (2^807 ||| 2^808) 0 := pairCut s h eq 808 807 17039620 (by decide +kernel)
include s h eq in
private theorem c247 : Cut (present s) (2^490 ||| 2^803 ||| 2^807 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {490,803,807,1557,1558} {4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c248 : Cut (present s) (2^490 ||| 2^803 ||| 2^1641) 0 := manyCut s h eq {490,803,1641} {2,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c249 : Cut (present s) (2^807 ||| 2^1653) 0 := pairCut s h eq 1653 807 338435364 (by decide +kernel)
include s h eq in
private theorem c250 : Cut (present s) (2^807 ||| 2^1746) 0 := pairCut s h eq 1746 807 83891792 (by decide +kernel)
include s h eq in
private theorem c251 : Cut (present s) (2^802 ||| 2^917) 0 := pairCut s h eq 802 917 151000074 (by decide +kernel)
include s h eq in
private theorem c252 : Cut (present s) (2^814 ||| 2^917) 0 := pairCut s h eq 814 917 83891214 (by decide +kernel)
include s h eq in
private theorem c253 : Cut (present s) (2^826 ||| 2^917) 0 := pairCut s h eq 826 917 17826064 (by decide +kernel)
include s h eq in
private theorem c254 : Cut (present s) (2^832 ||| 2^917) 0 := pairCut s h eq 832 917 17826064 (by decide +kernel)
include s h eq in
private theorem c255 : Cut (present s) (2^844 ||| 2^917) 0 := pairCut s h eq 844 917 17826064 (by decide +kernel)
include s h eq in
private theorem c256 : Cut (present s) (2^874 ||| 2^917) 0 := pairCut s h eq 874 917 18874656 (by decide +kernel)
include s h eq in
private theorem c257 : Cut (present s) (2^892 ||| 2^917) 0 := pairCut s h eq 892 917 18874656 (by decide +kernel)
include s h eq in
private theorem c258 : Cut (present s) (2^916 ||| 2^917) 0 := pairCut s h eq 916 917 17826064 (by decide +kernel)
include s h eq in
private theorem c259 : Cut (present s) (2^917 ||| 2^922) 0 := pairCut s h eq 922 917 17826064 (by decide +kernel)
include s h eq in
private theorem c260 : Cut (present s) (2^917 ||| 2^940) 0 := pairCut s h eq 940 917 17826064 (by decide +kernel)
include s h eq in
private theorem c261 : Cut (present s) (2^917 ||| 2^991) 0 := pairCut s h eq 991 917 83891210 (by decide +kernel)
include s h eq in
private theorem c262 : Cut (present s) (2^807 ||| 2^997) 0 := pairCut s h eq 997 807 17039620 (by decide +kernel)
include s h eq in
private theorem c263 : Cut (present s) (2^807 ||| 2^1000) 0 := pairCut s h eq 1000 807 17039620 (by decide +kernel)
include s h eq in
private theorem c264 : Cut (present s) (2^917 ||| 2^1033) 0 := pairCut s h eq 1033 917 17826064 (by decide +kernel)
include s h eq in
private theorem c265 : Cut (present s) (2^917 ||| 2^1084) 0 := pairCut s h eq 1084 917 18874656 (by decide +kernel)
include s h eq in
private theorem c266 : Cut (present s) (2^790 ||| 2^809) 0 := pairCut s h eq 790 809 17039620 (by decide +kernel)
include s h eq in
private theorem c267 : Cut (present s) (2^802 ||| 2^915) 0 := pairCut s h eq 802 915 151000074 (by decide +kernel)
include s h eq in
private theorem c268 : Cut (present s) (2^808 ||| 2^809) 0 := pairCut s h eq 808 809 17039620 (by decide +kernel)
include s h eq in
private theorem c269 : Cut (present s) (2^809 ||| 2^826) 0 := pairCut s h eq 826 809 151000130 (by decide +kernel)
include s h eq in
private theorem c270 : Cut (present s) (2^809 ||| 2^832) 0 := pairCut s h eq 832 809 17039620 (by decide +kernel)
include s h eq in
private theorem c271 : Cut (present s) (2^809 ||| 2^844) 0 := pairCut s h eq 844 809 151000130 (by decide +kernel)
include s h eq in
private theorem c272 : Cut (present s) (2^874 ||| 2^915) 0 := pairCut s h eq 874 915 18874656 (by decide +kernel)
include s h eq in
private theorem c273 : Cut (present s) (2^892 ||| 2^915) 0 := pairCut s h eq 892 915 18874656 (by decide +kernel)
include s h eq in
private theorem c274 : Cut (present s) (2^915 ||| 2^916) 0 := pairCut s h eq 916 915 17826064 (by decide +kernel)
include s h eq in
private theorem c275 : Cut (present s) (2^915 ||| 2^922) 0 := pairCut s h eq 922 915 17826064 (by decide +kernel)
include s h eq in
private theorem c276 : Cut (present s) (2^809 ||| 2^940) 0 := pairCut s h eq 940 809 289149244 (by decide +kernel)
include s h eq in
private theorem c277 : Cut (present s) (2^809 ||| 2^991) 0 := pairCut s h eq 991 809 83891266 (by decide +kernel)
include s h eq in
private theorem c278 : Cut (present s) (2^809 ||| 2^997) 0 := pairCut s h eq 997 809 17039620 (by decide +kernel)
include s h eq in
private theorem c279 : Cut (present s) (2^809 ||| 2^1000) 0 := pairCut s h eq 1000 809 17039620 (by decide +kernel)
include s h eq in
private theorem c280 : Cut (present s) (2^809 ||| 2^1033) 0 := pairCut s h eq 1033 809 151000130 (by decide +kernel)
include s h eq in
private theorem c281 : Cut (present s) (2^809 ||| 2^1084) 0 := pairCut s h eq 1084 809 83891808 (by decide +kernel)
include s h eq in
private theorem c282 : Cut (present s) (2^809 ||| 2^1576) 0 := pairCut s h eq 809 1576 201333920 (by decide +kernel)
include s h eq in
private theorem c283 : Cut (present s) (2^612 ||| 2^807 ||| 2^1576) 0 := manyCut s h eq {612,807,1576} {2,3} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c284 : Cut (present s) (2^1032 ||| 2^1576) 0 := pairCut s h eq 1032 1576 100668482 (by decide +kernel)
include s h eq in
private theorem c285 : Cut (present s) (2^790 ||| 2^1576) 0 := pairCut s h eq 790 1576 201333288 (by decide +kernel)
include s h eq in
private theorem c286 : Cut (present s) (2^808 ||| 2^1576) 0 := pairCut s h eq 808 1576 201333792 (by decide +kernel)
include s h eq in
private theorem c287 : Cut (present s) (2^844 ||| 2^1576) 0 := pairCut s h eq 844 1576 201331778 (by decide +kernel)
include s h eq in
private theorem c288 : Cut (present s) (2^1000 ||| 2^1576) 0 := pairCut s h eq 1000 1576 340073632 (by decide +kernel)
include s h eq in
private theorem c289 : Cut (present s) (2^801 ||| 2^1033) 0 := pairCut s h eq 1033 801 151000656 (by decide +kernel)
include s h eq in
private theorem c290 : Cut (present s) (2^801 ||| 2^1084) 0 := pairCut s h eq 1084 801 83891808 (by decide +kernel)
include s h eq in
private theorem c291 : Cut (present s) (2^940 ||| 2^1576) 0 := pairCut s h eq 940 1576 338435624 (by decide +kernel)
include s h eq in
private theorem c292 : Cut (present s) (2^991 ||| 2^1576) 0 := pairCut s h eq 991 1576 470422594 (by decide +kernel)
include s h eq in
private theorem c293 : Cut (present s) (2^1033 ||| 2^1576) 0 := pairCut s h eq 1033 1576 100668482 (by decide +kernel)
include s h eq in
private theorem c294 : Cut (present s) (2^1084 ||| 2^1576) 0 := pairCut s h eq 1084 1576 100668768 (by decide +kernel)
include s h eq in
private theorem c295 : Cut (present s) (2^803 ||| 2^1582) 0 := pairCut s h eq 803 1582 67247114 (by decide +kernel)
include s h eq in
private theorem c296 : Cut (present s) (2^612 ||| 2^809 ||| 2^1582) 0 := manyCut s h eq {612,809,1582} {2,3} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c297 : Cut (present s) (2^1034 ||| 2^1582) 0 := pairCut s h eq 1034 1582 134747472 (by decide +kernel)
include s h eq in
private theorem c298 : Cut (present s) (2^803 ||| 2^1654) 0 := pairCut s h eq 803 1654 67246628 (by decide +kernel)
include s h eq in
private theorem c299 : Cut (present s) (2^827 ||| 2^1654) 0 := pairCut s h eq 827 1654 67246124 (by decide +kernel)
include s h eq in
private theorem c300 : Cut (present s) (2^845 ||| 2^1654) 0 := pairCut s h eq 845 1654 270929958 (by decide +kernel)
include s h eq in
private theorem c301 : Cut (present s) (2^941 ||| 2^1654) 0 := pairCut s h eq 941 1654 69211174 (by decide +kernel)
include s h eq in
private theorem c302 : Cut (present s) (2^1034 ||| 2^1654) 0 := pairCut s h eq 1034 1654 270929958 (by decide +kernel)
include s h eq in
private theorem c303 : Cut (present s) (2^1557 ||| 2^1654) 0 := pairCut s h eq 1557 1654 304484902 (by decide +kernel)
include s h eq in
private theorem c304 : Cut (present s) (2^1581 ||| 2^1654) 0 := pairCut s h eq 1581 1654 271454254 (by decide +kernel)
include s h eq in
private theorem c305 : Cut (present s) (2^1593 ||| 2^1654) 0 := pairCut s h eq 1593 1654 100669484 (by decide +kernel)
include s h eq in
private theorem c306 : Cut (present s) (2^1641 ||| 2^1654) 0 := pairCut s h eq 1641 1654 35652128 (by decide +kernel)
include s h eq in
private theorem c307 : Cut (present s) (2^1653 ||| 2^1654) 0 := pairCut s h eq 1653 1654 2359332 (by decide +kernel)
include s h eq in
private theorem c308 : Cut (present s) (2^1654 ||| 2^1746) 0 := pairCut s h eq 1746 1654 304484902 (by decide +kernel)
include s h eq in
private theorem c309 : Cut (present s) (2^803 ||| 2^1747) 0 := pairCut s h eq 803 1747 67246672 (by decide +kernel)
include s h eq in
private theorem c310 : Cut (present s) (2^941 ||| 2^1747) 0 := pairCut s h eq 941 1747 288887096 (by decide +kernel)
include s h eq in
private theorem c311 : Cut (present s) (2^801 ||| 2^1747) 0 := pairCut s h eq 801 1747 67246672 (by decide +kernel)
include s h eq in
private theorem c312 : Cut (present s) (2^939 ||| 2^1747) 0 := pairCut s h eq 939 1747 288887096 (by decide +kernel)
include s h eq in
private theorem c313 : Cut (present s) (2^1032 ||| 2^1747) 0 := pairCut s h eq 1032 1747 71308866 (by decide +kernel)
include s h eq in
private theorem c314 : Cut (present s) (2^790 ||| 2^1747) 0 := pairCut s h eq 790 1747 340138576 (by decide +kernel)
include s h eq in
private theorem c315 : Cut (present s) (2^802 ||| 2^1747) 0 := pairCut s h eq 802 1747 67246672 (by decide +kernel)
include s h eq in
private theorem c316 : Cut (present s) (2^814 ||| 2^1747) 0 := pairCut s h eq 814 1747 67246672 (by decide +kernel)
include s h eq in
private theorem c317 : Cut (present s) (2^874 ||| 2^1747) 0 := pairCut s h eq 874 1747 488774224 (by decide +kernel)
include s h eq in
private theorem c318 : Cut (present s) (2^698 ||| 2^892) 0 := pairCut s h eq 892 698 2621480 (by decide +kernel)
include s h eq in
private theorem c319 : Cut (present s) (2^595 ||| 2^596) 0 := pairCut s h eq 596 595 8650884 (by decide +kernel)
include s h eq in
private theorem c320 : Cut (present s) (2^595 ||| 2^680) 0 := pairCut s h eq 680 595 142612497 (by decide +kernel)
include s h eq in
private theorem c321 : Cut (present s) (2^595 ||| 2^683) 0 := pairCut s h eq 683 595 75504657 (by decide +kernel)
include s h eq in
private theorem c322 : Cut (present s) (2^595 ||| 2^698) 0 := pairCut s h eq 698 595 75502632 (by decide +kernel)
include s h eq in
private theorem c323 : Cut (present s) (2^595 ||| 2^722) 0 := pairCut s h eq 722 595 341054676 (by decide +kernel)
include s h eq in
private theorem c324 : Cut (present s) (2^405 ||| 2^595) 0 := pairCut s h eq 405 595 8650884 (by decide +kernel)
include s h eq in
private theorem c325 : Cut (present s) (2^417 ||| 2^595) 0 := pairCut s h eq 417 595 75502601 (by decide +kernel)
include s h eq in
private theorem c326 : Cut (present s) (2^491 ||| 2^855) 0 := pairCut s h eq 855 491 287052060 (by decide +kernel)
include s h eq in
private theorem c327 : Cut (present s) (2^595 ||| 2^1747) 0 := pairCut s h eq 1747 595 340138001 (by decide +kernel)
include s h eq in
private theorem c328 : Cut (present s) (2^489 ||| 2^491) 0 := pairCut s h eq 489 491 142613505 (by decide +kernel)
include s h eq in
private theorem c329 : Cut (present s) (2^491 ||| 2^501) 0 := pairCut s h eq 501 491 279318694 (by decide +kernel)
include s h eq in
private theorem c330 : Cut (present s) (2^491 ||| 2^507) 0 := pairCut s h eq 507 491 338238473 (by decide +kernel)
include s h eq in
private theorem c331 : Cut (present s) (2^491 ||| 2^531) 0 := pairCut s h eq 531 491 75504769 (by decide +kernel)
include s h eq in
private theorem c332 : Cut (present s) (2^491 ||| 2^537) 0 := pairCut s h eq 537 491 75504769 (by decide +kernel)
include s h eq in
private theorem c333 : Cut (present s) (2^491 ||| 2^594) 0 := pairCut s h eq 594 491 142611732 (by decide +kernel)
include s h eq in
private theorem c334 : Cut (present s) (2^595 ||| 2^606) 0 := pairCut s h eq 606 595 142612497 (by decide +kernel)
include s h eq in
private theorem c335 : Cut (present s) (2^491 ||| 2^609) 0 := pairCut s h eq 609 491 67181577 (by decide +kernel)
include s h eq in
private theorem c336 : Cut (present s) (2^595 ||| 2^612) 0 := pairCut s h eq 612 595 8650884 (by decide +kernel)
include s h eq in
private theorem c337 : Cut (present s) (2^491 ||| 2^618) 0 := pairCut s h eq 618 491 75502620 (by decide +kernel)
include s h eq in
private theorem c338 : Cut (present s) (2^491 ||| 2^648) 0 := pairCut s h eq 648 491 75502680 (by decide +kernel)
include s h eq in
private theorem c339 : Cut (present s) (2^491 ||| 2^678) 0 := pairCut s h eq 678 491 142617625 (by decide +kernel)
include s h eq in
private theorem c340 : Cut (present s) (2^491 ||| 2^681) 0 := pairCut s h eq 681 491 67181569 (by decide +kernel)
include s h eq in
private theorem c341 : Cut (present s) (2^491 ||| 2^699) 0 := pairCut s h eq 699 491 67181577 (by decide +kernel)
include s h eq in
private theorem c342 : Cut (present s) (2^491 ||| 2^720) 0 := pairCut s h eq 720 491 142611540 (by decide +kernel)
include s h eq in
private theorem c343 : Cut (present s) (2^607 ||| 2^722) 0 := pairCut s h eq 722 607 75503626 (by decide +kernel)
include s h eq in
private theorem c344 : Cut (present s) (2^607 ||| 2^803) 0 := pairCut s h eq 803 607 67247114 (by decide +kernel)
include s h eq in
private theorem c345 : Cut (present s) (2^607 ||| 2^809) 0 := pairCut s h eq 809 607 75502884 (by decide +kernel)
include s h eq in
private theorem c346 : Cut (present s) (2^607 ||| 2^801) 0 := pairCut s h eq 801 607 67247114 (by decide +kernel)
include s h eq in
private theorem c347 : Cut (present s) (2^607 ||| 2^807) 0 := pairCut s h eq 807 607 134747428 (by decide +kernel)
include s h eq in
private theorem c348 : Cut (present s) (2^607 ||| 2^941) 0 := pairCut s h eq 941 607 338302244 (by decide +kernel)
include s h eq in
private theorem c349 : Cut (present s) (2^607 ||| 2^939) 0 := pairCut s h eq 939 607 338302244 (by decide +kernel)
include s h eq in
private theorem c350 : Cut (present s) (2^607 ||| 2^1747) 0 := pairCut s h eq 1747 607 201333784 (by decide +kernel)
include s h eq in
private theorem c351 : Cut (present s) (2^683 ||| 2^855) 0 := pairCut s h eq 855 683 287052060 (by decide +kernel)
include s h eq in
private theorem c352 : Cut (present s) (2^491 ||| 2^679) 0 := pairCut s h eq 491 679 75508761 (by decide +kernel)
include s h eq in
private theorem c353 : Cut (present s) (2^596 ||| 2^679) 0 := pairCut s h eq 596 679 75502609 (by decide +kernel)
include s h eq in
private theorem c354 : Cut (present s) (2^679 ||| 2^680) 0 := pairCut s h eq 680 679 283250914 (by decide +kernel)
include s h eq in
private theorem c355 : Cut (present s) (2^679 ||| 2^683) 0 := pairCut s h eq 683 679 283250914 (by decide +kernel)
include s h eq in
private theorem c356 : Cut (present s) (2^679 ||| 2^698) 0 := pairCut s h eq 698 679 75508761 (by decide +kernel)
include s h eq in
private theorem c357 : Cut (present s) (2^679 ||| 2^722) 0 := pairCut s h eq 722 679 75506717 (by decide +kernel)
include s h eq in
private theorem c358 : Cut (present s) (2^491 ||| 2^682) 0 := pairCut s h eq 491 682 75504641 (by decide +kernel)
include s h eq in
private theorem c359 : Cut (present s) (2^596 ||| 2^682) 0 := pairCut s h eq 596 682 75502868 (by decide +kernel)
include s h eq in
private theorem c360 : Cut (present s) (2^680 ||| 2^682) 0 := pairCut s h eq 680 682 283250914 (by decide +kernel)
include s h eq in
private theorem c361 : Cut (present s) (2^682 ||| 2^683) 0 := pairCut s h eq 683 682 274927715 (by decide +kernel)
include s h eq in
private theorem c362 : Cut (present s) (2^405 ||| 2^682) 0 := pairCut s h eq 405 682 75504769 (by decide +kernel)
include s h eq in
private theorem c363 : Cut (present s) (2^417 ||| 2^682) 0 := pairCut s h eq 417 682 336272393 (by decide +kernel)
include s h eq in
private theorem c364 : Cut (present s) (2^489 ||| 2^682) 0 := pairCut s h eq 489 682 134290433 (by decide +kernel)
include s h eq in
private theorem c365 : Cut (present s) (2^501 ||| 2^682) 0 := pairCut s h eq 501 682 279318694 (by decide +kernel)
include s h eq in
private theorem c366 : Cut (present s) (2^531 ||| 2^682) 0 := pairCut s h eq 531 682 75504769 (by decide +kernel)
include s h eq in
private theorem c367 : Cut (present s) (2^537 ||| 2^682) 0 := pairCut s h eq 537 682 75504657 (by decide +kernel)
include s h eq in
private theorem c368 : Cut (present s) (2^618 ||| 2^682) 0 := pairCut s h eq 618 682 75502620 (by decide +kernel)
include s h eq in
private theorem c369 : Cut (present s) (2^681 ||| 2^682) 0 := pairCut s h eq 681 682 274927715 (by decide +kernel)
include s h eq in
private theorem c370 : Cut (present s) (2^606 ||| 2^682 ||| 2^698) 0 := manyCut s h eq {606,682,698} {6} {0} 0 (by decide +kernel)
include s h eq in
private theorem c371 : Cut (present s) (2^612 ||| 2^682 ||| 2^698) 0 := manyCut s h eq {612,682,698} {6} {0} 0 (by decide +kernel)
include s h eq in
private theorem c372 : Cut (present s) (2^682 ||| 2^698 ||| 2^720) 0 := manyCut s h eq {682,698,720} {5,6} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c373 : Cut (present s) (2^722 ||| 2^809) 0 := pairCut s h eq 809 722 75503824 (by decide +kernel)
include s h eq in
private theorem c374 : Cut (present s) (2^682 ||| 2^855) 0 := pairCut s h eq 855 682 287052060 (by decide +kernel)
include s h eq in
private theorem c375 : Cut (present s) (2^417 ||| 2^722) 0 := pairCut s h eq 417 722 75502601 (by decide +kernel)
include s h eq in
private theorem c376 : Cut (present s) (2^489 ||| 2^722) 0 := pairCut s h eq 489 722 142612564 (by decide +kernel)
include s h eq in
private theorem c377 : Cut (present s) (2^507 ||| 2^722) 0 := pairCut s h eq 507 722 75502601 (by decide +kernel)
include s h eq in
private theorem c378 : Cut (present s) (2^531 ||| 2^722) 0 := pairCut s h eq 531 722 9437328 (by decide +kernel)
include s h eq in
private theorem c379 : Cut (present s) (2^537 ||| 2^722) 0 := pairCut s h eq 537 722 9437328 (by decide +kernel)
include s h eq in
private theorem c380 : Cut (present s) (2^594 ||| 2^722) 0 := pairCut s h eq 594 722 68163796 (by decide +kernel)
include s h eq in
private theorem c381 : Cut (present s) (2^606 ||| 2^722) 0 := pairCut s h eq 606 722 142611466 (by decide +kernel)
include s h eq in
private theorem c382 : Cut (present s) (2^609 ||| 2^722) 0 := pairCut s h eq 609 722 340857865 (by decide +kernel)
include s h eq in
private theorem c383 : Cut (present s) (2^612 ||| 2^722) 0 := pairCut s h eq 612 722 75503828 (by decide +kernel)
include s h eq in
private theorem c384 : Cut (present s) (2^618 ||| 2^722) 0 := pairCut s h eq 618 722 68162574 (by decide +kernel)
include s h eq in
private theorem c385 : Cut (present s) (2^648 ||| 2^722) 0 := pairCut s h eq 648 722 5242960 (by decide +kernel)
include s h eq in
private theorem c386 : Cut (present s) (2^678 ||| 2^722) 0 := pairCut s h eq 678 722 142616605 (by decide +kernel)
include s h eq in
private theorem c387 : Cut (present s) (2^699 ||| 2^722) 0 := pairCut s h eq 699 722 75502601 (by decide +kernel)
include s h eq in
private theorem c388 : Cut (present s) (2^720 ||| 2^722) 0 := pairCut s h eq 720 722 5242960 (by decide +kernel)
include s h eq in
private theorem c389 : Cut (present s) (2^721 ||| 2^722) 0 := pairCut s h eq 722 721 5242960 (by decide +kernel)
include s h eq in
private theorem c390 : Cut (present s) (2^721 ||| 2^1558) 0 := pairCut s h eq 1558 721 167778512 (by decide +kernel)
include s h eq in
private theorem c391 : Cut (present s) (2^721 ||| 2^1576) 0 := pairCut s h eq 1576 721 75503824 (by decide +kernel)
include s h eq in
private theorem c392 : Cut (present s) (2^721 ||| 2^1582) 0 := pairCut s h eq 1582 721 75503114 (by decide +kernel)
include s h eq in
private theorem c393 : Cut (present s) (2^721 ||| 2^1594) 0 := pairCut s h eq 1594 721 68165200 (by decide +kernel)
include s h eq in
private theorem c394 : Cut (present s) (2^721 ||| 2^1600) 0 := pairCut s h eq 1600 721 68168789 (by decide +kernel)
include s h eq in
private theorem c395 : Cut (present s) (2^721 ||| 2^1642) 0 := pairCut s h eq 1642 721 167778388 (by decide +kernel)
include s h eq in
private theorem c396 : Cut (present s) (2^721 ||| 2^1747) 0 := pairCut s h eq 1747 721 68165200 (by decide +kernel)
include s h eq in
private theorem c397 : Cut (present s) (2^827 ||| 2^1747) (2^915 ||| 2^855 ||| 2^807) := propagate (add 936 (c89 s h eq) (add 1035 (c108 s h eq) (add 846 (c69 s h eq) (add 849 (c72 s h eq) (add 1011 (c101 s h eq) (add 852 (c75 s h eq) (add 987 (c97 s h eq) (add 891 (c80 s h eq) (add 831 (c65 s h eq) (add 1032 (c313 s h eq) (add 939 (c312 s h eq) (add 801 (c311 s h eq) (add 825 (c165 s h eq) (add 843 (c166 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c398 : Cut (present s) (2^917 ||| 2^1747) (2^807) := propagate (add 936 (c89 s h eq) (add 1035 (c108 s h eq) (add 846 (c69 s h eq) (add 849 (c72 s h eq) (add 1011 (c101 s h eq) (add 852 (c75 s h eq) (add 987 (c97 s h eq) (add 891 (c80 s h eq) (add 831 (c65 s h eq) (add 1032 (c313 s h eq) (add 939 (c312 s h eq) (add 801 (c311 s h eq) (add 825 (c178 s h eq) (add 843 (c179 s h eq) (add 855 (c180 s h eq) (add 915 (c181 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c399 : Cut (present s) (2^679) (2^722 ||| 2^698 ||| 2^683 ||| 2^608 ||| 2^491) := propagate (add 512 (c18 s h eq) (add 677 (c45 s h eq) (add 2219 (c138 s h eq) (add 587 (c31 s h eq) (add 686 (c48 s h eq) (add 500 (c15 s h eq) (add 728 (c61 s h eq) (add 632 (c38 s h eq) (add 704 (c55 s h eq) (add 536 (c24 s h eq) (add 596 (c353 s h eq) (add 680 (c354 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c400 : Cut (present s) (2^855 ||| 2^1747) (2^917 ||| 2^698) := propagate (add 833 (c66 s h eq) (add 938 (c91 s h eq) (add 1037 (c110 s h eq) (add 848 (c71 s h eq) (add 2387 (c141 s h eq) (add 851 (c74 s h eq) (add 1013 (c103 s h eq) (add 989 (c99 s h eq) (add 854 (c77 s h eq) (add 893 (c81 s h eq) (add 676 (c44 s h eq) (add 586 (c30 s h eq) (add 685 (c47 s h eq) (add 691 (c50 s h eq) (add 727 (c60 s h eq) (add 499 (c14 s h eq) (add 703 (c54 s h eq) (add 631 (c37 s h eq) (add 535 (c23 s h eq) (add 697 (c52 s h eq) (add 511 (c17 s h eq) (add 512 (c18 s h eq) (add 677 (c45 s h eq) (add 2219 (c138 s h eq) (add 587 (c31 s h eq) (add 686 (c48 s h eq) (add 500 (c15 s h eq) (add 728 (c61 s h eq) (add 632 (c38 s h eq) (add 704 (c55 s h eq) (add 536 (c24 s h eq) (add 721 (c396 s h eq) (add 607 (c350 s h eq) (add 595 (c327 s h eq) (add 941 (c310 s h eq) (add 803 (c309 s h eq) (add 608 (c157 s h eq) (add 827 (c167 s h eq) (add 845 (c174 s h eq) (add 1034 (c187 s h eq) (add 491 (c326 s h eq) (add 683 (c351 s h eq) (add 682 (c374 s h eq) (add 809 (c5 s h) (add 722 (c373 s h eq) (add 679 (c399 s h eq) (add 490 (c1 s h) (add 596 (c143 s h eq) (add 680 (c144 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c401 : Cut (present s) (2^809 ||| 2^1747) (2^855) := propagate (add 936 (c89 s h eq) (add 1035 (c108 s h eq) (add 846 (c69 s h eq) (add 849 (c72 s h eq) (add 1011 (c101 s h eq) (add 852 (c75 s h eq) (add 987 (c97 s h eq) (add 891 (c80 s h eq) (add 831 (c65 s h eq) (add 1024 (c107 s h eq) (add 898 (c83 s h eq) (add 901 (c84 s h eq) (add 904 (c85 s h eq) (add 1036 (c109 s h eq) (add 1039 (c111 s h eq) (add 1042 (c112 s h eq) (add 1045 (c113 s h eq) (add 919 (c86 s h eq) (add 925 (c87 s h eq) (add 928 (c88 s h eq) (add 1060 (c114 s h eq) (add 937 (c90 s h eq) (add 811 (c64 s h eq) (add 2350 (c139 s h eq) (add 943 (c92 s h eq) (add 946 (c93 s h eq) (add 949 (c94 s h eq) (add 1081 (c115 s h eq) (add 835 (c67 s h eq) (add 2374 (c140 s h eq) (add 838 (c68 s h eq) (add 970 (c95 s h eq) (add 847 (c70 s h eq) (add 976 (c96 s h eq) (add 1105 (c116 s h eq) (add 850 (c73 s h eq) (add 1108 (c117 s h eq) (add 853 (c76 s h eq) (add 859 (c78 s h eq) (add 988 (c98 s h eq) (add 994 (c100 s h eq) (add 1021 (c106 s h eq) (add 880 (c79 s h eq) (add 1012 (c102 s h eq) (add 1015 (c104 s h eq) (add 1018 (c105 s h eq) (add 895 (c82 s h eq) (add 874 (c317 s h eq) (add 814 (c316 s h eq) (add 802 (c315 s h eq) (add 790 (c314 s h eq) (add 1032 (c313 s h eq) (add 939 (c312 s h eq) (add 801 (c311 s h eq) (add 825 (c209 s h eq) (add 843 (c211 s h eq) (add 807 (c242 s h eq) (add 808 (c268 s h eq) (add 826 (c269 s h eq) (add 832 (c270 s h eq) (add 844 (c271 s h eq) (add 940 (c276 s h eq) (add 991 (c277 s h eq) (add 997 (c278 s h eq) (add 1000 (c279 s h eq) (add 1033 (c280 s h eq) (add 1084 (c281 s h eq) (add 915 (c3 s h) (add 892 (c273 s h eq) (add 916 (c274 s h eq) (add 922 (c275 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c402 : Cut (present s) (2^915 ||| 2^1747) (2^917 ||| 2^809) := propagate (add 833 (c66 s h eq) (add 938 (c91 s h eq) (add 1037 (c110 s h eq) (add 848 (c71 s h eq) (add 2387 (c141 s h eq) (add 851 (c74 s h eq) (add 1013 (c103 s h eq) (add 989 (c99 s h eq) (add 854 (c77 s h eq) (add 893 (c81 s h eq) (add 941 (c310 s h eq) (add 803 (c309 s h eq) (add 827 (c168 s h eq) (add 845 (c175 s h eq) (add 1034 (c188 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c403 : Cut (present s) (2^827 ||| 2^1747) (2^915 ||| 2^855) := propagate (add 807 (c164 s h eq) (add 0 (c397 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c404 : Cut (present s) (2^845 ||| 2^1747) (2^915 ||| 2^855) := propagate (add 936 (c89 s h eq) (add 1035 (c108 s h eq) (add 846 (c69 s h eq) (add 849 (c72 s h eq) (add 1011 (c101 s h eq) (add 852 (c75 s h eq) (add 987 (c97 s h eq) (add 891 (c80 s h eq) (add 831 (c65 s h eq) (add 1032 (c313 s h eq) (add 939 (c312 s h eq) (add 801 (c311 s h eq) (add 807 (c171 s h eq) (add 825 (c172 s h eq) (add 843 (c173 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c405 : Cut (present s) (2^1747) (2^917 ||| 2^698) := propagate (add 833 (c66 s h eq) (add 938 (c91 s h eq) (add 1037 (c110 s h eq) (add 848 (c71 s h eq) (add 2387 (c141 s h eq) (add 851 (c74 s h eq) (add 1013 (c103 s h eq) (add 989 (c99 s h eq) (add 854 (c77 s h eq) (add 893 (c81 s h eq) (add 936 (c89 s h eq) (add 1035 (c108 s h eq) (add 846 (c69 s h eq) (add 849 (c72 s h eq) (add 1011 (c101 s h eq) (add 852 (c75 s h eq) (add 987 (c97 s h eq) (add 891 (c80 s h eq) (add 831 (c65 s h eq) (add 1032 (c313 s h eq) (add 939 (c312 s h eq) (add 801 (c311 s h eq) (add 941 (c310 s h eq) (add 803 (c309 s h eq) (add 855 (c400 s h eq) (add 809 (c401 s h eq) (add 915 (c402 s h eq) (add 827 (c403 s h eq) (add 845 (c404 s h eq) (add 1034 (c5 s h) (add 807 (c184 s h eq) (add 825 (c185 s h eq) (add 843 (c186 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c406 : Cut (present s) (2^1747) (2^698) := propagate (add 1024 (c107 s h eq) (add 898 (c83 s h eq) (add 901 (c84 s h eq) (add 904 (c85 s h eq) (add 1036 (c109 s h eq) (add 1039 (c111 s h eq) (add 1042 (c112 s h eq) (add 1045 (c113 s h eq) (add 919 (c86 s h eq) (add 925 (c87 s h eq) (add 928 (c88 s h eq) (add 1060 (c114 s h eq) (add 937 (c90 s h eq) (add 811 (c64 s h eq) (add 2350 (c139 s h eq) (add 943 (c92 s h eq) (add 946 (c93 s h eq) (add 949 (c94 s h eq) (add 1081 (c115 s h eq) (add 835 (c67 s h eq) (add 2374 (c140 s h eq) (add 838 (c68 s h eq) (add 970 (c95 s h eq) (add 847 (c70 s h eq) (add 976 (c96 s h eq) (add 1105 (c116 s h eq) (add 850 (c73 s h eq) (add 1108 (c117 s h eq) (add 853 (c76 s h eq) (add 859 (c78 s h eq) (add 988 (c98 s h eq) (add 994 (c100 s h eq) (add 1021 (c106 s h eq) (add 880 (c79 s h eq) (add 1012 (c102 s h eq) (add 1015 (c104 s h eq) (add 1018 (c105 s h eq) (add 895 (c82 s h eq) (add 790 (c314 s h eq) (add 802 (c315 s h eq) (add 814 (c316 s h eq) (add 874 (c317 s h eq) (add 917 (c405 s h eq) (add 826 (c253 s h eq) (add 832 (c254 s h eq) (add 844 (c255 s h eq) (add 892 (c257 s h eq) (add 916 (c258 s h eq) (add 922 (c259 s h eq) (add 940 (c260 s h eq) (add 991 (c261 s h eq) (add 1033 (c264 s h eq) (add 1084 (c265 s h eq) (add 807 (c398 s h eq) (add 808 (c246 s h eq) (add 997 (c262 s h eq) (add 1000 (c263 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c407 : Cut (present s) (2^917) 0 := propagate (add 936 (c89 s h eq) (add 1035 (c108 s h eq) (add 846 (c69 s h eq) (add 849 (c72 s h eq) (add 1011 (c101 s h eq) (add 852 (c75 s h eq) (add 987 (c97 s h eq) (add 891 (c80 s h eq) (add 831 (c65 s h eq) (add 1024 (c107 s h eq) (add 898 (c83 s h eq) (add 901 (c84 s h eq) (add 904 (c85 s h eq) (add 1036 (c109 s h eq) (add 1039 (c111 s h eq) (add 1042 (c112 s h eq) (add 1045 (c113 s h eq) (add 919 (c86 s h eq) (add 925 (c87 s h eq) (add 928 (c88 s h eq) (add 1060 (c114 s h eq) (add 937 (c90 s h eq) (add 811 (c64 s h eq) (add 2350 (c139 s h eq) (add 943 (c92 s h eq) (add 946 (c93 s h eq) (add 949 (c94 s h eq) (add 1081 (c115 s h eq) (add 835 (c67 s h eq) (add 2374 (c140 s h eq) (add 838 (c68 s h eq) (add 970 (c95 s h eq) (add 847 (c70 s h eq) (add 976 (c96 s h eq) (add 1105 (c116 s h eq) (add 850 (c73 s h eq) (add 1108 (c117 s h eq) (add 853 (c76 s h eq) (add 859 (c78 s h eq) (add 988 (c98 s h eq) (add 994 (c100 s h eq) (add 1021 (c106 s h eq) (add 880 (c79 s h eq) (add 1012 (c102 s h eq) (add 1015 (c104 s h eq) (add 1018 (c105 s h eq) (add 895 (c82 s h eq) (add 801 (c177 s h eq) (add 825 (c178 s h eq) (add 843 (c179 s h eq) (add 855 (c180 s h eq) (add 915 (c181 s h eq) (add 939 (c182 s h eq) (add 1032 (c183 s h eq) (add 802 (c251 s h eq) (add 814 (c252 s h eq) (add 826 (c253 s h eq) (add 832 (c254 s h eq) (add 844 (c255 s h eq) (add 874 (c256 s h eq) (add 892 (c257 s h eq) (add 916 (c258 s h eq) (add 922 (c259 s h eq) (add 940 (c260 s h eq) (add 991 (c261 s h eq) (add 1033 (c264 s h eq) (add 1084 (c265 s h eq) (add 807 (c3 s h) (add 790 (c245 s h eq) (add 808 (c246 s h eq) (add 997 (c262 s h eq) (add 1000 (c263 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c408 : Cut (present s) (2^679) (2^722 ||| 2^698 ||| 2^683 ||| 2^608) := propagate (add 491 (c352 s h eq) (add 0 (c399 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c409 : Cut (present s) 0 (2^722 ||| 2^721 ||| 2^698 ||| 2^683 ||| 2^608 ||| 2^607 ||| 2^595 ||| 2^490) := propagate (add 676 (c44 s h eq) (add 586 (c30 s h eq) (add 685 (c47 s h eq) (add 691 (c50 s h eq) (add 727 (c60 s h eq) (add 499 (c14 s h eq) (add 703 (c54 s h eq) (add 631 (c37 s h eq) (add 535 (c23 s h eq) (add 697 (c52 s h eq) (add 511 (c17 s h eq) (add 512 (c18 s h eq) (add 677 (c45 s h eq) (add 2219 (c138 s h eq) (add 587 (c31 s h eq) (add 686 (c48 s h eq) (add 500 (c15 s h eq) (add 728 (c61 s h eq) (add 632 (c38 s h eq) (add 704 (c55 s h eq) (add 536 (c24 s h eq) (add 679 (c408 s h eq) (add 682 (c1 s h) (add 491 (c358 s h eq) (add 596 (c359 s h eq) (add 680 (c360 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c410 : Cut (present s) 0 (2^722 ||| 2^721 ||| 2^698 ||| 2^608 ||| 2^607 ||| 2^595 ||| 2^490) := propagate (add 511 (c17 s h eq) (add 697 (c52 s h eq) (add 535 (c23 s h eq) (add 631 (c37 s h eq) (add 703 (c54 s h eq) (add 499 (c14 s h eq) (add 727 (c60 s h eq) (add 691 (c50 s h eq) (add 685 (c47 s h eq) (add 586 (c30 s h eq) (add 676 (c44 s h eq) (add 683 (c409 s h eq) (add 679 (c355 s h eq) (add 682 (c361 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c411 : Cut (present s) (2^721) (2^1747 ||| 2^1654 ||| 2^1582 ||| 2^1576) := propagate (add 1570 (c119 s h eq) (add 1579 (c121 s h eq) (add 2350 (c139 s h eq) (add 1603 (c123 s h eq) (add 1606 (c125 s h eq) (add 2374 (c140 s h eq) (add 1738 (c131 s h eq) (add 1744 (c133 s h eq) (add 1750 (c135 s h eq) (add 1651 (c129 s h eq) (add 1648 (c127 s h eq) (add 1558 (c390 s h eq) (add 1594 (c393 s h eq) (add 1600 (c394 s h eq) (add 1642 (c395 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c412 : Cut (present s) (2^722) 0 := propagate (add 676 (c44 s h eq) (add 586 (c30 s h eq) (add 685 (c47 s h eq) (add 691 (c50 s h eq) (add 727 (c60 s h eq) (add 499 (c14 s h eq) (add 703 (c54 s h eq) (add 631 (c37 s h eq) (add 535 (c23 s h eq) (add 697 (c52 s h eq) (add 511 (c17 s h eq) (add 513 (c19 s h eq) (add 642 (c41 s h eq) (add 516 (c20 s h eq) (add 522 (c21 s h eq) (add 654 (c42 s h eq) (add 534 (c22 s h eq) (add 540 (c25 s h eq) (add 546 (c26 s h eq) (add 675 (c43 s h eq) (add 552 (c27 s h eq) (add 426 (c8 s h eq) (add 684 (c46 s h eq) (add 558 (c28 s h eq) (add 687 (c49 s h eq) (add 696 (c51 s h eq) (add 441 (c9 s h eq) (add 702 (c53 s h eq) (add 705 (c56 s h eq) (add 450 (c10 s h eq) (add 708 (c57 s h eq) (add 585 (c29 s h eq) (add 462 (c11 s h eq) (add 591 (c32 s h eq) (add 723 (c58 s h eq) (add 2133 (c137 s h eq) (add 597 (c33 s h eq) (add 726 (c59 s h eq) (add 729 (c62 s h eq) (add 603 (c34 s h eq) (add 732 (c63 s h eq) (add 495 (c12 s h eq) (add 498 (c13 s h eq) (add 627 (c35 s h eq) (add 2037 (c136 s h eq) (add 636 (c40 s h eq) (add 630 (c36 s h eq) (add 633 (c39 s h eq) (add 510 (c16 s h eq) (add 490 (c146 s h eq) (add 595 (c323 s h eq) (add 607 (c343 s h eq) (add 679 (c357 s h eq) (add 417 (c375 s h eq) (add 489 (c376 s h eq) (add 507 (c377 s h eq) (add 531 (c378 s h eq) (add 537 (c379 s h eq) (add 594 (c380 s h eq) (add 606 (c381 s h eq) (add 609 (c382 s h eq) (add 612 (c383 s h eq) (add 618 (c384 s h eq) (add 648 (c385 s h eq) (add 678 (c386 s h eq) (add 699 (c387 s h eq) (add 720 (c388 s h eq) (add 721 (c389 s h eq) (add 682 (c1 s h) (add 405 (c362 s h eq) (add 501 (c365 s h eq) (add 681 (c369 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c413 : Cut (present s) (2^490) (2^698 ||| 2^608) := propagate (add 512 (c18 s h eq) (add 677 (c45 s h eq) (add 2219 (c138 s h eq) (add 722 (c412 s h eq) (add 587 (c31 s h eq) (add 686 (c48 s h eq) (add 500 (c15 s h eq) (add 728 (c61 s h eq) (add 632 (c38 s h eq) (add 704 (c55 s h eq) (add 536 (c24 s h eq) (add 491 (c142 s h eq) (add 596 (c143 s h eq) (add 680 (c144 s h eq) (add 683 (c145 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c414 : Cut (present s) (2^595) (2^698 ||| 2^608) := propagate (add 512 (c18 s h eq) (add 677 (c45 s h eq) (add 2219 (c138 s h eq) (add 722 (c412 s h eq) (add 587 (c31 s h eq) (add 686 (c48 s h eq) (add 500 (c15 s h eq) (add 728 (c61 s h eq) (add 632 (c38 s h eq) (add 704 (c55 s h eq) (add 536 (c24 s h eq) (add 513 (c19 s h eq) (add 642 (c41 s h eq) (add 516 (c20 s h eq) (add 522 (c21 s h eq) (add 654 (c42 s h eq) (add 534 (c22 s h eq) (add 540 (c25 s h eq) (add 546 (c26 s h eq) (add 675 (c43 s h eq) (add 552 (c27 s h eq) (add 426 (c8 s h eq) (add 684 (c46 s h eq) (add 558 (c28 s h eq) (add 687 (c49 s h eq) (add 696 (c51 s h eq) (add 441 (c9 s h eq) (add 702 (c53 s h eq) (add 705 (c56 s h eq) (add 450 (c10 s h eq) (add 708 (c57 s h eq) (add 585 (c29 s h eq) (add 462 (c11 s h eq) (add 591 (c32 s h eq) (add 723 (c58 s h eq) (add 2133 (c137 s h eq) (add 597 (c33 s h eq) (add 726 (c59 s h eq) (add 729 (c62 s h eq) (add 603 (c34 s h eq) (add 732 (c63 s h eq) (add 495 (c12 s h eq) (add 498 (c13 s h eq) (add 627 (c35 s h eq) (add 2037 (c136 s h eq) (add 636 (c40 s h eq) (add 630 (c36 s h eq) (add 633 (c39 s h eq) (add 510 (c16 s h eq) (add 596 (c319 s h eq) (add 680 (c320 s h eq) (add 683 (c321 s h eq) (add 405 (c324 s h eq) (add 417 (c325 s h eq) (add 606 (c334 s h eq) (add 612 (c336 s h eq) (add 491 (c2 s h) (add 489 (c328 s h eq) (add 501 (c329 s h eq) (add 507 (c330 s h eq) (add 531 (c331 s h eq) (add 537 (c332 s h eq) (add 594 (c333 s h eq) (add 609 (c335 s h eq) (add 618 (c337 s h eq) (add 648 (c338 s h eq) (add 678 (c339 s h eq) (add 681 (c340 s h eq) (add 699 (c341 s h eq) (add 720 (c342 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c415 : Cut (present s) (2^607 ||| 2^845) (2^855 ||| 2^807) := propagate (add 936 (c89 s h eq) (add 1035 (c108 s h eq) (add 846 (c69 s h eq) (add 849 (c72 s h eq) (add 1011 (c101 s h eq) (add 852 (c75 s h eq) (add 987 (c97 s h eq) (add 891 (c80 s h eq) (add 831 (c65 s h eq) (add 939 (c349 s h eq) (add 801 (c346 s h eq) (add 825 (c172 s h eq) (add 843 (c173 s h eq) (add 915 (c175 s h eq) (add 1032 (c176 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c416 : Cut (present s) (2^607 ||| 2^827) (2^855 ||| 2^807) := propagate (add 936 (c89 s h eq) (add 1035 (c108 s h eq) (add 846 (c69 s h eq) (add 849 (c72 s h eq) (add 1011 (c101 s h eq) (add 852 (c75 s h eq) (add 987 (c97 s h eq) (add 891 (c80 s h eq) (add 831 (c65 s h eq) (add 939 (c349 s h eq) (add 801 (c346 s h eq) (add 825 (c165 s h eq) (add 843 (c166 s h eq) (add 915 (c168 s h eq) (add 1032 (c169 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c417 : Cut (present s) (2^607) (2^855 ||| 2^807) := propagate (add 833 (c66 s h eq) (add 917 (c407 s h eq) (add 938 (c91 s h eq) (add 1037 (c110 s h eq) (add 848 (c71 s h eq) (add 2387 (c141 s h eq) (add 851 (c74 s h eq) (add 1013 (c103 s h eq) (add 989 (c99 s h eq) (add 854 (c77 s h eq) (add 893 (c81 s h eq) (add 936 (c89 s h eq) (add 1035 (c108 s h eq) (add 846 (c69 s h eq) (add 849 (c72 s h eq) (add 1011 (c101 s h eq) (add 852 (c75 s h eq) (add 987 (c97 s h eq) (add 891 (c80 s h eq) (add 831 (c65 s h eq) (add 939 (c349 s h eq) (add 941 (c348 s h eq) (add 801 (c346 s h eq) (add 809 (c345 s h eq) (add 803 (c344 s h eq) (add 845 (c415 s h eq) (add 827 (c416 s h eq) (add 1034 (c5 s h) (add 825 (c185 s h eq) (add 843 (c186 s h eq) (add 915 (c188 s h eq) (add 1032 (c189 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c418 : Cut (present s) (2^607) (2^807) := propagate (add 833 (c66 s h eq) (add 917 (c407 s h eq) (add 938 (c91 s h eq) (add 1037 (c110 s h eq) (add 848 (c71 s h eq) (add 2387 (c141 s h eq) (add 851 (c74 s h eq) (add 1013 (c103 s h eq) (add 989 (c99 s h eq) (add 854 (c77 s h eq) (add 893 (c81 s h eq) (add 803 (c344 s h eq) (add 809 (c345 s h eq) (add 941 (c348 s h eq) (add 855 (c417 s h eq) (add 827 (c167 s h eq) (add 845 (c174 s h eq) (add 1034 (c187 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c419 : Cut (present s) 0 (2^721 ||| 2^698 ||| 2^608 ||| 2^607) := propagate (add 722 (c412 s h eq) (add 490 (c413 s h eq) (add 595 (c414 s h eq) (add 0 (c410 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c420 : Cut (present s) (2^608 ||| 2^827) (2^807) := propagate (add 936 (c89 s h eq) (add 1035 (c108 s h eq) (add 846 (c69 s h eq) (add 849 (c72 s h eq) (add 1011 (c101 s h eq) (add 852 (c75 s h eq) (add 987 (c97 s h eq) (add 891 (c80 s h eq) (add 831 (c65 s h eq) (add 939 (c158 s h eq) (add 855 (c157 s h eq) (add 801 (c155 s h eq) (add 825 (c165 s h eq) (add 843 (c166 s h eq) (add 915 (c168 s h eq) (add 1032 (c169 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c421 : Cut (present s) (2^608 ||| 2^1034) (2^807) := propagate (add 936 (c89 s h eq) (add 1035 (c108 s h eq) (add 846 (c69 s h eq) (add 849 (c72 s h eq) (add 1011 (c101 s h eq) (add 852 (c75 s h eq) (add 987 (c97 s h eq) (add 891 (c80 s h eq) (add 831 (c65 s h eq) (add 939 (c158 s h eq) (add 855 (c157 s h eq) (add 801 (c155 s h eq) (add 825 (c185 s h eq) (add 843 (c186 s h eq) (add 915 (c188 s h eq) (add 1032 (c189 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c422 : Cut (present s) (2^608) (2^807) := propagate (add 833 (c66 s h eq) (add 917 (c407 s h eq) (add 938 (c91 s h eq) (add 1037 (c110 s h eq) (add 848 (c71 s h eq) (add 2387 (c141 s h eq) (add 851 (c74 s h eq) (add 1013 (c103 s h eq) (add 989 (c99 s h eq) (add 854 (c77 s h eq) (add 893 (c81 s h eq) (add 936 (c89 s h eq) (add 1035 (c108 s h eq) (add 846 (c69 s h eq) (add 849 (c72 s h eq) (add 1011 (c101 s h eq) (add 852 (c75 s h eq) (add 987 (c97 s h eq) (add 891 (c80 s h eq) (add 831 (c65 s h eq) (add 803 (c152 s h eq) (add 809 (c153 s h eq) (add 941 (c154 s h eq) (add 801 (c155 s h eq) (add 855 (c157 s h eq) (add 939 (c158 s h eq) (add 827 (c420 s h eq) (add 1034 (c421 s h eq) (add 845 (c5 s h) (add 825 (c172 s h eq) (add 843 (c173 s h eq) (add 915 (c175 s h eq) (add 1032 (c176 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c423 : Cut (present s) (2^721) (2^1747 ||| 2^1654 ||| 2^1576) := propagate (add 1582 (c392 s h eq) (add 0 (c411 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c424 : Cut (present s) (2^607) 0 := propagate (add 807 (c347 s h eq) (add 0 (c418 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c425 : Cut (present s) (2^608) 0 := propagate (add 807 (c156 s h eq) (add 0 (c422 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c426 : Cut (present s) 0 (2^1654 ||| 2^698) := propagate (add 607 (c424 s h eq) (add 608 (c425 s h eq) (add 1747 (c406 s h eq) (add 721 (c419 s h eq) (add 1576 (c391 s h eq) (add 0 (c423 s h eq) (nil (present s)))))))) (by decide +kernel)
include s h eq in
private theorem c427 : Cut (present s) (2^721) (2^1654) := propagate (add 1576 (c391 s h eq) (add 1747 (c396 s h eq) (add 0 (c423 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c428 : Cut (present s) (2^698 ||| 2^845) (2^807) := propagate (add 936 (c89 s h eq) (add 1035 (c108 s h eq) (add 846 (c69 s h eq) (add 849 (c72 s h eq) (add 1011 (c101 s h eq) (add 852 (c75 s h eq) (add 987 (c97 s h eq) (add 891 (c80 s h eq) (add 831 (c65 s h eq) (add 939 (c192 s h eq) (add 855 (c191 s h eq) (add 801 (c170 s h eq) (add 825 (c172 s h eq) (add 843 (c173 s h eq) (add 915 (c175 s h eq) (add 1032 (c176 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c429 : Cut (present s) (2^682 ||| 2^698) (2^612 ||| 2^606) := propagate (add 513 (c19 s h eq) (add 642 (c41 s h eq) (add 516 (c20 s h eq) (add 522 (c21 s h eq) (add 654 (c42 s h eq) (add 534 (c22 s h eq) (add 540 (c25 s h eq) (add 546 (c26 s h eq) (add 675 (c43 s h eq) (add 552 (c27 s h eq) (add 426 (c8 s h eq) (add 684 (c46 s h eq) (add 558 (c28 s h eq) (add 687 (c49 s h eq) (add 696 (c51 s h eq) (add 441 (c9 s h eq) (add 702 (c53 s h eq) (add 705 (c56 s h eq) (add 450 (c10 s h eq) (add 708 (c57 s h eq) (add 585 (c29 s h eq) (add 462 (c11 s h eq) (add 591 (c32 s h eq) (add 723 (c58 s h eq) (add 2133 (c137 s h eq) (add 597 (c33 s h eq) (add 726 (c59 s h eq) (add 729 (c62 s h eq) (add 603 (c34 s h eq) (add 732 (c63 s h eq) (add 495 (c12 s h eq) (add 498 (c13 s h eq) (add 627 (c35 s h eq) (add 2037 (c136 s h eq) (add 636 (c40 s h eq) (add 630 (c36 s h eq) (add 633 (c39 s h eq) (add 510 (c16 s h eq) (add 699 (c201 s h eq) (add 678 (c200 s h eq) (add 648 (c199 s h eq) (add 609 (c197 s h eq) (add 594 (c196 s h eq) (add 507 (c195 s h eq) (add 405 (c194 s h eq) (add 417 (c363 s h eq) (add 489 (c364 s h eq) (add 501 (c365 s h eq) (add 531 (c366 s h eq) (add 537 (c367 s h eq) (add 618 (c368 s h eq) (add 681 (c369 s h eq) (add 720 (c372 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c430 : Cut (present s) 0 (2^1654 ||| 2^612 ||| 2^606) := propagate (add 676 (c44 s h eq) (add 607 (c424 s h eq) (add 586 (c30 s h eq) (add 685 (c47 s h eq) (add 691 (c50 s h eq) (add 727 (c60 s h eq) (add 499 (c14 s h eq) (add 703 (c54 s h eq) (add 631 (c37 s h eq) (add 535 (c23 s h eq) (add 697 (c52 s h eq) (add 511 (c17 s h eq) (add 513 (c19 s h eq) (add 642 (c41 s h eq) (add 516 (c20 s h eq) (add 522 (c21 s h eq) (add 654 (c42 s h eq) (add 534 (c22 s h eq) (add 540 (c25 s h eq) (add 546 (c26 s h eq) (add 675 (c43 s h eq) (add 552 (c27 s h eq) (add 426 (c8 s h eq) (add 684 (c46 s h eq) (add 558 (c28 s h eq) (add 687 (c49 s h eq) (add 696 (c51 s h eq) (add 441 (c9 s h eq) (add 702 (c53 s h eq) (add 705 (c56 s h eq) (add 450 (c10 s h eq) (add 708 (c57 s h eq) (add 585 (c29 s h eq) (add 462 (c11 s h eq) (add 591 (c32 s h eq) (add 723 (c58 s h eq) (add 2133 (c137 s h eq) (add 597 (c33 s h eq) (add 726 (c59 s h eq) (add 729 (c62 s h eq) (add 603 (c34 s h eq) (add 732 (c63 s h eq) (add 495 (c12 s h eq) (add 498 (c13 s h eq) (add 627 (c35 s h eq) (add 2037 (c136 s h eq) (add 636 (c40 s h eq) (add 630 (c36 s h eq) (add 633 (c39 s h eq) (add 510 (c16 s h eq) (add 721 (c427 s h eq) (add 698 (c426 s h eq) (add 679 (c356 s h eq) (add 595 (c322 s h eq) (add 699 (c201 s h eq) (add 678 (c200 s h eq) (add 648 (c199 s h eq) (add 609 (c197 s h eq) (add 594 (c196 s h eq) (add 507 (c195 s h eq) (add 405 (c194 s h eq) (add 682 (c429 s h eq) (add 490 (c1 s h) (add 417 (c147 s h eq) (add 489 (c148 s h eq) (add 501 (c149 s h eq) (add 531 (c150 s h eq) (add 537 (c151 s h eq) (add 681 (c162 s h eq) (add 618 (c198 s h eq) (add 720 (c202 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c431 : Cut (present s) (2^612 ||| 2^698 ||| 2^1034) (2^1084 ||| 2^1033 ||| 2^991 ||| 2^940 ||| 2^922 ||| 2^916 ||| 2^874 ||| 2^844 ||| 2^826 ||| 2^802 ||| 2^790) := propagate (add 1024 (c107 s h eq) (add 898 (c83 s h eq) (add 901 (c84 s h eq) (add 904 (c85 s h eq) (add 1036 (c109 s h eq) (add 1039 (c111 s h eq) (add 1042 (c112 s h eq) (add 1045 (c113 s h eq) (add 919 (c86 s h eq) (add 925 (c87 s h eq) (add 928 (c88 s h eq) (add 1060 (c114 s h eq) (add 937 (c90 s h eq) (add 811 (c64 s h eq) (add 2350 (c139 s h eq) (add 943 (c92 s h eq) (add 946 (c93 s h eq) (add 949 (c94 s h eq) (add 1081 (c115 s h eq) (add 835 (c67 s h eq) (add 2374 (c140 s h eq) (add 838 (c68 s h eq) (add 970 (c95 s h eq) (add 847 (c70 s h eq) (add 976 (c96 s h eq) (add 1105 (c116 s h eq) (add 850 (c73 s h eq) (add 1108 (c117 s h eq) (add 853 (c76 s h eq) (add 859 (c78 s h eq) (add 988 (c98 s h eq) (add 994 (c100 s h eq) (add 1021 (c106 s h eq) (add 880 (c79 s h eq) (add 1012 (c102 s h eq) (add 1015 (c104 s h eq) (add 1018 (c105 s h eq) (add 895 (c82 s h eq) (add 892 (c318 s h eq) (add 832 (c215 s h eq) (add 814 (c207 s h eq) (add 808 (c236 s h eq) (add 997 (c240 s h eq) (add 1000 (c241 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c432 : Cut (present s) (2^801) (2^1747 ||| 2^1654 ||| 2^1599 ||| 2^1582 ||| 2^1576 ||| 2^845) := propagate (add 676 (c44 s h eq) (add 607 (c424 s h eq) (add 586 (c30 s h eq) (add 685 (c47 s h eq) (add 691 (c50 s h eq) (add 727 (c60 s h eq) (add 499 (c14 s h eq) (add 703 (c54 s h eq) (add 631 (c37 s h eq) (add 535 (c23 s h eq) (add 697 (c52 s h eq) (add 511 (c17 s h eq) (add 1570 (c119 s h eq) (add 1579 (c121 s h eq) (add 2350 (c139 s h eq) (add 1603 (c123 s h eq) (add 1606 (c125 s h eq) (add 2374 (c140 s h eq) (add 1738 (c131 s h eq) (add 1744 (c133 s h eq) (add 1750 (c135 s h eq) (add 1651 (c129 s h eq) (add 1648 (c127 s h eq) (add 833 (c66 s h eq) (add 917 (c407 s h eq) (add 938 (c91 s h eq) (add 1037 (c110 s h eq) (add 848 (c71 s h eq) (add 2387 (c141 s h eq) (add 851 (c74 s h eq) (add 1013 (c103 s h eq) (add 989 (c99 s h eq) (add 854 (c77 s h eq) (add 893 (c81 s h eq) (add 1569 (c118 s h eq) (add 1578 (c120 s h eq) (add 1602 (c122 s h eq) (add 1605 (c124 s h eq) (add 1737 (c130 s h eq) (add 1743 (c132 s h eq) (add 2133 (c137 s h eq) (add 1749 (c134 s h eq) (add 2037 (c136 s h eq) (add 1647 (c126 s h eq) (add 1650 (c128 s h eq) (add 721 (c427 s h eq) (add 698 (c426 s h eq) (add 679 (c356 s h eq) (add 595 (c322 s h eq) (add 1600 (c193 s h eq) (add 941 (c190 s h eq) (add 827 (c163 s h eq) (add 606 (c205 s h eq) (add 803 (c217 s h eq) (add 790 (c218 s h eq) (add 802 (c219 s h eq) (add 826 (c220 s h eq) (add 844 (c221 s h eq) (add 874 (c222 s h eq) (add 916 (c223 s h eq) (add 922 (c224 s h eq) (add 991 (c226 s h eq) (add 1581 (c229 s h eq) (add 1593 (c230 s h eq) (add 1653 (c233 s h eq) (add 1746 (c235 s h eq) (add 1033 (c289 s h eq) (add 1084 (c290 s h eq) (add 612 (c430 s h eq) (add 682 (c371 s h eq) (add 490 (c1 s h) (add 1594 (c160 s h eq) (add 1642 (c161 s h eq) (add 1641 (c232 s h eq) (add 1558 (c7 s h) (add 940 (c225 s h eq) (add 1034 (c431 s h eq) (add 809 (c5 s h) (add 1557 (c227 s h eq) (add 1575 (c228 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c433 : Cut (present s) (2^825) (2^941 ||| 2^845) := propagate (add 833 (c66 s h eq) (add 917 (c407 s h eq) (add 938 (c91 s h eq) (add 1037 (c110 s h eq) (add 848 (c71 s h eq) (add 2387 (c141 s h eq) (add 851 (c74 s h eq) (add 1013 (c103 s h eq) (add 989 (c99 s h eq) (add 854 (c77 s h eq) (add 893 (c81 s h eq) (add 827 (c165 s h eq) (add 1034 (c185 s h eq) (add 803 (c208 s h eq) (add 809 (c209 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c434 : Cut (present s) (2^843) (2^941 ||| 2^845) := propagate (add 833 (c66 s h eq) (add 917 (c407 s h eq) (add 938 (c91 s h eq) (add 1037 (c110 s h eq) (add 848 (c71 s h eq) (add 2387 (c141 s h eq) (add 851 (c74 s h eq) (add 1013 (c103 s h eq) (add 989 (c99 s h eq) (add 854 (c77 s h eq) (add 893 (c81 s h eq) (add 827 (c166 s h eq) (add 1034 (c186 s h eq) (add 803 (c210 s h eq) (add 809 (c211 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c435 : Cut (present s) (2^490) (2^1747 ||| 2^1654 ||| 2^1582 ||| 2^1576 ||| 2^1558) := propagate (add 1570 (c119 s h eq) (add 1579 (c121 s h eq) (add 2350 (c139 s h eq) (add 1603 (c123 s h eq) (add 1606 (c125 s h eq) (add 2374 (c140 s h eq) (add 1738 (c131 s h eq) (add 1744 (c133 s h eq) (add 1750 (c135 s h eq) (add 1651 (c129 s h eq) (add 1648 (c127 s h eq) (add 698 (c426 s h eq) (add 1600 (c193 s h eq) (add 1594 (c160 s h eq) (add 1642 (c161 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c436 : Cut (present s) (2^682 ||| 2^698) 0 := propagate (add 606 (c370 s h eq) (add 612 (c371 s h eq) (add 0 (c429 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c437 : Cut (present s) 0 (2^1747 ||| 2^1654 ||| 2^1599 ||| 2^1582 ||| 2^1576 ||| 2^807) := propagate (add 511 (c17 s h eq) (add 697 (c52 s h eq) (add 535 (c23 s h eq) (add 631 (c37 s h eq) (add 703 (c54 s h eq) (add 499 (c14 s h eq) (add 727 (c60 s h eq) (add 691 (c50 s h eq) (add 685 (c47 s h eq) (add 586 (c30 s h eq) (add 607 (c424 s h eq) (add 676 (c44 s h eq) (add 936 (c89 s h eq) (add 1035 (c108 s h eq) (add 846 (c69 s h eq) (add 849 (c72 s h eq) (add 1011 (c101 s h eq) (add 852 (c75 s h eq) (add 987 (c97 s h eq) (add 891 (c80 s h eq) (add 831 (c65 s h eq) (add 833 (c66 s h eq) (add 917 (c407 s h eq) (add 938 (c91 s h eq) (add 1037 (c110 s h eq) (add 848 (c71 s h eq) (add 2387 (c141 s h eq) (add 851 (c74 s h eq) (add 1013 (c103 s h eq) (add 989 (c99 s h eq) (add 854 (c77 s h eq) (add 893 (c81 s h eq) (add 1024 (c107 s h eq) (add 898 (c83 s h eq) (add 901 (c84 s h eq) (add 904 (c85 s h eq) (add 1036 (c109 s h eq) (add 1039 (c111 s h eq) (add 1042 (c112 s h eq) (add 1045 (c113 s h eq) (add 919 (c86 s h eq) (add 925 (c87 s h eq) (add 928 (c88 s h eq) (add 1060 (c114 s h eq) (add 937 (c90 s h eq) (add 811 (c64 s h eq) (add 2350 (c139 s h eq) (add 943 (c92 s h eq) (add 946 (c93 s h eq) (add 949 (c94 s h eq) (add 1081 (c115 s h eq) (add 835 (c67 s h eq) (add 2374 (c140 s h eq) (add 838 (c68 s h eq) (add 970 (c95 s h eq) (add 847 (c70 s h eq) (add 976 (c96 s h eq) (add 1105 (c116 s h eq) (add 850 (c73 s h eq) (add 1108 (c117 s h eq) (add 853 (c76 s h eq) (add 859 (c78 s h eq) (add 988 (c98 s h eq) (add 994 (c100 s h eq) (add 1021 (c106 s h eq) (add 880 (c79 s h eq) (add 1012 (c102 s h eq) (add 1015 (c104 s h eq) (add 1018 (c105 s h eq) (add 895 (c82 s h eq) (add 721 (c427 s h eq) (add 698 (c426 s h eq) (add 679 (c356 s h eq) (add 595 (c322 s h eq) (add 682 (c436 s h eq) (add 490 (c1 s h) (add 1558 (c435 s h eq) (add 940 (c225 s h eq) (add 1032 (c216 s h eq) (add 892 (c318 s h eq) (add 832 (c215 s h eq) (add 814 (c207 s h eq) (add 939 (c192 s h eq) (add 855 (c191 s h eq) (add 941 (c190 s h eq) (add 845 (c428 s h eq) (add 801 (c432 s h eq) (add 825 (c433 s h eq) (add 843 (c434 s h eq) (add 915 (c3 s h) (add 827 (c168 s h eq) (add 1034 (c188 s h eq) (add 803 (c212 s h eq) (add 802 (c267 s h eq) (add 874 (c272 s h eq) (add 916 (c274 s h eq) (add 922 (c275 s h eq) (add 809 (c5 s h) (add 790 (c266 s h eq) (add 808 (c268 s h eq) (add 826 (c269 s h eq) (add 844 (c271 s h eq) (add 991 (c277 s h eq) (add 997 (c278 s h eq) (add 1000 (c279 s h eq) (add 1033 (c280 s h eq) (add 1084 (c281 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c438 : Cut (present s) 0 (2^1747 ||| 2^1654 ||| 2^1599 ||| 2^1582 ||| 2^1576) := propagate (add 511 (c17 s h eq) (add 697 (c52 s h eq) (add 535 (c23 s h eq) (add 631 (c37 s h eq) (add 703 (c54 s h eq) (add 499 (c14 s h eq) (add 727 (c60 s h eq) (add 691 (c50 s h eq) (add 685 (c47 s h eq) (add 586 (c30 s h eq) (add 607 (c424 s h eq) (add 676 (c44 s h eq) (add 833 (c66 s h eq) (add 917 (c407 s h eq) (add 938 (c91 s h eq) (add 1037 (c110 s h eq) (add 848 (c71 s h eq) (add 2387 (c141 s h eq) (add 851 (c74 s h eq) (add 1013 (c103 s h eq) (add 989 (c99 s h eq) (add 854 (c77 s h eq) (add 893 (c81 s h eq) (add 1569 (c118 s h eq) (add 1578 (c120 s h eq) (add 1602 (c122 s h eq) (add 1605 (c124 s h eq) (add 1737 (c130 s h eq) (add 1743 (c132 s h eq) (add 2133 (c137 s h eq) (add 1749 (c134 s h eq) (add 2037 (c136 s h eq) (add 1647 (c126 s h eq) (add 1650 (c128 s h eq) (add 721 (c427 s h eq) (add 698 (c426 s h eq) (add 679 (c356 s h eq) (add 595 (c322 s h eq) (add 682 (c436 s h eq) (add 490 (c1 s h) (add 1593 (c159 s h eq) (add 941 (c190 s h eq) (add 1558 (c435 s h eq) (add 807 (c437 s h eq) (add 827 (c164 s h eq) (add 845 (c171 s h eq) (add 1034 (c184 s h eq) (add 606 (c206 s h eq) (add 1575 (c213 s h eq) (add 809 (c242 s h eq) (add 1653 (c249 s h eq) (add 1746 (c250 s h eq) (add 612 (c430 s h eq) (add 803 (c5 s h) (add 1581 (c243 s h eq) (add 1557 (c247 s h eq) (add 1641 (c248 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c439 : Cut (present s) (2^809 ||| 2^1582) (2^1654) := propagate (add 606 (c204 s h eq) (add 612 (c296 s h eq) (add 0 (c430 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c440 : Cut (present s) (2^698 ||| 2^845) 0 := propagate (add 807 (c171 s h eq) (add 0 (c428 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c441 : Cut (present s) (2^698 ||| 2^827) 0 := propagate (add 936 (c89 s h eq) (add 1035 (c108 s h eq) (add 846 (c69 s h eq) (add 849 (c72 s h eq) (add 1011 (c101 s h eq) (add 852 (c75 s h eq) (add 987 (c97 s h eq) (add 891 (c80 s h eq) (add 831 (c65 s h eq) (add 941 (c190 s h eq) (add 845 (c440 s h eq) (add 843 (c434 s h eq) (add 825 (c433 s h eq) (add 939 (c192 s h eq) (add 855 (c191 s h eq) (add 801 (c163 s h eq) (add 807 (c164 s h eq) (add 915 (c168 s h eq) (add 1032 (c169 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c442 : Cut (present s) (2^809) (2^1747 ||| 2^1654 ||| 2^1576) := propagate (add 1599 (c231 s h eq) (add 1582 (c439 s h eq) (add 0 (c438 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c443 : Cut (present s) (2^803) (2^1747 ||| 2^1654 ||| 2^1576) := propagate (add 511 (c17 s h eq) (add 697 (c52 s h eq) (add 535 (c23 s h eq) (add 631 (c37 s h eq) (add 703 (c54 s h eq) (add 499 (c14 s h eq) (add 727 (c60 s h eq) (add 691 (c50 s h eq) (add 685 (c47 s h eq) (add 586 (c30 s h eq) (add 607 (c424 s h eq) (add 676 (c44 s h eq) (add 936 (c89 s h eq) (add 1035 (c108 s h eq) (add 846 (c69 s h eq) (add 849 (c72 s h eq) (add 1011 (c101 s h eq) (add 852 (c75 s h eq) (add 987 (c97 s h eq) (add 891 (c80 s h eq) (add 831 (c65 s h eq) (add 698 (c426 s h eq) (add 941 (c190 s h eq) (add 845 (c440 s h eq) (add 843 (c434 s h eq) (add 825 (c433 s h eq) (add 721 (c427 s h eq) (add 679 (c356 s h eq) (add 595 (c322 s h eq) (add 682 (c436 s h eq) (add 490 (c1 s h) (add 939 (c192 s h eq) (add 855 (c191 s h eq) (add 915 (c212 s h eq) (add 801 (c217 s h eq) (add 1582 (c295 s h eq) (add 1599 (c438 s h eq) (add 1558 (c435 s h eq) (add 807 (c244 s h eq) (add 1032 (c216 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c444 : Cut (present s) 0 (2^1747 ||| 2^1654 ||| 2^1576) := propagate (add 833 (c66 s h eq) (add 917 (c407 s h eq) (add 938 (c91 s h eq) (add 1037 (c110 s h eq) (add 848 (c71 s h eq) (add 2387 (c141 s h eq) (add 851 (c74 s h eq) (add 1013 (c103 s h eq) (add 989 (c99 s h eq) (add 854 (c77 s h eq) (add 893 (c81 s h eq) (add 698 (c426 s h eq) (add 827 (c441 s h eq) (add 845 (c440 s h eq) (add 941 (c190 s h eq) (add 809 (c442 s h eq) (add 803 (c443 s h eq) (add 1034 (c5 s h) (add 1599 (c234 s h eq) (add 1582 (c297 s h eq) (add 0 (c438 s h eq) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c445 : Cut (present s) (2^698 ||| 2^1747) 0 := propagate (add 833 (c66 s h eq) (add 938 (c91 s h eq) (add 1037 (c110 s h eq) (add 848 (c71 s h eq) (add 2387 (c141 s h eq) (add 851 (c74 s h eq) (add 1013 (c103 s h eq) (add 989 (c99 s h eq) (add 854 (c77 s h eq) (add 893 (c81 s h eq) (add 917 (c407 s h eq) (add 936 (c89 s h eq) (add 1035 (c108 s h eq) (add 846 (c69 s h eq) (add 849 (c72 s h eq) (add 1011 (c101 s h eq) (add 852 (c75 s h eq) (add 987 (c97 s h eq) (add 891 (c80 s h eq) (add 831 (c65 s h eq) (add 827 (c441 s h eq) (add 941 (c190 s h eq) (add 845 (c440 s h eq) (add 843 (c434 s h eq) (add 825 (c433 s h eq) (add 939 (c192 s h eq) (add 855 (c191 s h eq) (add 803 (c309 s h eq) (add 801 (c311 s h eq) (add 1032 (c313 s h eq) (add 809 (c401 s h eq) (add 1034 (c5 s h) (add 915 (c402 s h eq) (add 807 (c184 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c446 : Cut (present s) (2^1034) (2^1654) := propagate (add 936 (c89 s h eq) (add 1035 (c108 s h eq) (add 846 (c69 s h eq) (add 849 (c72 s h eq) (add 1011 (c101 s h eq) (add 852 (c75 s h eq) (add 987 (c97 s h eq) (add 891 (c80 s h eq) (add 831 (c65 s h eq) (add 1024 (c107 s h eq) (add 898 (c83 s h eq) (add 901 (c84 s h eq) (add 904 (c85 s h eq) (add 1036 (c109 s h eq) (add 1039 (c111 s h eq) (add 1042 (c112 s h eq) (add 1045 (c113 s h eq) (add 919 (c86 s h eq) (add 925 (c87 s h eq) (add 928 (c88 s h eq) (add 1060 (c114 s h eq) (add 937 (c90 s h eq) (add 811 (c64 s h eq) (add 2350 (c139 s h eq) (add 943 (c92 s h eq) (add 946 (c93 s h eq) (add 949 (c94 s h eq) (add 1081 (c115 s h eq) (add 835 (c67 s h eq) (add 2374 (c140 s h eq) (add 838 (c68 s h eq) (add 970 (c95 s h eq) (add 847 (c70 s h eq) (add 976 (c96 s h eq) (add 1105 (c116 s h eq) (add 850 (c73 s h eq) (add 1108 (c117 s h eq) (add 853 (c76 s h eq) (add 859 (c78 s h eq) (add 988 (c98 s h eq) (add 994 (c100 s h eq) (add 1021 (c106 s h eq) (add 880 (c79 s h eq) (add 1012 (c102 s h eq) (add 1015 (c104 s h eq) (add 1018 (c105 s h eq) (add 895 (c82 s h eq) (add 698 (c426 s h eq) (add 1747 (c445 s h eq) (add 1576 (c444 s h eq) (add 1084 (c294 s h eq) (add 1033 (c293 s h eq) (add 991 (c292 s h eq) (add 940 (c291 s h eq) (add 1000 (c288 s h eq) (add 844 (c287 s h eq) (add 808 (c286 s h eq) (add 790 (c285 s h eq) (add 1032 (c284 s h eq) (add 941 (c190 s h eq) (add 845 (c440 s h eq) (add 843 (c434 s h eq) (add 825 (c433 s h eq) (add 892 (c318 s h eq) (add 832 (c215 s h eq) (add 814 (c207 s h eq) (add 939 (c192 s h eq) (add 855 (c191 s h eq) (add 807 (c184 s h eq) (add 915 (c188 s h eq) (add 826 (c237 s h eq) (add 916 (c238 s h eq) (add 922 (c239 s h eq) (add 997 (c240 s h eq) (add 801 (c3 s h) (add 802 (c219 s h eq) (add 874 (c222 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c447 : Cut (present s) 0 (2^1654) := propagate (add 833 (c66 s h eq) (add 917 (c407 s h eq) (add 938 (c91 s h eq) (add 1037 (c110 s h eq) (add 848 (c71 s h eq) (add 2387 (c141 s h eq) (add 851 (c74 s h eq) (add 1013 (c103 s h eq) (add 989 (c99 s h eq) (add 854 (c77 s h eq) (add 893 (c81 s h eq) (add 936 (c89 s h eq) (add 1035 (c108 s h eq) (add 846 (c69 s h eq) (add 849 (c72 s h eq) (add 1011 (c101 s h eq) (add 852 (c75 s h eq) (add 987 (c97 s h eq) (add 891 (c80 s h eq) (add 831 (c65 s h eq) (add 698 (c426 s h eq) (add 941 (c190 s h eq) (add 855 (c191 s h eq) (add 939 (c192 s h eq) (add 845 (c440 s h eq) (add 825 (c433 s h eq) (add 843 (c434 s h eq) (add 827 (c441 s h eq) (add 1747 (c445 s h eq) (add 1576 (c444 s h eq) (add 809 (c282 s h eq) (add 1032 (c284 s h eq) (add 1034 (c446 s h eq) (add 803 (c5 s h) (add 606 (c203 s h eq) (add 915 (c212 s h eq) (add 801 (c217 s h eq) (add 612 (c430 s h eq) (add 807 (c3 s h) (add 0 (c283 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c448 : Cut (present s) (2^1575) 0 := propagate (add 1654 (c447 s h eq) (add 0 (c214 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c449 : Cut (present s) (2^803) 0 := propagate (add 1654 (c447 s h eq) (add 0 (c298 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c450 : Cut (present s) (2^827) 0 := propagate (add 1654 (c447 s h eq) (add 0 (c299 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c451 : Cut (present s) (2^845) 0 := propagate (add 1654 (c447 s h eq) (add 0 (c300 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c452 : Cut (present s) (2^941) 0 := propagate (add 1654 (c447 s h eq) (add 0 (c301 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c453 : Cut (present s) (2^1034) 0 := propagate (add 1654 (c447 s h eq) (add 0 (c302 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c454 : Cut (present s) (2^1557) 0 := propagate (add 1654 (c447 s h eq) (add 0 (c303 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c455 : Cut (present s) (2^1581) 0 := propagate (add 1654 (c447 s h eq) (add 0 (c304 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c456 : Cut (present s) (2^1593) 0 := propagate (add 1654 (c447 s h eq) (add 0 (c305 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c457 : Cut (present s) (2^1641) 0 := propagate (add 1654 (c447 s h eq) (add 0 (c306 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c458 : Cut (present s) (2^1653) 0 := propagate (add 1654 (c447 s h eq) (add 0 (c307 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c459 : Cut (present s) (2^1746) 0 := propagate (add 1654 (c447 s h eq) (add 0 (c308 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c460 : Cut (present s) 0 (2^809) := propagate (add 1034 (c453 s h eq) (add 893 (c81 s h eq) (add 854 (c77 s h eq) (add 989 (c99 s h eq) (add 1013 (c103 s h eq) (add 851 (c74 s h eq) (add 2387 (c141 s h eq) (add 848 (c71 s h eq) (add 827 (c450 s h eq) (add 941 (c452 s h eq) (add 1037 (c110 s h eq) (add 938 (c91 s h eq) (add 917 (c407 s h eq) (add 845 (c451 s h eq) (add 803 (c449 s h eq) (add 833 (c66 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c461 : Cut (present s) 0 (2^1599) := propagate (add 1746 (c459 s h eq) (add 1650 (c128 s h eq) (add 1647 (c126 s h eq) (add 2037 (c136 s h eq) (add 1749 (c134 s h eq) (add 2133 (c137 s h eq) (add 1575 (c448 s h eq) (add 1743 (c132 s h eq) (add 1737 (c130 s h eq) (add 1605 (c124 s h eq) (add 1602 (c122 s h eq) (add 1581 (c455 s h eq) (add 1653 (c458 s h eq) (add 1557 (c454 s h eq) (add 1578 (c120 s h eq) (add 1593 (c456 s h eq) (add 1569 (c118 s h eq) (add 1641 (c457 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c462 : Cut (present s) 0 0 := propagate (add 1599 (c461 s h eq) (add 809 (c460 s h eq) (add 0 (c231 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
theorem close : False := c462 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch16x192
