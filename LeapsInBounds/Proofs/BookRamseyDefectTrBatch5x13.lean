module
public import LeapsInBounds.Proofs.BookRamseyDefectTrColorCut
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch5x13
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {r d : Mat} (s : Layout r 5) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 134883440)
include s h in
private theorem c0 : Cut (present s) 0 1250203617672019413610114405778813575472092973104240490625590747325985250727537275963593923215047812246670118476965024716140684805237838076028669815917163575638374400770182510015894834799537728504060428156524849419259950488704851714690487450477521400694151976630994663124644761560590259286621245883727797281978065551376315177196673802202202896388899273714248379158230310815567002682304895280095185236238370191296969649653687459132271539703260805005313151956895840877651720768559100509174275573602229032086785933382550456295756485759178715467905842625863715326750087286430781361881267366108573784512826474777812377308989939572294612216696537088 := fullCut s h 0 0 (by decide +kernel)
include s h in
private theorem c1 : Cut (present s) 0 137010407035339118972270814328505502898138251420053734204586243235992589071406151366343963802975699827327552043936524968442795866753012364212655037418662121786068610864440813013445931190723593222327836665024167764090928590727375886014453332338654256417260431618817868550687954254466849615981574420907476680048334114285177315294479695592521026377360652990440490127557481254250818559185726792585352720231718658397226603713897698063854358952139479318528 := fullCut s h 0 1 (by decide +kernel)
include s h in
private theorem c2 : Cut (present s) 0 6287438282025973532624054549081608215611591848536049934965481738804072897712955831715854870656470470484207402322969967396341823210744502515658923622168495399390575202951034319579102977018486109428531250898094759934291310033927146317998268037903473377938323648699669994869186169960827040675030148356579352969966498881968212793819061270420585932877094402647033065711995665571274334138151723153892419503082627512551450177585246026987813517298171437295887285452892733132216020728266793256636619184584025310382324801330350359520365598959979919100043783293107858831304080474280037528094431371803399822019363646205067922199302822497448605641885409426048963694695818620433334272 := fullCut s h 0 2 (by decide +kernel)
include s h in
private theorem c3 : Cut (present s) 0 14506540244799649295363967385455357530167665197581817258227452753263861027726581683835167843848206074208509882530346569503929029903705690223358211215164865907075330833218501307670133504026832105360090215046001428377693451976943315066681269571522579952356000424499947377318738606154760368740373933338824698958058186479245341989971249747851675002795397751979716111805733743257760322167031876012177149805785648273814816583093059584 := fullCut s h 1 0 (by decide +kernel)
include s h in
private theorem c4 : Cut (present s) 0 4417837447841865900066689543189578896986287084293146542598139064537288903714291130234725768672139304101941206953318266262391852701848091232306005724741015368345667770284902425217887446737044835351136985018733322472908570368728067551722810828752336802977773745210430689637686590582072706380337480545111720988493163381069581789142662681431500768730535405525223166521026714475141791584450904936901764060383301019040413213526301121996543973989800198728118130903811672635877717733206903995134686249573571987958859795986334622143661597214594843307298191655380027497468887751886189511047485372259834819375655422421869257205080789996043382460849809684472762845663197717685239385873848706692261061553665258165576704496500736 := fullCut s h 1 1 (by decide +kernel)
include s h in
private theorem c5 : Cut (present s) 0 1250203617672019413610114405778813575472092973104240490625590747325985250727537275963593923215047812246670118476965060915280388261748694929689200156526359977280957380071886994929449573743180691978661162777995139410383209844289880256406292796638917384648847132773902205811731680005285146188138424231256129228530425234974988417959786301266734886710745890311458256999804336475325237421597171872201325125100908967119920905590389127263879876678647454304230639309839797726824223350733179927642900742166495532989520612367102565927394746126846255479231442802865181830256483090522360301712434108565460683022623736078433254907042002319255639317314273280 := fullCut s h 2 0 (by decide +kernel)
include s h in
private theorem c6 : Cut (present s) 0 4417837447841865900066689543189578896986287084293146542598139064537288903714291130234725768672139304101941206953318266262391852701848091232306005724741015368345667770284902425217887446737117233630543898040447029793969251587120870836888769432161306630087251632496357501828748798183533716385054943699265204872580370421038060172625069369821149253207911457478916049308719449650097435856702077758571618221895759816286134843762998647120279196346757307556909988244846200427836307480981079078556675248936451864344322378025330851056463104671115117038976082386615840350979058966941471550187485672804274856594171559717377385951195109522835032427021334745245985691039456911321522512335445807034963731504656657600663969951907840 := fullCut s h 2 1 (by decide +kernel)
include s h in
private theorem c7 : Cut (present s) 0 2352409944012277675519151625596044651051550471929469924284638281454235625334777651754058624670157250036646537411510057835360091379492596229355862042078397085915268015147096896731032487425376765938325050994037027448789299595459064444718474773460876867161785581722944318188245906100178817658481883140860107653588433502853217281345674885336304511505278441452231687813636081010842167479836165945401535224487009240087107661572950286316374406539666556835147830704032970461062687079212473053870491428369379362702909906736177116811546393720710683776999811580847995250280596798189676955918753368902877394543214703011917788761376433327214805989467414184188414609848369620885980121857329698978271581595054272342197886580206046543872 := fullCut s h 2 2 (by decide +kernel)
include s h eq in
private theorem c8 : Cut (present s) (2^423) 0 := oneCut s h eq 423 5132 (by decide +kernel)
include s h eq in
private theorem c9 : Cut (present s) (2^441) 0 := oneCut s h eq 441 1040 (by decide +kernel)
include s h eq in
private theorem c10 : Cut (present s) (2^459) 0 := oneCut s h eq 459 5272 (by decide +kernel)
include s h eq in
private theorem c11 : Cut (present s) (2^495) 0 := oneCut s h eq 495 5156 (by decide +kernel)
include s h eq in
private theorem c12 : Cut (present s) (2^496) 0 := oneCut s h eq 496 5156 (by decide +kernel)
include s h eq in
private theorem c13 : Cut (present s) (2^497) 0 := oneCut s h eq 497 5156 (by decide +kernel)
include s h eq in
private theorem c14 : Cut (present s) (2^498) 0 := oneCut s h eq 498 5254 (by decide +kernel)
include s h eq in
private theorem c15 : Cut (present s) (2^501) 0 := oneCut s h eq 501 5157 (by decide +kernel)
include s h eq in
private theorem c16 : Cut (present s) (2^516) 0 := oneCut s h eq 516 1028 (by decide +kernel)
include s h eq in
private theorem c17 : Cut (present s) (2^519) 0 := oneCut s h eq 519 1028 (by decide +kernel)
include s h eq in
private theorem c18 : Cut (present s) (2^531) 0 := oneCut s h eq 531 5137 (by decide +kernel)
include s h eq in
private theorem c19 : Cut (present s) (2^532) 0 := oneCut s h eq 532 5137 (by decide +kernel)
include s h eq in
private theorem c20 : Cut (present s) (2^533) 0 := oneCut s h eq 533 5137 (by decide +kernel)
include s h eq in
private theorem c21 : Cut (present s) (2^534) 0 := oneCut s h eq 534 5138 (by decide +kernel)
include s h eq in
private theorem c22 : Cut (present s) (2^537) 0 := oneCut s h eq 537 1040 (by decide +kernel)
include s h eq in
private theorem c23 : Cut (present s) (2^543) 0 := oneCut s h eq 543 5157 (by decide +kernel)
include s h eq in
private theorem c24 : Cut (present s) (2^555) 0 := oneCut s h eq 555 5169 (by decide +kernel)
include s h eq in
private theorem c25 : Cut (present s) (2^585) 0 := oneCut s h eq 585 5139 (by decide +kernel)
include s h eq in
private theorem c26 : Cut (present s) (2^586) 0 := oneCut s h eq 586 5139 (by decide +kernel)
include s h eq in
private theorem c27 : Cut (present s) (2^587) 0 := oneCut s h eq 587 5139 (by decide +kernel)
include s h eq in
private theorem c28 : Cut (present s) (2^594) 0 := oneCut s h eq 594 5254 (by decide +kernel)
include s h eq in
private theorem c29 : Cut (present s) (2^597) 0 := oneCut s h eq 597 5187 (by decide +kernel)
include s h eq in
private theorem c30 : Cut (present s) (2^603) 0 := oneCut s h eq 603 5193 (by decide +kernel)
include s h eq in
private theorem c31 : Cut (present s) (2^604) 0 := oneCut s h eq 604 5193 (by decide +kernel)
include s h eq in
private theorem c32 : Cut (present s) (2^605) 0 := oneCut s h eq 605 5193 (by decide +kernel)
include s h eq in
private theorem c33 : Cut (present s) (2^606) 0 := oneCut s h eq 606 5194 (by decide +kernel)
include s h eq in
private theorem c34 : Cut (present s) (2^609) 0 := oneCut s h eq 609 1088 (by decide +kernel)
include s h eq in
private theorem c35 : Cut (present s) (2^612) 0 := oneCut s h eq 612 1032 (by decide +kernel)
include s h eq in
private theorem c36 : Cut (present s) (2^615) 0 := oneCut s h eq 615 1032 (by decide +kernel)
include s h eq in
private theorem c37 : Cut (present s) (2^627) 0 := oneCut s h eq 627 5137 (by decide +kernel)
include s h eq in
private theorem c38 : Cut (present s) (2^628) 0 := oneCut s h eq 628 5137 (by decide +kernel)
include s h eq in
private theorem c39 : Cut (present s) (2^629) 0 := oneCut s h eq 629 5137 (by decide +kernel)
include s h eq in
private theorem c40 : Cut (present s) (2^630) 0 := oneCut s h eq 630 4306 (by decide +kernel)
include s h eq in
private theorem c41 : Cut (present s) (2^633) 0 := oneCut s h eq 633 4179 (by decide +kernel)
include s h eq in
private theorem c42 : Cut (present s) (2^639) 0 := oneCut s h eq 639 5139 (by decide +kernel)
include s h eq in
private theorem c43 : Cut (present s) (2^648) 0 := oneCut s h eq 648 5208 (by decide +kernel)
include s h eq in
private theorem c44 : Cut (present s) (2^651) 0 := oneCut s h eq 651 5139 (by decide +kernel)
include s h eq in
private theorem c45 : Cut (present s) (2^675) 0 := oneCut s h eq 675 5217 (by decide +kernel)
include s h eq in
private theorem c46 : Cut (present s) (2^676) 0 := oneCut s h eq 676 5217 (by decide +kernel)
include s h eq in
private theorem c47 : Cut (present s) (2^677) 0 := oneCut s h eq 677 5217 (by decide +kernel)
include s h eq in
private theorem c48 : Cut (present s) (2^681) 0 := oneCut s h eq 681 5139 (by decide +kernel)
include s h eq in
private theorem c49 : Cut (present s) (2^682) 0 := oneCut s h eq 682 5139 (by decide +kernel)
include s h eq in
private theorem c50 : Cut (present s) (2^683) 0 := oneCut s h eq 683 5139 (by decide +kernel)
include s h eq in
private theorem c51 : Cut (present s) (2^684) 0 := oneCut s h eq 684 5164 (by decide +kernel)
include s h eq in
private theorem c52 : Cut (present s) (2^685) 0 := oneCut s h eq 685 5164 (by decide +kernel)
include s h eq in
private theorem c53 : Cut (present s) (2^686) 0 := oneCut s h eq 686 5164 (by decide +kernel)
include s h eq in
private theorem c54 : Cut (present s) (2^687) 0 := oneCut s h eq 687 5157 (by decide +kernel)
include s h eq in
private theorem c55 : Cut (present s) (2^688) 0 := oneCut s h eq 688 5157 (by decide +kernel)
include s h eq in
private theorem c56 : Cut (present s) (2^689) 0 := oneCut s h eq 689 5157 (by decide +kernel)
include s h eq in
private theorem c57 : Cut (present s) (2^697) 0 := oneCut s h eq 697 5260 (by decide +kernel)
include s h eq in
private theorem c58 : Cut (present s) (2^698) 0 := oneCut s h eq 698 5260 (by decide +kernel)
include s h eq in
private theorem c59 : Cut (present s) (2^699) 0 := oneCut s h eq 699 5193 (by decide +kernel)
include s h eq in
private theorem c60 : Cut (present s) (2^700) 0 := oneCut s h eq 700 5193 (by decide +kernel)
include s h eq in
private theorem c61 : Cut (present s) (2^701) 0 := oneCut s h eq 701 5193 (by decide +kernel)
include s h eq in
private theorem c62 : Cut (present s) (2^702) 0 := oneCut s h eq 702 5194 (by decide +kernel)
include s h eq in
private theorem c63 : Cut (present s) (2^705) 0 := oneCut s h eq 705 1088 (by decide +kernel)
include s h eq in
private theorem c64 : Cut (present s) (2^708) 0 := oneCut s h eq 708 4204 (by decide +kernel)
include s h eq in
private theorem c65 : Cut (present s) (2^711) 0 := oneCut s h eq 711 4204 (by decide +kernel)
include s h eq in
private theorem c66 : Cut (present s) (2^723) 0 := oneCut s h eq 723 4209 (by decide +kernel)
include s h eq in
private theorem c67 : Cut (present s) (2^724) 0 := oneCut s h eq 724 4209 (by decide +kernel)
include s h eq in
private theorem c68 : Cut (present s) (2^725) 0 := oneCut s h eq 725 4209 (by decide +kernel)
include s h eq in
private theorem c69 : Cut (present s) (2^726) 0 := oneCut s h eq 726 4210 (by decide +kernel)
include s h eq in
private theorem c70 : Cut (present s) (2^729) 0 := oneCut s h eq 729 4179 (by decide +kernel)
include s h eq in
private theorem c71 : Cut (present s) (2^735) 0 := oneCut s h eq 735 4209 (by decide +kernel)
include s h eq in
private theorem c72 : Cut (present s) (2^807) 0 := oneCut s h eq 807 5164 (by decide +kernel)
include s h eq in
private theorem c73 : Cut (present s) (2^808) 0 := oneCut s h eq 808 5164 (by decide +kernel)
include s h eq in
private theorem c74 : Cut (present s) (2^811) 0 := oneCut s h eq 811 5134 (by decide +kernel)
include s h eq in
private theorem c75 : Cut (present s) (2^814) 0 := oneCut s h eq 814 5390 (by decide +kernel)
include s h eq in
private theorem c76 : Cut (present s) (2^825) 0 := oneCut s h eq 825 5138 (by decide +kernel)
include s h eq in
private theorem c77 : Cut (present s) (2^826) 0 := oneCut s h eq 826 5138 (by decide +kernel)
include s h eq in
private theorem c78 : Cut (present s) (2^835) 0 := oneCut s h eq 835 5266 (by decide +kernel)
include s h eq in
private theorem c79 : Cut (present s) (2^838) 0 := oneCut s h eq 838 5139 (by decide +kernel)
include s h eq in
private theorem c80 : Cut (present s) (2^846) 0 := oneCut s h eq 846 5202 (by decide +kernel)
include s h eq in
private theorem c81 : Cut (present s) (2^847) 0 := oneCut s h eq 847 5202 (by decide +kernel)
include s h eq in
private theorem c82 : Cut (present s) (2^849) 0 := oneCut s h eq 849 5139 (by decide +kernel)
include s h eq in
private theorem c83 : Cut (present s) (2^850) 0 := oneCut s h eq 850 5139 (by decide +kernel)
include s h eq in
private theorem c84 : Cut (present s) (2^852) 0 := oneCut s h eq 852 5388 (by decide +kernel)
include s h eq in
private theorem c85 : Cut (present s) (2^853) 0 := oneCut s h eq 853 5260 (by decide +kernel)
include s h eq in
private theorem c86 : Cut (present s) (2^874) 0 := oneCut s h eq 874 5409 (by decide +kernel)
include s h eq in
private theorem c87 : Cut (present s) (2^880) 0 := oneCut s h eq 880 1056 (by decide +kernel)
include s h eq in
private theorem c88 : Cut (present s) (2^891) 0 := oneCut s h eq 891 5409 (by decide +kernel)
include s h eq in
private theorem c89 : Cut (present s) (2^901) 0 := oneCut s h eq 901 4396 (by decide +kernel)
include s h eq in
private theorem c90 : Cut (present s) (2^904) 0 := oneCut s h eq 904 4396 (by decide +kernel)
include s h eq in
private theorem c91 : Cut (present s) (2^915) 0 := oneCut s h eq 915 5153 (by decide +kernel)
include s h eq in
private theorem c92 : Cut (present s) (2^916) 0 := oneCut s h eq 916 5153 (by decide +kernel)
include s h eq in
private theorem c93 : Cut (present s) (2^922) 0 := oneCut s h eq 922 5139 (by decide +kernel)
include s h eq in
private theorem c94 : Cut (present s) (2^925) 0 := oneCut s h eq 925 5156 (by decide +kernel)
include s h eq in
private theorem c95 : Cut (present s) (2^928) 0 := oneCut s h eq 928 1056 (by decide +kernel)
include s h eq in
private theorem c96 : Cut (present s) (2^939) 0 := oneCut s h eq 939 5169 (by decide +kernel)
include s h eq in
private theorem c97 : Cut (present s) (2^940) 0 := oneCut s h eq 940 5169 (by decide +kernel)
include s h eq in
private theorem c98 : Cut (present s) (2^946) 0 := oneCut s h eq 946 5139 (by decide +kernel)
include s h eq in
private theorem c99 : Cut (present s) (2^949) 0 := oneCut s h eq 949 4396 (by decide +kernel)
include s h eq in
private theorem c100 : Cut (present s) (2^952) 0 := oneCut s h eq 952 4396 (by decide +kernel)
include s h eq in
private theorem c101 : Cut (present s) (2^970) 0 := oneCut s h eq 970 1088 (by decide +kernel)
include s h eq in
private theorem c102 : Cut (present s) (2^976) 0 := oneCut s h eq 976 5476 (by decide +kernel)
include s h eq in
private theorem c103 : Cut (present s) (2^987) 0 := oneCut s h eq 987 1088 (by decide +kernel)
include s h eq in
private theorem c104 : Cut (present s) (2^988) 0 := oneCut s h eq 988 1088 (by decide +kernel)
include s h eq in
private theorem c105 : Cut (present s) (2^991) 0 := oneCut s h eq 991 1088 (by decide +kernel)
include s h eq in
private theorem c106 : Cut (present s) (2^994) 0 := oneCut s h eq 994 1088 (by decide +kernel)
include s h eq in
private theorem c107 : Cut (present s) (2^997) 0 := oneCut s h eq 997 5132 (by decide +kernel)
include s h eq in
private theorem c108 : Cut (present s) (2^1000) 0 := oneCut s h eq 1000 5164 (by decide +kernel)
include s h eq in
private theorem c109 : Cut (present s) (2^1011) 0 := oneCut s h eq 1011 5139 (by decide +kernel)
include s h eq in
private theorem c110 : Cut (present s) (2^1012) 0 := oneCut s h eq 1012 5139 (by decide +kernel)
include s h eq in
private theorem c111 : Cut (present s) (2^1015) 0 := oneCut s h eq 1015 1026 (by decide +kernel)
include s h eq in
private theorem c112 : Cut (present s) (2^1018) 0 := oneCut s h eq 1018 4179 (by decide +kernel)
include s h eq in
private theorem c113 : Cut (present s) (2^1024) 0 := oneCut s h eq 1024 5201 (by decide +kernel)
include s h eq in
private theorem c114 : Cut (present s) (2^1035) 0 := oneCut s h eq 1035 1088 (by decide +kernel)
include s h eq in
private theorem c115 : Cut (present s) (2^1036) 0 := oneCut s h eq 1036 1088 (by decide +kernel)
include s h eq in
private theorem c116 : Cut (present s) (2^1039) 0 := oneCut s h eq 1039 4186 (by decide +kernel)
include s h eq in
private theorem c117 : Cut (present s) (2^1042) 0 := oneCut s h eq 1042 4179 (by decide +kernel)
include s h eq in
private theorem c118 : Cut (present s) (2^1045) 0 := oneCut s h eq 1045 5196 (by decide +kernel)
include s h eq in
private theorem c119 : Cut (present s) (2^1048) 0 := oneCut s h eq 1048 1088 (by decide +kernel)
include s h eq in
private theorem c120 : Cut (present s) (2^1060) 0 := oneCut s h eq 1060 5153 (by decide +kernel)
include s h eq in
private theorem c121 : Cut (present s) (2^1081) 0 := oneCut s h eq 1081 5224 (by decide +kernel)
include s h eq in
private theorem c122 : Cut (present s) (2^1084) 0 := oneCut s h eq 1084 1088 (by decide +kernel)
include s h eq in
private theorem c123 : Cut (present s) (2^1108) 0 := oneCut s h eq 1108 4209 (by decide +kernel)
include s h eq in
private theorem c124 : Cut (present s) (2^1323) 0 := oneCut s h eq 1323 5169 (by decide +kernel)
include s h eq in
private theorem c125 : Cut (present s) (2^1419) 0 := oneCut s h eq 1419 5139 (by decide +kernel)
include s h eq in
private theorem c126 : Cut (present s) (2^1468) 0 := oneCut s h eq 1468 5164 (by decide +kernel)
include s h eq in
private theorem c127 : Cut (present s) (2^1492) 0 := oneCut s h eq 1492 4209 (by decide +kernel)
include s h eq in
private theorem c128 : Cut (present s) (2^1575) 0 := oneCut s h eq 1575 5164 (by decide +kernel)
include s h eq in
private theorem c129 : Cut (present s) (2^1576) 0 := oneCut s h eq 1576 5164 (by decide +kernel)
include s h eq in
private theorem c130 : Cut (present s) (2^1577) 0 := oneCut s h eq 1577 5164 (by decide +kernel)
include s h eq in
private theorem c131 : Cut (present s) (2^1578) 0 := oneCut s h eq 1578 5644 (by decide +kernel)
include s h eq in
private theorem c132 : Cut (present s) (2^1579) 0 := oneCut s h eq 1579 5260 (by decide +kernel)
include s h eq in
private theorem c133 : Cut (present s) (2^1580) 0 := oneCut s h eq 1580 5260 (by decide +kernel)
include s h eq in
private theorem c134 : Cut (present s) (2^1593) 0 := oneCut s h eq 1593 1040 (by decide +kernel)
include s h eq in
private theorem c135 : Cut (present s) (2^1594) 0 := oneCut s h eq 1594 1040 (by decide +kernel)
include s h eq in
private theorem c136 : Cut (present s) (2^1595) 0 := oneCut s h eq 1595 1040 (by decide +kernel)
include s h eq in
private theorem c137 : Cut (present s) (2^1599) 0 := oneCut s h eq 1599 5649 (by decide +kernel)
include s h eq in
private theorem c138 : Cut (present s) (2^1600) 0 := oneCut s h eq 1600 5649 (by decide +kernel)
include s h eq in
private theorem c139 : Cut (present s) (2^1603) 0 := oneCut s h eq 1603 5266 (by decide +kernel)
include s h eq in
private theorem c140 : Cut (present s) (2^1604) 0 := oneCut s h eq 1604 5266 (by decide +kernel)
include s h eq in
private theorem c141 : Cut (present s) (2^1605) 0 := oneCut s h eq 1605 1040 (by decide +kernel)
include s h eq in
private theorem c142 : Cut (present s) (2^1606) 0 := oneCut s h eq 1606 1040 (by decide +kernel)
include s h eq in
private theorem c143 : Cut (present s) (2^1607) 0 := oneCut s h eq 1607 1040 (by decide +kernel)
include s h eq in
private theorem c144 : Cut (present s) (2^1613) 0 := oneCut s h eq 1613 5649 (by decide +kernel)
include s h eq in
private theorem c145 : Cut (present s) (2^1616) 0 := oneCut s h eq 1616 5146 (by decide +kernel)
include s h eq in
private theorem c146 : Cut (present s) (2^1619) 0 := oneCut s h eq 1619 1040 (by decide +kernel)
include s h eq in
private theorem c147 : Cut (present s) (2^1622) 0 := oneCut s h eq 1622 5260 (by decide +kernel)
include s h eq in
private theorem c148 : Cut (present s) (2^1625) 0 := oneCut s h eq 1625 5657 (by decide +kernel)
include s h eq in
private theorem c149 : Cut (present s) (2^1641) 0 := oneCut s h eq 1641 5665 (by decide +kernel)
include s h eq in
private theorem c150 : Cut (present s) (2^1642) 0 := oneCut s h eq 1642 5665 (by decide +kernel)
include s h eq in
private theorem c151 : Cut (present s) (2^1647) 0 := oneCut s h eq 1647 1056 (by decide +kernel)
include s h eq in
private theorem c152 : Cut (present s) (2^1648) 0 := oneCut s h eq 1648 1056 (by decide +kernel)
include s h eq in
private theorem c153 : Cut (present s) (2^1649) 0 := oneCut s h eq 1649 1056 (by decide +kernel)
include s h eq in
private theorem c154 : Cut (present s) (2^1650) 0 := oneCut s h eq 1650 5412 (by decide +kernel)
include s h eq in
private theorem c155 : Cut (present s) (2^1652) 0 := oneCut s h eq 1652 5412 (by decide +kernel)
include s h eq in
private theorem c156 : Cut (present s) (2^1653) 0 := oneCut s h eq 1653 1056 (by decide +kernel)
include s h eq in
private theorem c157 : Cut (present s) (2^1654) 0 := oneCut s h eq 1654 1056 (by decide +kernel)
include s h eq in
private theorem c158 : Cut (present s) (2^1655) 0 := oneCut s h eq 1655 1056 (by decide +kernel)
include s h eq in
private theorem c159 : Cut (present s) (2^1661) 0 := oneCut s h eq 1661 5665 (by decide +kernel)
include s h eq in
private theorem c160 : Cut (present s) (2^1670) 0 := oneCut s h eq 1670 5132 (by decide +kernel)
include s h eq in
private theorem c161 : Cut (present s) (2^1673) 0 := oneCut s h eq 1673 1056 (by decide +kernel)
include s h eq in
private theorem c162 : Cut (present s) (2^1676) 0 := oneCut s h eq 1676 5164 (by decide +kernel)
include s h eq in
private theorem c163 : Cut (present s) (2^1679) 0 := oneCut s h eq 1679 1056 (by decide +kernel)
include s h eq in
private theorem c164 : Cut (present s) (2^1685) 0 := oneCut s h eq 1685 5137 (by decide +kernel)
include s h eq in
private theorem c165 : Cut (present s) (2^1691) 0 := oneCut s h eq 1691 1040 (by decide +kernel)
include s h eq in
private theorem c166 : Cut (present s) (2^1697) 0 := oneCut s h eq 1697 1056 (by decide +kernel)
include s h eq in
private theorem c167 : Cut (present s) (2^1703) 0 := oneCut s h eq 1703 1040 (by decide +kernel)
include s h eq in
private theorem c168 : Cut (present s) (2^1737) 0 := oneCut s h eq 1737 1088 (by decide +kernel)
include s h eq in
private theorem c169 : Cut (present s) (2^1738) 0 := oneCut s h eq 1738 1088 (by decide +kernel)
include s h eq in
private theorem c170 : Cut (present s) (2^1739) 0 := oneCut s h eq 1739 1088 (by decide +kernel)
include s h eq in
private theorem c171 : Cut (present s) (2^1743) 0 := oneCut s h eq 1743 5697 (by decide +kernel)
include s h eq in
private theorem c172 : Cut (present s) (2^1744) 0 := oneCut s h eq 1744 5697 (by decide +kernel)
include s h eq in
private theorem c173 : Cut (present s) (2^1749) 0 := oneCut s h eq 1749 1088 (by decide +kernel)
include s h eq in
private theorem c174 : Cut (present s) (2^1750) 0 := oneCut s h eq 1750 1088 (by decide +kernel)
include s h eq in
private theorem c175 : Cut (present s) (2^1751) 0 := oneCut s h eq 1751 1088 (by decide +kernel)
include s h eq in
private theorem c176 : Cut (present s) (2^1757) 0 := oneCut s h eq 1757 1088 (by decide +kernel)
include s h eq in
private theorem c177 : Cut (present s) (2^1760) 0 := oneCut s h eq 1760 1088 (by decide +kernel)
include s h eq in
private theorem c178 : Cut (present s) (2^1763) 0 := oneCut s h eq 1763 4683 (by decide +kernel)
include s h eq in
private theorem c179 : Cut (present s) (2^1766) 0 := oneCut s h eq 1766 1032 (by decide +kernel)
include s h eq in
private theorem c180 : Cut (present s) (2^1769) 0 := oneCut s h eq 1769 1032 (by decide +kernel)
include s h eq in
private theorem c181 : Cut (present s) (2^1772) 0 := oneCut s h eq 1772 4174 (by decide +kernel)
include s h eq in
private theorem c182 : Cut (present s) (2^1775) 0 := oneCut s h eq 1775 4174 (by decide +kernel)
include s h eq in
private theorem c183 : Cut (present s) (2^1781) 0 := oneCut s h eq 1781 5137 (by decide +kernel)
include s h eq in
private theorem c184 : Cut (present s) (2^1784) 0 := oneCut s h eq 1784 5138 (by decide +kernel)
include s h eq in
private theorem c185 : Cut (present s) (2^1787) 0 := oneCut s h eq 1787 4179 (by decide +kernel)
include s h eq in
private theorem c186 : Cut (present s) (2^1793) 0 := oneCut s h eq 1793 5201 (by decide +kernel)
include s h eq in
private theorem c187 : Cut (present s) (2^1796) 0 := oneCut s h eq 1796 5202 (by decide +kernel)
include s h eq in
private theorem c188 : Cut (present s) (2^1799) 0 := oneCut s h eq 1799 4179 (by decide +kernel)
include s h eq in
private theorem c189 : Cut (present s) (2^1829) 0 := oneCut s h eq 1829 5153 (by decide +kernel)
include s h eq in
private theorem c190 : Cut (present s) (2^1835) 0 := oneCut s h eq 1835 1088 (by decide +kernel)
include s h eq in
private theorem c191 : Cut (present s) (2^1838) 0 := oneCut s h eq 1838 5164 (by decide +kernel)
include s h eq in
private theorem c192 : Cut (present s) (2^1841) 0 := oneCut s h eq 1841 1056 (by decide +kernel)
include s h eq in
private theorem c193 : Cut (present s) (2^2037) 0 := oneCut s h eq 2037 1056 (by decide +kernel)
include s h eq in
private theorem c194 : Cut (present s) (2^2133) 0 := oneCut s h eq 2133 1088 (by decide +kernel)
include s h eq in
private theorem c195 : Cut (present s) (2^2219) 0 := oneCut s h eq 2219 5139 (by decide +kernel)
include s h eq in
private theorem c196 : Cut (present s) (2^2225) 0 := oneCut s h eq 2225 1056 (by decide +kernel)
include s h eq in
private theorem c197 : Cut (present s) (2^2350) 0 := oneCut s h eq 2350 5164 (by decide +kernel)
include s h eq in
private theorem c198 : Cut (present s) (2^2374) 0 := oneCut s h eq 2374 1040 (by decide +kernel)
include s h eq in
private theorem c199 : Cut (present s) (2^2387) 0 := oneCut s h eq 2387 1040 (by decide +kernel)
include s h eq in
private theorem c200 : Cut (present s) (2^2393) 0 := oneCut s h eq 2393 5164 (by decide +kernel)
include s h eq in
private theorem c201 : Cut (present s) (2^490 ||| 2^1570) 0 := pairCut s h eq 1570 490 403903568 (by decide +kernel)
include s h eq in
private theorem c202 : Cut (present s) (2^490 ||| 2^1582) 0 := pairCut s h eq 1582 490 75502668 (by decide +kernel)
include s h eq in
private theorem c203 : Cut (present s) (2^1557 ||| 2^1558) 0 := pairCut s h eq 1557 1558 33620481 (by decide +kernel)
include s h eq in
private theorem c204 : Cut (present s) (2^1558 ||| 2^1569) 0 := pairCut s h eq 1569 1558 33620481 (by decide +kernel)
include s h eq in
private theorem c205 : Cut (present s) (2^1558 ||| 2^1581) 0 := pairCut s h eq 1581 1558 33620481 (by decide +kernel)
include s h eq in
private theorem c206 : Cut (present s) (2^1558 ||| 2^1602) 0 := pairCut s h eq 1602 1558 100674680 (by decide +kernel)
include s h eq in
private theorem c207 : Cut (present s) (2^1558 ||| 2^1746) 0 := pairCut s h eq 1746 1558 100674680 (by decide +kernel)
include s h eq in
private theorem c208 : Cut (present s) (2^1557 ||| 2^1651) 0 := pairCut s h eq 1557 1651 167783544 (by decide +kernel)
include s h eq in
private theorem c209 : Cut (present s) (2^1569 ||| 2^1651) 0 := pairCut s h eq 1569 1651 100668496 (by decide +kernel)
include s h eq in
private theorem c210 : Cut (present s) (2^1581 ||| 2^1651) 0 := pairCut s h eq 1581 1651 338433112 (by decide +kernel)
include s h eq in
private theorem c211 : Cut (present s) (2^1559 ||| 2^1651) 0 := pairCut s h eq 1559 1651 167783544 (by decide +kernel)
include s h eq in
private theorem c212 : Cut (present s) (2^1571 ||| 2^1651) 0 := pairCut s h eq 1571 1651 167777360 (by decide +kernel)
include s h eq in
private theorem c213 : Cut (present s) (2^1583 ||| 2^1651) 0 := pairCut s h eq 1583 1651 338433112 (by decide +kernel)
include s h eq in
private theorem c214 : Cut (present s) (2^1601 ||| 2^1651) 0 := pairCut s h eq 1601 1651 167777297 (by decide +kernel)
include s h eq in
private theorem c215 : Cut (present s) (2^1602 ||| 2^1643) 0 := pairCut s h eq 1643 1602 167777313 (by decide +kernel)
include s h eq in
private theorem c216 : Cut (present s) (2^1602 ||| 2^1651 ||| 2^1664) 0 := manyCut s h eq {1602,1651,1664} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c217 : Cut (present s) (2^1602 ||| 2^1667) 0 := pairCut s h eq 1667 1602 100668513 (by decide +kernel)
include s h eq in
private theorem c218 : Cut (present s) (2^1602 ||| 2^1688) 0 := pairCut s h eq 1688 1602 1179666 (by decide +kernel)
include s h eq in
private theorem c219 : Cut (present s) (2^1651 ||| 2^1694) 0 := pairCut s h eq 1694 1651 2359332 (by decide +kernel)
include s h eq in
private theorem c220 : Cut (present s) (2^1602 ||| 2^1700) 0 := pairCut s h eq 1700 1602 1179666 (by decide +kernel)
include s h eq in
private theorem c221 : Cut (present s) (2^1602 ||| 2^1745) 0 := pairCut s h eq 1745 1602 167777377 (by decide +kernel)
include s h eq in
private theorem c222 : Cut (present s) (2^1602 ||| 2^1651 ||| 2^1748) 0 := manyCut s h eq {1602,1651,1748} {1,2} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c223 : Cut (present s) (2^1602 ||| 2^1651 ||| 2^1790) 0 := manyCut s h eq {1602,1651,1790} {2} {2} 0 (by decide +kernel)
include s h eq in
private theorem c224 : Cut (present s) (2^1602 ||| 2^1832) 0 := pairCut s h eq 1832 1602 340923744 (by decide +kernel)
include s h eq in
private theorem c225 : Cut (present s) (2^801 ||| 2^1746) 0 := pairCut s h eq 801 1746 71310658 (by decide +kernel)
include s h eq in
private theorem c226 : Cut (present s) (2^831 ||| 2^1746) 0 := pairCut s h eq 831 1746 151001162 (by decide +kernel)
include s h eq in
private theorem c227 : Cut (present s) (2^843 ||| 2^1746) 0 := pairCut s h eq 843 1746 151001666 (by decide +kernel)
include s h eq in
private theorem c228 : Cut (present s) (2^855 ||| 2^1746) 0 := pairCut s h eq 855 1746 67377730 (by decide +kernel)
include s h eq in
private theorem c229 : Cut (present s) (2^936 ||| 2^1746) 0 := pairCut s h eq 936 1746 100670018 (by decide +kernel)
include s h eq in
private theorem c230 : Cut (present s) (2^1032 ||| 2^1746) 0 := pairCut s h eq 1032 1746 71310658 (by decide +kernel)
include s h eq in
private theorem c231 : Cut (present s) (2^508 ||| 2^1570) 0 := pairCut s h eq 1570 508 436802640 (by decide +kernel)
include s h eq in
private theorem c232 : Cut (present s) (2^508 ||| 2^1582) 0 := pairCut s h eq 1582 508 67640460 (by decide +kernel)
include s h eq in
private theorem c233 : Cut (present s) (2^491 ||| 2^1570) 0 := pairCut s h eq 1570 491 403903568 (by decide +kernel)
include s h eq in
private theorem c234 : Cut (present s) (2^1557 ||| 2^1570) 0 := pairCut s h eq 1570 1557 33620481 (by decide +kernel)
include s h eq in
private theorem c235 : Cut (present s) (2^1557 ||| 2^1747) 0 := pairCut s h eq 1747 1557 100674680 (by decide +kernel)
include s h eq in
private theorem c236 : Cut (present s) (2^591 ||| 2^1602) 0 := pairCut s h eq 591 1602 470947858 (by decide +kernel)
include s h eq in
private theorem c237 : Cut (present s) (2^636 ||| 2^1602) 0 := pairCut s h eq 636 1602 336993298 (by decide +kernel)
include s h eq in
private theorem c238 : Cut (present s) (2^696 ||| 2^1602) 0 := pairCut s h eq 696 1602 100668520 (by decide +kernel)
include s h eq in
private theorem c239 : Cut (present s) (2^943 ||| 2^1602) 0 := pairCut s h eq 943 1602 1179666 (by decide +kernel)
include s h eq in
private theorem c240 : Cut (present s) (2^1651 ||| 2^1700) 0 := pairCut s h eq 1700 1651 2359332 (by decide +kernel)
include s h eq in
private theorem c241 : Cut (present s) (2^1651 ||| 2^1832) 0 := pairCut s h eq 1832 1651 341972578 (by decide +kernel)
include s h eq in
private theorem c242 : Cut (present s) (2^1559 ||| 2^1747) 0 := pairCut s h eq 1559 1747 167783544 (by decide +kernel)
include s h eq in
private theorem c243 : Cut (present s) (2^1571 ||| 2^1747) 0 := pairCut s h eq 1571 1747 71309898 (by decide +kernel)
include s h eq in
private theorem c244 : Cut (present s) (2^1583 ||| 2^1747) 0 := pairCut s h eq 1583 1747 307106382 (by decide +kernel)
include s h eq in
private theorem c245 : Cut (present s) (2^1601 ||| 2^1747) 0 := pairCut s h eq 1601 1747 167777297 (by decide +kernel)
include s h eq in
private theorem c246 : Cut (present s) (2^1643 ||| 2^1747) 0 := pairCut s h eq 1643 1747 167777313 (by decide +kernel)
include s h eq in
private theorem c247 : Cut (present s) (2^1664 ||| 2^1747) 0 := pairCut s h eq 1664 1747 100670026 (by decide +kernel)
include s h eq in
private theorem c248 : Cut (present s) (2^1667 ||| 2^1747) 0 := pairCut s h eq 1667 1747 71309898 (by decide +kernel)
include s h eq in
private theorem c249 : Cut (present s) (2^1694 ||| 2^1747) 0 := pairCut s h eq 1694 1747 100669514 (by decide +kernel)
include s h eq in
private theorem c250 : Cut (present s) (2^1745 ||| 2^1747) 0 := pairCut s h eq 1745 1747 37749312 (by decide +kernel)
include s h eq in
private theorem c251 : Cut (present s) (2^1747 ||| 2^1748) 0 := pairCut s h eq 1748 1747 4325442 (by decide +kernel)
include s h eq in
private theorem c252 : Cut (present s) (2^1747 ||| 2^1790) 0 := pairCut s h eq 1790 1747 37749312 (by decide +kernel)
include s h eq in
private theorem c253 : Cut (present s) (2^1747 ||| 2^1832) 0 := pairCut s h eq 1832 1747 4325442 (by decide +kernel)
include s h eq in
private theorem c254 : Cut (present s) (2^1570 ||| 2^1746) 0 := pairCut s h eq 1570 1746 71309898 (by decide +kernel)
include s h eq in
private theorem c255 : Cut (present s) (2^1582 ||| 2^1746) 0 := pairCut s h eq 1582 1746 307106382 (by decide +kernel)
include s h eq in
private theorem c256 : Cut (present s) (2^593 ||| 2^732) 0 := pairCut s h eq 732 593 8650884 (by decide +kernel)
include s h eq in
private theorem c257 : Cut (present s) (2^489 ||| 2^1570) 0 := pairCut s h eq 1570 489 403903568 (by decide +kernel)
include s h eq in
private theorem c258 : Cut (present s) (2^720 ||| 2^1570) 0 := pairCut s h eq 1570 720 71308400 (by decide +kernel)
include s h eq in
private theorem c259 : Cut (present s) (2^1105 ||| 2^1602) 0 := pairCut s h eq 1105 1602 100668768 (by decide +kernel)
include s h eq in
private theorem c260 : Cut (present s) (2^722 ||| 2^1570) 0 := pairCut s h eq 1570 722 71308400 (by decide +kernel)
include s h eq in
private theorem c261 : Cut (present s) (2^592 ||| 2^593) 0 := pairCut s h eq 593 592 8650884 (by decide +kernel)
include s h eq in
private theorem c262 : Cut (present s) (2^592 ||| 2^1582) 0 := pairCut s h eq 1582 592 71310476 (by decide +kernel)
include s h eq in
private theorem c263 : Cut (present s) (2^509 ||| 2^1570) 0 := pairCut s h eq 509 1570 470358096 (by decide +kernel)
include s h eq in
private theorem c264 : Cut (present s) (2^1569 ||| 2^1570) 0 := pairCut s h eq 1569 1570 33620481 (by decide +kernel)
include s h eq in
private theorem c265 : Cut (present s) (2^1570 ||| 2^1581) 0 := pairCut s h eq 1581 1570 33620481 (by decide +kernel)
include s h eq in
private theorem c266 : Cut (present s) (2^801 ||| 2^1570) 0 := pairCut s h eq 801 1570 436934736 (by decide +kernel)
include s h eq in
private theorem c267 : Cut (present s) (2^790 ||| 2^1570) 0 := pairCut s h eq 790 1570 201332004 (by decide +kernel)
include s h eq in
private theorem c268 : Cut (present s) (2^802 ||| 2^1570) 0 := pairCut s h eq 802 1570 436934736 (by decide +kernel)
include s h eq in
private theorem c269 : Cut (present s) (2^832 ||| 2^1570) 0 := pairCut s h eq 832 1570 470882888 (by decide +kernel)
include s h eq in
private theorem c270 : Cut (present s) (2^844 ||| 2^1570) 0 := pairCut s h eq 844 1570 408427600 (by decide +kernel)
include s h eq in
private theorem c271 : Cut (present s) (2^592 ||| 2^856) 0 := pairCut s h eq 856 592 67378316 (by decide +kernel)
include s h eq in
private theorem c272 : Cut (present s) (2^892 ||| 2^1570) 0 := pairCut s h eq 892 1570 201331748 (by decide +kernel)
include s h eq in
private theorem c273 : Cut (present s) (2^895 ||| 2^1570) 0 := pairCut s h eq 895 1570 201332004 (by decide +kernel)
include s h eq in
private theorem c274 : Cut (present s) (2^898 ||| 2^1570) 0 := pairCut s h eq 898 1570 354620516 (by decide +kernel)
include s h eq in
private theorem c275 : Cut (present s) (2^919 ||| 2^1570) 0 := pairCut s h eq 919 1570 67246664 (by decide +kernel)
include s h eq in
private theorem c276 : Cut (present s) (2^1559 ||| 2^1570) 0 := pairCut s h eq 1559 1570 33620481 (by decide +kernel)
include s h eq in
private theorem c277 : Cut (present s) (2^1570 ||| 2^1571) 0 := pairCut s h eq 1571 1570 33620481 (by decide +kernel)
include s h eq in
private theorem c278 : Cut (present s) (2^1570 ||| 2^1583) 0 := pairCut s h eq 1583 1570 33620481 (by decide +kernel)
include s h eq in
private theorem c279 : Cut (present s) (2^1570 ||| 2^1601) 0 := pairCut s h eq 1601 1570 33620481 (by decide +kernel)
include s h eq in
private theorem c280 : Cut (present s) (2^1570 ||| 2^1643) 0 := pairCut s h eq 1643 1570 33620481 (by decide +kernel)
include s h eq in
private theorem c281 : Cut (present s) (2^1570 ||| 2^1664) 0 := pairCut s h eq 1664 1570 34079240 (by decide +kernel)
include s h eq in
private theorem c282 : Cut (present s) (2^1570 ||| 2^1667) 0 := pairCut s h eq 1667 1570 33620481 (by decide +kernel)
include s h eq in
private theorem c283 : Cut (present s) (2^405 ||| 2^1570) 0 := pairCut s h eq 405 1570 479336528 (by decide +kernel)
include s h eq in
private theorem c284 : Cut (present s) (2^417 ||| 2^1570) 0 := pairCut s h eq 417 1570 336271440 (by decide +kernel)
include s h eq in
private theorem c285 : Cut (present s) (2^447 ||| 2^1570) 0 := pairCut s h eq 447 1570 336794772 (by decide +kernel)
include s h eq in
private theorem c286 : Cut (present s) (2^507 ||| 2^1570) 0 := pairCut s h eq 507 1570 369694800 (by decide +kernel)
include s h eq in
private theorem c287 : Cut (present s) (2^510 ||| 2^1570) 0 := pairCut s h eq 510 1570 344594512 (by decide +kernel)
include s h eq in
private theorem c288 : Cut (present s) (2^513 ||| 2^1570) 0 := pairCut s h eq 513 1570 336271440 (by decide +kernel)
include s h eq in
private theorem c289 : Cut (present s) (2^540 ||| 2^1570) 0 := pairCut s h eq 540 1570 409998372 (by decide +kernel)
include s h eq in
private theorem c290 : Cut (present s) (2^680 ||| 2^831) 0 := pairCut s h eq 831 680 151001282 (by decide +kernel)
include s h eq in
private theorem c291 : Cut (present s) (2^680 ||| 2^843) 0 := pairCut s h eq 843 680 151001282 (by decide +kernel)
include s h eq in
private theorem c292 : Cut (present s) (2^1032 ||| 2^1570) 0 := pairCut s h eq 1032 1570 340400216 (by decide +kernel)
include s h eq in
private theorem c293 : Cut (present s) (2^1569 ||| 2^1747) 0 := pairCut s h eq 1569 1747 71309898 (by decide +kernel)
include s h eq in
private theorem c294 : Cut (present s) (2^1581 ||| 2^1747) 0 := pairCut s h eq 1581 1747 307106382 (by decide +kernel)
include s h eq in
private theorem c295 : Cut (present s) (2^679 ||| 2^1582) 0 := pairCut s h eq 1582 679 71308812 (by decide +kernel)
include s h eq in
private theorem c296 : Cut (present s) (2^678 ||| 2^679) 0 := pairCut s h eq 678 679 4325442 (by decide +kernel)
include s h eq in
private theorem c297 : Cut (present s) (2^679 ||| 2^856) 0 := pairCut s h eq 856 679 75503810 (by decide +kernel)
include s h eq in
private theorem c298 : Cut (present s) (2^552 ||| 2^937) 0 := pairCut s h eq 937 552 406330881 (by decide +kernel)
include s h eq in
private theorem c299 : Cut (present s) (2^1570 ||| 2^1694) 0 := pairCut s h eq 1694 1570 100668452 (by decide +kernel)
include s h eq in
private theorem c300 : Cut (present s) (2^1570 ||| 2^1700) 0 := pairCut s h eq 1700 1570 100668468 (by decide +kernel)
include s h eq in
private theorem c301 : Cut (present s) (2^1570 ||| 2^1745) 0 := pairCut s h eq 1745 1570 33620481 (by decide +kernel)
include s h eq in
private theorem c302 : Cut (present s) (2^552 ||| 2^1748) 0 := pairCut s h eq 1748 552 345511234 (by decide +kernel)
include s h eq in
private theorem c303 : Cut (present s) (2^855 ||| 2^1570) 0 := pairCut s h eq 855 1570 408425764 (by decide +kernel)
include s h eq in
private theorem c304 : Cut (present s) (2^936 ||| 2^1570) 0 := pairCut s h eq 936 1570 100668708 (by decide +kernel)
include s h eq in
private theorem c305 : Cut (present s) (2^1033 ||| 2^1570) 0 := pairCut s h eq 1033 1570 340400216 (by decide +kernel)
include s h eq in
private theorem c306 : Cut (present s) (2^1021 ||| 2^1790) 0 := pairCut s h eq 1790 1021 5242960 (by decide +kernel)
include s h eq in
private theorem c307 : Cut (present s) (2^721 ||| 2^1570) 0 := pairCut s h eq 1570 721 71308400 (by decide +kernel)
include s h eq in
private theorem c308 : Cut (present s) (2^721 ||| 2^1582) 0 := pairCut s h eq 1582 721 71308400 (by decide +kernel)
include s h eq in
private theorem c309 : Cut (present s) (2^1746 ||| 2^1832) 0 := propagate (add 1576 (c129 s h eq) (add 1579 (c132 s h eq) (add 2350 (c197 s h eq) (add 1594 (c135 s h eq) (add 1600 (c138 s h eq) (add 1603 (c139 s h eq) (add 1606 (c142 s h eq) (add 2374 (c198 s h eq) (add 1738 (c169 s h eq) (add 1744 (c172 s h eq) (add 1750 (c174 s h eq) (add 1654 (c157 s h eq) (add 1642 (c150 s h eq) (add 1648 (c152 s h eq) (add 1747 (c253 s h eq) (add 1651 (c241 s h eq) (add 1558 (c207 s h eq) (add 1570 (c254 s h eq) (add 1582 (c255 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c310 : Cut (present s) (2^1558 ||| 2^1832) 0 := propagate (add 1575 (c128 s h eq) (add 1578 (c131 s h eq) (add 1593 (c134 s h eq) (add 1599 (c137 s h eq) (add 2133 (c194 s h eq) (add 1605 (c141 s h eq) (add 1737 (c168 s h eq) (add 1743 (c171 s h eq) (add 2037 (c193 s h eq) (add 1749 (c173 s h eq) (add 1653 (c156 s h eq) (add 1641 (c149 s h eq) (add 1647 (c151 s h eq) (add 1650 (c154 s h eq) (add 1746 (c309 s h eq) (add 1602 (c224 s h eq) (add 1557 (c203 s h eq) (add 1569 (c204 s h eq) (add 1581 (c205 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c311 : Cut (present s) (2^1570 ||| 2^1832) 0 := propagate (add 1575 (c128 s h eq) (add 1578 (c131 s h eq) (add 1593 (c134 s h eq) (add 1599 (c137 s h eq) (add 2133 (c194 s h eq) (add 1605 (c141 s h eq) (add 1737 (c168 s h eq) (add 1743 (c171 s h eq) (add 2037 (c193 s h eq) (add 1749 (c173 s h eq) (add 1653 (c156 s h eq) (add 1641 (c149 s h eq) (add 1647 (c151 s h eq) (add 1650 (c154 s h eq) (add 1746 (c309 s h eq) (add 1602 (c224 s h eq) (add 1557 (c234 s h eq) (add 1569 (c264 s h eq) (add 1581 (c265 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c312 : Cut (present s) (2^1582) 0 := propagate (add 532 (c19 s h eq) (add 676 (c46 s h eq) (add 682 (c49 s h eq) (add 685 (c52 s h eq) (add 688 (c55 s h eq) (add 697 (c57 s h eq) (add 1468 (c126 s h eq) (add 700 (c60 s h eq) (add 586 (c26 s h eq) (add 1492 (c127 s h eq) (add 724 (c67 s h eq) (add 604 (c31 s h eq) (add 628 (c38 s h eq) (add 496 (c12 s h eq) (add 490 (c202 s h eq) (add 508 (c232 s h eq) (add 592 (c262 s h eq) (add 679 (c295 s h eq) (add 721 (c1 s h) (add 0 (c308 s h eq) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c313 : Cut (present s) (2^1832) 0 := propagate (add 1582 (c312 s h eq) (add 1576 (c129 s h eq) (add 1579 (c132 s h eq) (add 2350 (c197 s h eq) (add 1594 (c135 s h eq) (add 1600 (c138 s h eq) (add 1603 (c139 s h eq) (add 1606 (c142 s h eq) (add 2374 (c198 s h eq) (add 1738 (c169 s h eq) (add 1744 (c172 s h eq) (add 1750 (c174 s h eq) (add 1654 (c157 s h eq) (add 1642 (c150 s h eq) (add 1648 (c152 s h eq) (add 1651 (c241 s h eq) (add 1747 (c253 s h eq) (add 1558 (c310 s h eq) (add 1570 (c311 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c314 : Cut (present s) (2^1558) (2^1746) := propagate (add 1575 (c128 s h eq) (add 1578 (c131 s h eq) (add 1593 (c134 s h eq) (add 1599 (c137 s h eq) (add 2133 (c194 s h eq) (add 1605 (c141 s h eq) (add 1737 (c168 s h eq) (add 1743 (c171 s h eq) (add 2037 (c193 s h eq) (add 1749 (c173 s h eq) (add 1653 (c156 s h eq) (add 1641 (c149 s h eq) (add 1647 (c151 s h eq) (add 1650 (c154 s h eq) (add 1557 (c203 s h eq) (add 1569 (c204 s h eq) (add 1581 (c205 s h eq) (add 1602 (c206 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c315 : Cut (present s) (2^856 ||| 2^1570) 0 := propagate (add 532 (c19 s h eq) (add 676 (c46 s h eq) (add 682 (c49 s h eq) (add 685 (c52 s h eq) (add 688 (c55 s h eq) (add 697 (c57 s h eq) (add 1468 (c126 s h eq) (add 700 (c60 s h eq) (add 586 (c26 s h eq) (add 1492 (c127 s h eq) (add 724 (c67 s h eq) (add 604 (c31 s h eq) (add 628 (c38 s h eq) (add 496 (c12 s h eq) (add 721 (c307 s h eq) (add 508 (c231 s h eq) (add 490 (c201 s h eq) (add 592 (c271 s h eq) (add 679 (c297 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c316 : Cut (present s) (2^680 ||| 2^1570) 0 := propagate (add 1419 (c125 s h eq) (add 1035 (c114 s h eq) (add 915 (c91 s h eq) (add 807 (c72 s h eq) (add 1323 (c124 s h eq) (add 939 (c96 s h eq) (add 825 (c76 s h eq) (add 1011 (c109 s h eq) (add 846 (c80 s h eq) (add 849 (c82 s h eq) (add 852 (c84 s h eq) (add 987 (c103 s h eq) (add 891 (c88 s h eq) (add 936 (c304 s h eq) (add 855 (c303 s h eq) (add 1032 (c292 s h eq) (add 801 (c266 s h eq) (add 831 (c290 s h eq) (add 843 (c291 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c317 : Cut (present s) (2^1570) (2^1746) := propagate (add 1575 (c128 s h eq) (add 1578 (c131 s h eq) (add 1593 (c134 s h eq) (add 1599 (c137 s h eq) (add 1605 (c141 s h eq) (add 1737 (c168 s h eq) (add 1743 (c171 s h eq) (add 1749 (c173 s h eq) (add 1653 (c156 s h eq) (add 1641 (c149 s h eq) (add 1647 (c151 s h eq) (add 1650 (c154 s h eq) (add 533 (c20 s h eq) (add 677 (c47 s h eq) (add 683 (c50 s h eq) (add 686 (c53 s h eq) (add 689 (c56 s h eq) (add 698 (c58 s h eq) (add 701 (c61 s h eq) (add 587 (c27 s h eq) (add 725 (c68 s h eq) (add 605 (c32 s h eq) (add 629 (c39 s h eq) (add 497 (c13 s h eq) (add 532 (c19 s h eq) (add 676 (c46 s h eq) (add 682 (c49 s h eq) (add 685 (c52 s h eq) (add 688 (c55 s h eq) (add 697 (c57 s h eq) (add 700 (c60 s h eq) (add 586 (c26 s h eq) (add 724 (c67 s h eq) (add 604 (c31 s h eq) (add 628 (c38 s h eq) (add 496 (c12 s h eq) (add 516 (c16 s h eq) (add 519 (c17 s h eq) (add 648 (c43 s h eq) (add 1419 (c125 s h eq) (add 651 (c44 s h eq) (add 531 (c18 s h eq) (add 534 (c21 s h eq) (add 537 (c22 s h eq) (add 543 (c23 s h eq) (add 675 (c45 s h eq) (add 423 (c8 s h eq) (add 681 (c48 s h eq) (add 1323 (c124 s h eq) (add 555 (c24 s h eq) (add 684 (c51 s h eq) (add 687 (c54 s h eq) (add 441 (c9 s h eq) (add 699 (c59 s h eq) (add 702 (c62 s h eq) (add 705 (c63 s h eq) (add 708 (c64 s h eq) (add 711 (c65 s h eq) (add 585 (c25 s h eq) (add 459 (c10 s h eq) (add 594 (c28 s h eq) (add 723 (c66 s h eq) (add 2133 (c194 s h eq) (add 597 (c29 s h eq) (add 726 (c69 s h eq) (add 729 (c70 s h eq) (add 603 (c30 s h eq) (add 606 (c33 s h eq) (add 735 (c71 s h eq) (add 609 (c34 s h eq) (add 612 (c35 s h eq) (add 615 (c36 s h eq) (add 495 (c11 s h eq) (add 498 (c14 s h eq) (add 627 (c37 s h eq) (add 2037 (c193 s h eq) (add 501 (c15 s h eq) (add 630 (c40 s h eq) (add 633 (c41 s h eq) (add 639 (c42 s h eq) (add 1024 (c113 s h eq) (add 901 (c89 s h eq) (add 904 (c90 s h eq) (add 1036 (c115 s h eq) (add 1039 (c116 s h eq) (add 1042 (c117 s h eq) (add 916 (c92 s h eq) (add 1045 (c118 s h eq) (add 1048 (c119 s h eq) (add 922 (c93 s h eq) (add 925 (c94 s h eq) (add 928 (c95 s h eq) (add 1060 (c120 s h eq) (add 808 (c73 s h eq) (add 811 (c74 s h eq) (add 940 (c97 s h eq) (add 2350 (c197 s h eq) (add 814 (c75 s h eq) (add 946 (c98 s h eq) (add 949 (c99 s h eq) (add 952 (c100 s h eq) (add 1081 (c121 s h eq) (add 826 (c77 s h eq) (add 1468 (c126 s h eq) (add 1084 (c122 s h eq) (add 835 (c78 s h eq) (add 2374 (c198 s h eq) (add 838 (c79 s h eq) (add 970 (c101 s h eq) (add 847 (c81 s h eq) (add 976 (c102 s h eq) (add 850 (c83 s h eq) (add 1492 (c127 s h eq) (add 1108 (c123 s h eq) (add 853 (c85 s h eq) (add 988 (c104 s h eq) (add 991 (c105 s h eq) (add 994 (c106 s h eq) (add 997 (c107 s h eq) (add 1000 (c108 s h eq) (add 874 (c86 s h eq) (add 880 (c87 s h eq) (add 1012 (c110 s h eq) (add 1015 (c111 s h eq) (add 1018 (c112 s h eq) (add 1793 (c186 s h eq) (add 1796 (c187 s h eq) (add 1670 (c160 s h eq) (add 1799 (c188 s h eq) (add 1673 (c161 s h eq) (add 1676 (c162 s h eq) (add 1679 (c163 s h eq) (add 1685 (c164 s h eq) (add 1691 (c165 s h eq) (add 1697 (c166 s h eq) (add 1829 (c189 s h eq) (add 1703 (c167 s h eq) (add 1832 (c313 s h eq) (add 1577 (c130 s h eq) (add 2219 (c195 s h eq) (add 1835 (c190 s h eq) (add 1580 (c133 s h eq) (add 1838 (c191 s h eq) (add 2225 (c196 s h eq) (add 1841 (c192 s h eq) (add 1595 (c136 s h eq) (add 1604 (c140 s h eq) (add 1607 (c143 s h eq) (add 1739 (c170 s h eq) (add 1613 (c144 s h eq) (add 1616 (c145 s h eq) (add 2387 (c199 s h eq) (add 1619 (c146 s h eq) (add 1622 (c147 s h eq) (add 1751 (c175 s h eq) (add 2393 (c200 s h eq) (add 1625 (c148 s h eq) (add 1757 (c176 s h eq) (add 1760 (c177 s h eq) (add 1763 (c178 s h eq) (add 1766 (c179 s h eq) (add 1769 (c180 s h eq) (add 1787 (c185 s h eq) (add 1772 (c181 s h eq) (add 1775 (c182 s h eq) (add 1649 (c153 s h eq) (add 1652 (c155 s h eq) (add 1781 (c183 s h eq) (add 1655 (c158 s h eq) (add 1784 (c184 s h eq) (add 1661 (c159 s h eq) (add 490 (c201 s h eq) (add 508 (c231 s h eq) (add 491 (c233 s h eq) (add 1557 (c234 s h eq) (add 489 (c257 s h eq) (add 720 (c258 s h eq) (add 722 (c260 s h eq) (add 509 (c263 s h eq) (add 1569 (c264 s h eq) (add 1581 (c265 s h eq) (add 790 (c267 s h eq) (add 802 (c268 s h eq) (add 832 (c269 s h eq) (add 844 (c270 s h eq) (add 892 (c272 s h eq) (add 895 (c273 s h eq) (add 898 (c274 s h eq) (add 919 (c275 s h eq) (add 1559 (c276 s h eq) (add 1571 (c277 s h eq) (add 1583 (c278 s h eq) (add 1601 (c279 s h eq) (add 1643 (c280 s h eq) (add 1664 (c281 s h eq) (add 1667 (c282 s h eq) (add 405 (c283 s h eq) (add 417 (c284 s h eq) (add 447 (c285 s h eq) (add 507 (c286 s h eq) (add 510 (c287 s h eq) (add 513 (c288 s h eq) (add 540 (c289 s h eq) (add 1694 (c299 s h eq) (add 1700 (c300 s h eq) (add 1745 (c301 s h eq) (add 1033 (c305 s h eq) (add 721 (c307 s h eq) (add 1602 (c5 s h) (add 1688 (c218 s h eq) (add 591 (c236 s h eq) (add 636 (c237 s h eq) (add 696 (c238 s h eq) (add 943 (c239 s h eq) (add 1105 (c259 s h eq) (add 856 (c315 s h eq) (add 680 (c316 s h eq) (add 593 (c2 s h) (add 732 (c256 s h eq) (add 592 (c261 s h eq) (add 679 (c1 s h) (add 678 (c296 s h eq) (add 552 (c0 s h) (add 937 (c298 s h eq) (add 1748 (c302 s h eq) (add 1021 (c4 s h) (add 1790 (c7 s h) (add 0 (c306 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c318 : Cut (present s) 0 (2^1747 ||| 2^1746) := propagate (add 1582 (c312 s h eq) (add 1576 (c129 s h eq) (add 1579 (c132 s h eq) (add 2350 (c197 s h eq) (add 1594 (c135 s h eq) (add 1600 (c138 s h eq) (add 1603 (c139 s h eq) (add 1606 (c142 s h eq) (add 2374 (c198 s h eq) (add 1738 (c169 s h eq) (add 1744 (c172 s h eq) (add 1750 (c174 s h eq) (add 1654 (c157 s h eq) (add 1642 (c150 s h eq) (add 1648 (c152 s h eq) (add 1575 (c128 s h eq) (add 1578 (c131 s h eq) (add 1593 (c134 s h eq) (add 1599 (c137 s h eq) (add 2133 (c194 s h eq) (add 1605 (c141 s h eq) (add 1737 (c168 s h eq) (add 1743 (c171 s h eq) (add 2037 (c193 s h eq) (add 1749 (c173 s h eq) (add 1653 (c156 s h eq) (add 1641 (c149 s h eq) (add 1647 (c151 s h eq) (add 1650 (c154 s h eq) (add 1793 (c186 s h eq) (add 1796 (c187 s h eq) (add 1670 (c160 s h eq) (add 1799 (c188 s h eq) (add 1673 (c161 s h eq) (add 1676 (c162 s h eq) (add 1679 (c163 s h eq) (add 1685 (c164 s h eq) (add 1691 (c165 s h eq) (add 1697 (c166 s h eq) (add 1829 (c189 s h eq) (add 1703 (c167 s h eq) (add 1832 (c313 s h eq) (add 1577 (c130 s h eq) (add 2219 (c195 s h eq) (add 1835 (c190 s h eq) (add 1580 (c133 s h eq) (add 1838 (c191 s h eq) (add 2225 (c196 s h eq) (add 1841 (c192 s h eq) (add 1595 (c136 s h eq) (add 1604 (c140 s h eq) (add 1607 (c143 s h eq) (add 1739 (c170 s h eq) (add 1613 (c144 s h eq) (add 1616 (c145 s h eq) (add 2387 (c199 s h eq) (add 1619 (c146 s h eq) (add 1622 (c147 s h eq) (add 1751 (c175 s h eq) (add 2393 (c200 s h eq) (add 1625 (c148 s h eq) (add 1757 (c176 s h eq) (add 1760 (c177 s h eq) (add 1763 (c178 s h eq) (add 1766 (c179 s h eq) (add 1769 (c180 s h eq) (add 1787 (c185 s h eq) (add 1772 (c181 s h eq) (add 1775 (c182 s h eq) (add 1649 (c153 s h eq) (add 1652 (c155 s h eq) (add 1781 (c183 s h eq) (add 1655 (c158 s h eq) (add 1784 (c184 s h eq) (add 1661 (c159 s h eq) (add 1558 (c314 s h eq) (add 1570 (c317 s h eq) (add 1651 (c6 s h) (add 1557 (c208 s h eq) (add 1569 (c209 s h eq) (add 1581 (c210 s h eq) (add 1559 (c211 s h eq) (add 1571 (c212 s h eq) (add 1583 (c213 s h eq) (add 1601 (c214 s h eq) (add 1694 (c219 s h eq) (add 1700 (c240 s h eq) (add 1602 (c5 s h) (add 1643 (c215 s h eq) (add 1664 (c216 s h eq) (add 1667 (c217 s h eq) (add 1688 (c218 s h eq) (add 1745 (c221 s h eq) (add 1748 (c222 s h eq) (add 1790 (c223 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c319 : Cut (present s) (2^1746) 0 := propagate (add 1419 (c125 s h eq) (add 1035 (c114 s h eq) (add 915 (c91 s h eq) (add 807 (c72 s h eq) (add 1323 (c124 s h eq) (add 939 (c96 s h eq) (add 825 (c76 s h eq) (add 1011 (c109 s h eq) (add 846 (c80 s h eq) (add 849 (c82 s h eq) (add 852 (c84 s h eq) (add 987 (c103 s h eq) (add 891 (c88 s h eq) (add 801 (c225 s h eq) (add 831 (c226 s h eq) (add 843 (c227 s h eq) (add 855 (c228 s h eq) (add 936 (c229 s h eq) (add 1032 (c230 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c320 : Cut (present s) 0 (2^1747) := propagate (add 1746 (c319 s h eq) (add 0 (c318 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c321 : Cut (present s) (2^1557) 0 := propagate (add 1747 (c320 s h eq) (add 0 (c235 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c322 : Cut (present s) (2^1559) 0 := propagate (add 1747 (c320 s h eq) (add 0 (c242 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c323 : Cut (present s) (2^1571) 0 := propagate (add 1747 (c320 s h eq) (add 0 (c243 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c324 : Cut (present s) (2^1583) 0 := propagate (add 1747 (c320 s h eq) (add 0 (c244 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c325 : Cut (present s) (2^1601) 0 := propagate (add 1747 (c320 s h eq) (add 0 (c245 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c326 : Cut (present s) (2^1643) 0 := propagate (add 1747 (c320 s h eq) (add 0 (c246 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c327 : Cut (present s) (2^1664) 0 := propagate (add 1747 (c320 s h eq) (add 0 (c247 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c328 : Cut (present s) (2^1667) 0 := propagate (add 1747 (c320 s h eq) (add 0 (c248 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c329 : Cut (present s) (2^1694) 0 := propagate (add 1747 (c320 s h eq) (add 0 (c249 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c330 : Cut (present s) (2^1745) 0 := propagate (add 1747 (c320 s h eq) (add 0 (c250 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c331 : Cut (present s) (2^1748) 0 := propagate (add 1747 (c320 s h eq) (add 0 (c251 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c332 : Cut (present s) (2^1790) 0 := propagate (add 1747 (c320 s h eq) (add 0 (c252 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c333 : Cut (present s) (2^1569) 0 := propagate (add 1747 (c320 s h eq) (add 0 (c293 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c334 : Cut (present s) (2^1581) 0 := propagate (add 1747 (c320 s h eq) (add 0 (c294 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c335 : Cut (present s) 0 (2^1602) := propagate (add 1581 (c334 s h eq) (add 1650 (c154 s h eq) (add 1647 (c151 s h eq) (add 1641 (c149 s h eq) (add 1653 (c156 s h eq) (add 1749 (c173 s h eq) (add 2037 (c193 s h eq) (add 1743 (c171 s h eq) (add 1737 (c168 s h eq) (add 1605 (c141 s h eq) (add 2133 (c194 s h eq) (add 1599 (c137 s h eq) (add 1593 (c134 s h eq) (add 1746 (c319 s h eq) (add 1578 (c131 s h eq) (add 1575 (c128 s h eq) (add 1569 (c333 s h eq) (add 1557 (c321 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c336 : Cut (present s) (2^1688) 0 := propagate (add 1602 (c335 s h eq) (add 0 (c218 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c337 : Cut (present s) (2^1700) 0 := propagate (add 1602 (c335 s h eq) (add 0 (c220 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c338 : Cut (present s) 0 0 := propagate (add 1700 (c337 s h eq) (add 1688 (c336 s h eq) (add 1661 (c159 s h eq) (add 1784 (c184 s h eq) (add 1655 (c158 s h eq) (add 1781 (c183 s h eq) (add 1652 (c155 s h eq) (add 1649 (c153 s h eq) (add 1775 (c182 s h eq) (add 1772 (c181 s h eq) (add 1787 (c185 s h eq) (add 1769 (c180 s h eq) (add 1766 (c179 s h eq) (add 1763 (c178 s h eq) (add 1760 (c177 s h eq) (add 1757 (c176 s h eq) (add 1625 (c148 s h eq) (add 2393 (c200 s h eq) (add 1751 (c175 s h eq) (add 1622 (c147 s h eq) (add 1643 (c326 s h eq) (add 1619 (c146 s h eq) (add 2387 (c199 s h eq) (add 1559 (c322 s h eq) (add 1616 (c145 s h eq) (add 1613 (c144 s h eq) (add 1739 (c170 s h eq) (add 1607 (c143 s h eq) (add 1604 (c140 s h eq) (add 1571 (c323 s h eq) (add 1595 (c136 s h eq) (add 1841 (c192 s h eq) (add 2225 (c196 s h eq) (add 1745 (c330 s h eq) (add 1838 (c191 s h eq) (add 1580 (c133 s h eq) (add 1835 (c190 s h eq) (add 2219 (c195 s h eq) (add 1577 (c130 s h eq) (add 1832 (c313 s h eq) (add 1703 (c167 s h eq) (add 1829 (c189 s h eq) (add 1748 (c331 s h eq) (add 1601 (c325 s h eq) (add 1697 (c166 s h eq) (add 1694 (c329 s h eq) (add 1691 (c165 s h eq) (add 1790 (c332 s h eq) (add 1583 (c324 s h eq) (add 1685 (c164 s h eq) (add 1679 (c163 s h eq) (add 1676 (c162 s h eq) (add 1673 (c161 s h eq) (add 1799 (c188 s h eq) (add 1670 (c160 s h eq) (add 1796 (c187 s h eq) (add 1667 (c328 s h eq) (add 1793 (c186 s h eq) (add 1664 (c327 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
theorem close : False := c338 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch5x13
