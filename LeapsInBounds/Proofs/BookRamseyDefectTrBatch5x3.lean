module
public import LeapsInBounds.Proofs.BookRamseyDefectTrColorCut
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch5x3
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {r d : Mat} (s : Layout r 5) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 68294736)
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
private theorem c5 : Cut (present s) 0 2352409944012277675519151625596044651051550471929463636846356255480703001280228570145843013078308713986711571929771253762462378423660880374485205571607912878512945045000144228880914963222128134684029126899218342358118956434916920929377666320385959217725013987312542395568693838782275759720952632963089624984386817553391475430840296548105316191338094229033547438944942534908281101525989772929668325248811985544917458501146216357879024830442557507667977696772892445780492978916068149062873322512405451667303615867204906085609967295022836082226084522854957996125872116598882310872840731212274520086838136547368731010406441477548421698789211418848213923109827901209938798752537621156732303596369073730983187878708945535107072 := fullCut s h 1 2 (by decide +kernel)
include s h in
private theorem c6 : Cut (present s) 0 1250203617672019413610114405778813575472092973104240490625590747325985250727537275963593923215047812246670118476965060915280388261748694929689200156526359977280957380071886994929449573743180691978661162777995139410383209844289880256406292796638917384648847132773902205811731680005285146188138424231256129228530425234974988417959786301266734886710745890311458256999804336475325237421597171872201325125100908967119920905590389127263879876678647454304230639309839797726824223350733179927642900742166495532989520612367102565927394746126846255479231442802865181830256483090522360301712434108565460683022623736078433254907042002319255639317314273280 := fullCut s h 2 0 (by decide +kernel)
include s h in
private theorem c7 : Cut (present s) 0 4417837447841865900066689543189578896986287084293146542598139064537288903714291130234725768672139304101941206953318266262391852701848091232306005724741015368345667770284902425217887446737117233630543898040447029793969251587120870836888769432161306630087251632496357501828748798183533716385054943699265204872580370421038060172625069369821149253207911457478916049308719449650097435856702077758571618221895759816286134843762998647120279196346757307556909988244846200427836307480981079078556675248936451864344322378025330851056463104671115117038976082386615840350979058966941471550187485672804274856594171559717377385951195109522835032427021334745245985691039456911321522512335445807034963731504656657600663969951907840 := fullCut s h 2 1 (by decide +kernel)
include s h in
private theorem c8 : Cut (present s) 0 2352409944012277675519151625596044651051550471929469924284638281454235625334777651754058624670157250036646537411510057835360091379492596229355862042078397085915268015147096896731032487425376765938325050994037027448789299595459064444718474773460876867161785581722944318188245906100178817658481883140860107653588433502853217281345674885336304511505278441452231687813636081010842167479836165945401535224487009240087107661572950286316374406539666556835147830704032970461062687079212473053870491428369379362702909906736177116811546393720710683776999811580847995250280596798189676955918753368902877394543214703011917788761376433327214805989467414184188414609848369620885980121857329698978271581595054272342197886580206046543872 := fullCut s h 2 2 (by decide +kernel)
include s h eq in
private theorem c9 : Cut (present s) (2^423) 0 := oneCut s h eq 423 5132 (by decide +kernel)
include s h eq in
private theorem c10 : Cut (present s) (2^441) 0 := oneCut s h eq 441 1040 (by decide +kernel)
include s h eq in
private theorem c11 : Cut (present s) (2^447) 0 := oneCut s h eq 447 5137 (by decide +kernel)
include s h eq in
private theorem c12 : Cut (present s) (2^459) 0 := oneCut s h eq 459 5137 (by decide +kernel)
include s h eq in
private theorem c13 : Cut (present s) (2^489) 0 := oneCut s h eq 489 5170 (by decide +kernel)
include s h eq in
private theorem c14 : Cut (present s) (2^490) 0 := oneCut s h eq 490 5170 (by decide +kernel)
include s h eq in
private theorem c15 : Cut (present s) (2^491) 0 := oneCut s h eq 491 5170 (by decide +kernel)
include s h eq in
private theorem c16 : Cut (present s) (2^498) 0 := oneCut s h eq 498 5158 (by decide +kernel)
include s h eq in
private theorem c17 : Cut (present s) (2^501) 0 := oneCut s h eq 501 5286 (by decide +kernel)
include s h eq in
private theorem c18 : Cut (present s) (2^508) 0 := oneCut s h eq 508 5288 (by decide +kernel)
include s h eq in
private theorem c19 : Cut (present s) (2^509) 0 := oneCut s h eq 509 5288 (by decide +kernel)
include s h eq in
private theorem c20 : Cut (present s) (2^510) 0 := oneCut s h eq 510 4266 (by decide +kernel)
include s h eq in
private theorem c21 : Cut (present s) (2^513) 0 := oneCut s h eq 513 4266 (by decide +kernel)
include s h eq in
private theorem c22 : Cut (present s) (2^516) 0 := oneCut s h eq 516 4268 (by decide +kernel)
include s h eq in
private theorem c23 : Cut (present s) (2^519) 0 := oneCut s h eq 519 4268 (by decide +kernel)
include s h eq in
private theorem c24 : Cut (present s) (2^531) 0 := oneCut s h eq 531 5137 (by decide +kernel)
include s h eq in
private theorem c25 : Cut (present s) (2^532) 0 := oneCut s h eq 532 5137 (by decide +kernel)
include s h eq in
private theorem c26 : Cut (present s) (2^533) 0 := oneCut s h eq 533 5137 (by decide +kernel)
include s h eq in
private theorem c27 : Cut (present s) (2^534) 0 := oneCut s h eq 534 4274 (by decide +kernel)
include s h eq in
private theorem c28 : Cut (present s) (2^537) 0 := oneCut s h eq 537 4274 (by decide +kernel)
include s h eq in
private theorem c29 : Cut (present s) (2^552) 0 := oneCut s h eq 552 5162 (by decide +kernel)
include s h eq in
private theorem c30 : Cut (present s) (2^555) 0 := oneCut s h eq 555 5176 (by decide +kernel)
include s h eq in
private theorem c31 : Cut (present s) (2^591) 0 := oneCut s h eq 591 5185 (by decide +kernel)
include s h eq in
private theorem c32 : Cut (present s) (2^592) 0 := oneCut s h eq 592 5185 (by decide +kernel)
include s h eq in
private theorem c33 : Cut (present s) (2^593) 0 := oneCut s h eq 593 5185 (by decide +kernel)
include s h eq in
private theorem c34 : Cut (present s) (2^594) 0 := oneCut s h eq 594 5254 (by decide +kernel)
include s h eq in
private theorem c35 : Cut (present s) (2^597) 0 := oneCut s h eq 597 5189 (by decide +kernel)
include s h eq in
private theorem c36 : Cut (present s) (2^612) 0 := oneCut s h eq 612 1028 (by decide +kernel)
include s h eq in
private theorem c37 : Cut (present s) (2^615) 0 := oneCut s h eq 615 1028 (by decide +kernel)
include s h eq in
private theorem c38 : Cut (present s) (2^627) 0 := oneCut s h eq 627 5137 (by decide +kernel)
include s h eq in
private theorem c39 : Cut (present s) (2^628) 0 := oneCut s h eq 628 5137 (by decide +kernel)
include s h eq in
private theorem c40 : Cut (present s) (2^629) 0 := oneCut s h eq 629 5137 (by decide +kernel)
include s h eq in
private theorem c41 : Cut (present s) (2^630) 0 := oneCut s h eq 630 5138 (by decide +kernel)
include s h eq in
private theorem c42 : Cut (present s) (2^633) 0 := oneCut s h eq 633 1040 (by decide +kernel)
include s h eq in
private theorem c43 : Cut (present s) (2^639) 0 := oneCut s h eq 639 5137 (by decide +kernel)
include s h eq in
private theorem c44 : Cut (present s) (2^651) 0 := oneCut s h eq 651 5137 (by decide +kernel)
include s h eq in
private theorem c45 : Cut (present s) (2^678) 0 := oneCut s h eq 678 5410 (by decide +kernel)
include s h eq in
private theorem c46 : Cut (present s) (2^679) 0 := oneCut s h eq 679 5282 (by decide +kernel)
include s h eq in
private theorem c47 : Cut (present s) (2^680) 0 := oneCut s h eq 680 5282 (by decide +kernel)
include s h eq in
private theorem c48 : Cut (present s) (2^684) 0 := oneCut s h eq 684 5196 (by decide +kernel)
include s h eq in
private theorem c49 : Cut (present s) (2^685) 0 := oneCut s h eq 685 5196 (by decide +kernel)
include s h eq in
private theorem c50 : Cut (present s) (2^686) 0 := oneCut s h eq 686 5196 (by decide +kernel)
include s h eq in
private theorem c51 : Cut (present s) (2^687) 0 := oneCut s h eq 687 5189 (by decide +kernel)
include s h eq in
private theorem c52 : Cut (present s) (2^688) 0 := oneCut s h eq 688 5189 (by decide +kernel)
include s h eq in
private theorem c53 : Cut (present s) (2^689) 0 := oneCut s h eq 689 5189 (by decide +kernel)
include s h eq in
private theorem c54 : Cut (present s) (2^696) 0 := oneCut s h eq 696 5164 (by decide +kernel)
include s h eq in
private theorem c55 : Cut (present s) (2^697) 0 := oneCut s h eq 697 5164 (by decide +kernel)
include s h eq in
private theorem c56 : Cut (present s) (2^698) 0 := oneCut s h eq 698 5164 (by decide +kernel)
include s h eq in
private theorem c57 : Cut (present s) (2^702) 0 := oneCut s h eq 702 4266 (by decide +kernel)
include s h eq in
private theorem c58 : Cut (present s) (2^705) 0 := oneCut s h eq 705 4266 (by decide +kernel)
include s h eq in
private theorem c59 : Cut (present s) (2^708) 0 := oneCut s h eq 708 4204 (by decide +kernel)
include s h eq in
private theorem c60 : Cut (present s) (2^711) 0 := oneCut s h eq 711 4204 (by decide +kernel)
include s h eq in
private theorem c61 : Cut (present s) (2^723) 0 := oneCut s h eq 723 5137 (by decide +kernel)
include s h eq in
private theorem c62 : Cut (present s) (2^724) 0 := oneCut s h eq 724 5137 (by decide +kernel)
include s h eq in
private theorem c63 : Cut (present s) (2^725) 0 := oneCut s h eq 725 5137 (by decide +kernel)
include s h eq in
private theorem c64 : Cut (present s) (2^726) 0 := oneCut s h eq 726 4274 (by decide +kernel)
include s h eq in
private theorem c65 : Cut (present s) (2^729) 0 := oneCut s h eq 729 4274 (by decide +kernel)
include s h eq in
private theorem c66 : Cut (present s) (2^735) 0 := oneCut s h eq 735 5189 (by decide +kernel)
include s h eq in
private theorem c67 : Cut (present s) (2^807) 0 := oneCut s h eq 807 5196 (by decide +kernel)
include s h eq in
private theorem c68 : Cut (present s) (2^808) 0 := oneCut s h eq 808 5196 (by decide +kernel)
include s h eq in
private theorem c69 : Cut (present s) (2^809) 0 := oneCut s h eq 809 5196 (by decide +kernel)
include s h eq in
private theorem c70 : Cut (present s) (2^811) 0 := oneCut s h eq 811 5134 (by decide +kernel)
include s h eq in
private theorem c71 : Cut (present s) (2^814) 0 := oneCut s h eq 814 5390 (by decide +kernel)
include s h eq in
private theorem c72 : Cut (present s) (2^825) 0 := oneCut s h eq 825 5137 (by decide +kernel)
include s h eq in
private theorem c73 : Cut (present s) (2^826) 0 := oneCut s h eq 826 5137 (by decide +kernel)
include s h eq in
private theorem c74 : Cut (present s) (2^827) 0 := oneCut s h eq 827 5137 (by decide +kernel)
include s h eq in
private theorem c75 : Cut (present s) (2^835) 0 := oneCut s h eq 835 5266 (by decide +kernel)
include s h eq in
private theorem c76 : Cut (present s) (2^838) 0 := oneCut s h eq 838 5139 (by decide +kernel)
include s h eq in
private theorem c77 : Cut (present s) (2^846) 0 := oneCut s h eq 846 5170 (by decide +kernel)
include s h eq in
private theorem c78 : Cut (present s) (2^847) 0 := oneCut s h eq 847 5170 (by decide +kernel)
include s h eq in
private theorem c79 : Cut (present s) (2^848) 0 := oneCut s h eq 848 5170 (by decide +kernel)
include s h eq in
private theorem c80 : Cut (present s) (2^849) 0 := oneCut s h eq 849 5139 (by decide +kernel)
include s h eq in
private theorem c81 : Cut (present s) (2^850) 0 := oneCut s h eq 850 5139 (by decide +kernel)
include s h eq in
private theorem c82 : Cut (present s) (2^851) 0 := oneCut s h eq 851 5139 (by decide +kernel)
include s h eq in
private theorem c83 : Cut (present s) (2^852) 0 := oneCut s h eq 852 5388 (by decide +kernel)
include s h eq in
private theorem c84 : Cut (present s) (2^853) 0 := oneCut s h eq 853 5260 (by decide +kernel)
include s h eq in
private theorem c85 : Cut (present s) (2^854) 0 := oneCut s h eq 854 5260 (by decide +kernel)
include s h eq in
private theorem c86 : Cut (present s) (2^874) 0 := oneCut s h eq 874 5154 (by decide +kernel)
include s h eq in
private theorem c87 : Cut (present s) (2^891) 0 := oneCut s h eq 891 5416 (by decide +kernel)
include s h eq in
private theorem c88 : Cut (present s) (2^893) 0 := oneCut s h eq 893 5416 (by decide +kernel)
include s h eq in
private theorem c89 : Cut (present s) (2^895) 0 := oneCut s h eq 895 4394 (by decide +kernel)
include s h eq in
private theorem c90 : Cut (present s) (2^898) 0 := oneCut s h eq 898 4394 (by decide +kernel)
include s h eq in
private theorem c91 : Cut (present s) (2^901) 0 := oneCut s h eq 901 4396 (by decide +kernel)
include s h eq in
private theorem c92 : Cut (present s) (2^904) 0 := oneCut s h eq 904 4396 (by decide +kernel)
include s h eq in
private theorem c93 : Cut (present s) (2^919) 0 := oneCut s h eq 919 1026 (by decide +kernel)
include s h eq in
private theorem c94 : Cut (present s) (2^922) 0 := oneCut s h eq 922 1026 (by decide +kernel)
include s h eq in
private theorem c95 : Cut (present s) (2^936) 0 := oneCut s h eq 936 5162 (by decide +kernel)
include s h eq in
private theorem c96 : Cut (present s) (2^937) 0 := oneCut s h eq 937 5162 (by decide +kernel)
include s h eq in
private theorem c97 : Cut (present s) (2^938) 0 := oneCut s h eq 938 5162 (by decide +kernel)
include s h eq in
private theorem c98 : Cut (present s) (2^943) 0 := oneCut s h eq 943 4154 (by decide +kernel)
include s h eq in
private theorem c99 : Cut (present s) (2^946) 0 := oneCut s h eq 946 4154 (by decide +kernel)
include s h eq in
private theorem c100 : Cut (present s) (2^949) 0 := oneCut s h eq 949 4396 (by decide +kernel)
include s h eq in
private theorem c101 : Cut (present s) (2^952) 0 := oneCut s h eq 952 4396 (by decide +kernel)
include s h eq in
private theorem c102 : Cut (present s) (2^970) 0 := oneCut s h eq 970 5185 (by decide +kernel)
include s h eq in
private theorem c103 : Cut (present s) (2^976) 0 := oneCut s h eq 976 1088 (by decide +kernel)
include s h eq in
private theorem c104 : Cut (present s) (2^987) 0 := oneCut s h eq 987 5185 (by decide +kernel)
include s h eq in
private theorem c105 : Cut (present s) (2^988) 0 := oneCut s h eq 988 5185 (by decide +kernel)
include s h eq in
private theorem c106 : Cut (present s) (2^989) 0 := oneCut s h eq 989 5185 (by decide +kernel)
include s h eq in
private theorem c107 : Cut (present s) (2^997) 0 := oneCut s h eq 997 4428 (by decide +kernel)
include s h eq in
private theorem c108 : Cut (present s) (2^1000) 0 := oneCut s h eq 1000 4428 (by decide +kernel)
include s h eq in
private theorem c109 : Cut (present s) (2^1011) 0 := oneCut s h eq 1011 5137 (by decide +kernel)
include s h eq in
private theorem c110 : Cut (present s) (2^1012) 0 := oneCut s h eq 1012 5137 (by decide +kernel)
include s h eq in
private theorem c111 : Cut (present s) (2^1013) 0 := oneCut s h eq 1013 5137 (by decide +kernel)
include s h eq in
private theorem c112 : Cut (present s) (2^1018) 0 := oneCut s h eq 1018 5137 (by decide +kernel)
include s h eq in
private theorem c113 : Cut (present s) (2^1021) 0 := oneCut s h eq 1021 5188 (by decide +kernel)
include s h eq in
private theorem c114 : Cut (present s) (2^1024) 0 := oneCut s h eq 1024 1088 (by decide +kernel)
include s h eq in
private theorem c115 : Cut (present s) (2^1035) 0 := oneCut s h eq 1035 5185 (by decide +kernel)
include s h eq in
private theorem c116 : Cut (present s) (2^1036) 0 := oneCut s h eq 1036 5185 (by decide +kernel)
include s h eq in
private theorem c117 : Cut (present s) (2^1037) 0 := oneCut s h eq 1037 5185 (by decide +kernel)
include s h eq in
private theorem c118 : Cut (present s) (2^1042) 0 := oneCut s h eq 1042 5139 (by decide +kernel)
include s h eq in
private theorem c119 : Cut (present s) (2^1045) 0 := oneCut s h eq 1045 4428 (by decide +kernel)
include s h eq in
private theorem c120 : Cut (present s) (2^1048) 0 := oneCut s h eq 1048 4428 (by decide +kernel)
include s h eq in
private theorem c121 : Cut (present s) (2^1060) 0 := oneCut s h eq 1060 5185 (by decide +kernel)
include s h eq in
private theorem c122 : Cut (present s) (2^1081) 0 := oneCut s h eq 1081 5164 (by decide +kernel)
include s h eq in
private theorem c123 : Cut (present s) (2^1084) 0 := oneCut s h eq 1084 5224 (by decide +kernel)
include s h eq in
private theorem c124 : Cut (present s) (2^1108) 0 := oneCut s h eq 1108 5185 (by decide +kernel)
include s h eq in
private theorem c125 : Cut (present s) (2^1323) 0 := oneCut s h eq 1323 5162 (by decide +kernel)
include s h eq in
private theorem c126 : Cut (present s) (2^1419) 0 := oneCut s h eq 1419 5189 (by decide +kernel)
include s h eq in
private theorem c127 : Cut (present s) (2^1468) 0 := oneCut s h eq 1468 5164 (by decide +kernel)
include s h eq in
private theorem c128 : Cut (present s) (2^1492) 0 := oneCut s h eq 1492 5139 (by decide +kernel)
include s h eq in
private theorem c129 : Cut (present s) (2^1575) 0 := oneCut s h eq 1575 5196 (by decide +kernel)
include s h eq in
private theorem c130 : Cut (present s) (2^1576) 0 := oneCut s h eq 1576 5196 (by decide +kernel)
include s h eq in
private theorem c131 : Cut (present s) (2^1577) 0 := oneCut s h eq 1577 5196 (by decide +kernel)
include s h eq in
private theorem c132 : Cut (present s) (2^1578) 0 := oneCut s h eq 1578 5164 (by decide +kernel)
include s h eq in
private theorem c133 : Cut (present s) (2^1579) 0 := oneCut s h eq 1579 5164 (by decide +kernel)
include s h eq in
private theorem c134 : Cut (present s) (2^1580) 0 := oneCut s h eq 1580 5164 (by decide +kernel)
include s h eq in
private theorem c135 : Cut (present s) (2^1593) 0 := oneCut s h eq 1593 1040 (by decide +kernel)
include s h eq in
private theorem c136 : Cut (present s) (2^1594) 0 := oneCut s h eq 1594 1040 (by decide +kernel)
include s h eq in
private theorem c137 : Cut (present s) (2^1595) 0 := oneCut s h eq 1595 1040 (by decide +kernel)
include s h eq in
private theorem c138 : Cut (present s) (2^1599) 0 := oneCut s h eq 1599 5137 (by decide +kernel)
include s h eq in
private theorem c139 : Cut (present s) (2^1600) 0 := oneCut s h eq 1600 5137 (by decide +kernel)
include s h eq in
private theorem c140 : Cut (present s) (2^1601) 0 := oneCut s h eq 1601 5137 (by decide +kernel)
include s h eq in
private theorem c141 : Cut (present s) (2^1603) 0 := oneCut s h eq 1603 5266 (by decide +kernel)
include s h eq in
private theorem c142 : Cut (present s) (2^1604) 0 := oneCut s h eq 1604 5266 (by decide +kernel)
include s h eq in
private theorem c143 : Cut (present s) (2^1605) 0 := oneCut s h eq 1605 1040 (by decide +kernel)
include s h eq in
private theorem c144 : Cut (present s) (2^1606) 0 := oneCut s h eq 1606 1040 (by decide +kernel)
include s h eq in
private theorem c145 : Cut (present s) (2^1607) 0 := oneCut s h eq 1607 1040 (by decide +kernel)
include s h eq in
private theorem c146 : Cut (present s) (2^1613) 0 := oneCut s h eq 1613 5137 (by decide +kernel)
include s h eq in
private theorem c147 : Cut (present s) (2^1616) 0 := oneCut s h eq 1616 5146 (by decide +kernel)
include s h eq in
private theorem c148 : Cut (present s) (2^1619) 0 := oneCut s h eq 1619 1040 (by decide +kernel)
include s h eq in
private theorem c149 : Cut (present s) (2^1622) 0 := oneCut s h eq 1622 5260 (by decide +kernel)
include s h eq in
private theorem c150 : Cut (present s) (2^1641) 0 := oneCut s h eq 1641 5170 (by decide +kernel)
include s h eq in
private theorem c151 : Cut (present s) (2^1642) 0 := oneCut s h eq 1642 5170 (by decide +kernel)
include s h eq in
private theorem c152 : Cut (present s) (2^1643) 0 := oneCut s h eq 1643 5170 (by decide +kernel)
include s h eq in
private theorem c153 : Cut (present s) (2^1650) 0 := oneCut s h eq 1650 5162 (by decide +kernel)
include s h eq in
private theorem c154 : Cut (present s) (2^1651) 0 := oneCut s h eq 1651 5162 (by decide +kernel)
include s h eq in
private theorem c155 : Cut (present s) (2^1652) 0 := oneCut s h eq 1652 5162 (by decide +kernel)
include s h eq in
private theorem c156 : Cut (present s) (2^1661) 0 := oneCut s h eq 1661 5160 (by decide +kernel)
include s h eq in
private theorem c157 : Cut (present s) (2^1664) 0 := oneCut s h eq 1664 4650 (by decide +kernel)
include s h eq in
private theorem c158 : Cut (present s) (2^1667) 0 := oneCut s h eq 1667 4650 (by decide +kernel)
include s h eq in
private theorem c159 : Cut (present s) (2^1670) 0 := oneCut s h eq 1670 4652 (by decide +kernel)
include s h eq in
private theorem c160 : Cut (present s) (2^1673) 0 := oneCut s h eq 1673 4652 (by decide +kernel)
include s h eq in
private theorem c161 : Cut (present s) (2^1676) 0 := oneCut s h eq 1676 4142 (by decide +kernel)
include s h eq in
private theorem c162 : Cut (present s) (2^1679) 0 := oneCut s h eq 1679 4142 (by decide +kernel)
include s h eq in
private theorem c163 : Cut (present s) (2^1685) 0 := oneCut s h eq 1685 5137 (by decide +kernel)
include s h eq in
private theorem c164 : Cut (present s) (2^1688) 0 := oneCut s h eq 1688 5138 (by decide +kernel)
include s h eq in
private theorem c165 : Cut (present s) (2^1691) 0 := oneCut s h eq 1691 1040 (by decide +kernel)
include s h eq in
private theorem c166 : Cut (present s) (2^1700) 0 := oneCut s h eq 1700 5162 (by decide +kernel)
include s h eq in
private theorem c167 : Cut (present s) (2^1703) 0 := oneCut s h eq 1703 1040 (by decide +kernel)
include s h eq in
private theorem c168 : Cut (present s) (2^1737) 0 := oneCut s h eq 1737 5185 (by decide +kernel)
include s h eq in
private theorem c169 : Cut (present s) (2^1738) 0 := oneCut s h eq 1738 5185 (by decide +kernel)
include s h eq in
private theorem c170 : Cut (present s) (2^1739) 0 := oneCut s h eq 1739 5185 (by decide +kernel)
include s h eq in
private theorem c171 : Cut (present s) (2^1743) 0 := oneCut s h eq 1743 1088 (by decide +kernel)
include s h eq in
private theorem c172 : Cut (present s) (2^1744) 0 := oneCut s h eq 1744 1088 (by decide +kernel)
include s h eq in
private theorem c173 : Cut (present s) (2^1745) 0 := oneCut s h eq 1745 1088 (by decide +kernel)
include s h eq in
private theorem c174 : Cut (present s) (2^1746) 0 := oneCut s h eq 1746 5444 (by decide +kernel)
include s h eq in
private theorem c175 : Cut (present s) (2^1748) 0 := oneCut s h eq 1748 5444 (by decide +kernel)
include s h eq in
private theorem c176 : Cut (present s) (2^1749) 0 := oneCut s h eq 1749 1088 (by decide +kernel)
include s h eq in
private theorem c177 : Cut (present s) (2^1750) 0 := oneCut s h eq 1750 1088 (by decide +kernel)
include s h eq in
private theorem c178 : Cut (present s) (2^1751) 0 := oneCut s h eq 1751 1088 (by decide +kernel)
include s h eq in
private theorem c179 : Cut (present s) (2^1757) 0 := oneCut s h eq 1757 5185 (by decide +kernel)
include s h eq in
private theorem c180 : Cut (present s) (2^1766) 0 := oneCut s h eq 1766 5132 (by decide +kernel)
include s h eq in
private theorem c181 : Cut (present s) (2^1769) 0 := oneCut s h eq 1769 1088 (by decide +kernel)
include s h eq in
private theorem c182 : Cut (present s) (2^1772) 0 := oneCut s h eq 1772 5164 (by decide +kernel)
include s h eq in
private theorem c183 : Cut (present s) (2^1775) 0 := oneCut s h eq 1775 1088 (by decide +kernel)
include s h eq in
private theorem c184 : Cut (present s) (2^1781) 0 := oneCut s h eq 1781 5137 (by decide +kernel)
include s h eq in
private theorem c185 : Cut (present s) (2^1787) 0 := oneCut s h eq 1787 1040 (by decide +kernel)
include s h eq in
private theorem c186 : Cut (present s) (2^1793) 0 := oneCut s h eq 1793 5137 (by decide +kernel)
include s h eq in
private theorem c187 : Cut (present s) (2^1799) 0 := oneCut s h eq 1799 1040 (by decide +kernel)
include s h eq in
private theorem c188 : Cut (present s) (2^1829) 0 := oneCut s h eq 1829 5185 (by decide +kernel)
include s h eq in
private theorem c189 : Cut (present s) (2^1832) 0 := oneCut s h eq 1832 5410 (by decide +kernel)
include s h eq in
private theorem c190 : Cut (present s) (2^1838) 0 := oneCut s h eq 1838 5196 (by decide +kernel)
include s h eq in
private theorem c191 : Cut (present s) (2^1841) 0 := oneCut s h eq 1841 1088 (by decide +kernel)
include s h eq in
private theorem c192 : Cut (present s) (2^2037) 0 := oneCut s h eq 2037 5162 (by decide +kernel)
include s h eq in
private theorem c193 : Cut (present s) (2^2133) 0 := oneCut s h eq 2133 1088 (by decide +kernel)
include s h eq in
private theorem c194 : Cut (present s) (2^2219) 0 := oneCut s h eq 2219 5170 (by decide +kernel)
include s h eq in
private theorem c195 : Cut (present s) (2^2225) 0 := oneCut s h eq 2225 1088 (by decide +kernel)
include s h eq in
private theorem c196 : Cut (present s) (2^2350) 0 := oneCut s h eq 2350 5164 (by decide +kernel)
include s h eq in
private theorem c197 : Cut (present s) (2^2374) 0 := oneCut s h eq 2374 1040 (by decide +kernel)
include s h eq in
private theorem c198 : Cut (present s) (2^2387) 0 := oneCut s h eq 2387 1040 (by decide +kernel)
include s h eq in
private theorem c199 : Cut (present s) (2^2393) 0 := oneCut s h eq 2393 5196 (by decide +kernel)
include s h eq in
private theorem c200 : Cut (present s) (2^1557 ||| 2^1558) 0 := pairCut s h eq 1558 1557 201335928 (by decide +kernel)
include s h eq in
private theorem c201 : Cut (present s) (2^1557 ||| 2^1570) 0 := pairCut s h eq 1570 1557 100674672 (by decide +kernel)
include s h eq in
private theorem c202 : Cut (present s) (2^1557 ||| 2^1648) 0 := pairCut s h eq 1648 1557 100674648 (by decide +kernel)
include s h eq in
private theorem c203 : Cut (present s) (2^1557 ||| 2^1654) 0 := pairCut s h eq 1654 1557 100670544 (by decide +kernel)
include s h eq in
private theorem c204 : Cut (present s) (2^1557 ||| 2^1559) 0 := pairCut s h eq 1559 1557 201335928 (by decide +kernel)
include s h eq in
private theorem c205 : Cut (present s) (2^1557 ||| 2^1571) 0 := pairCut s h eq 1571 1557 201337968 (by decide +kernel)
include s h eq in
private theorem c206 : Cut (present s) (2^1557 ||| 2^1583) 0 := pairCut s h eq 1583 1557 370023504 (by decide +kernel)
include s h eq in
private theorem c207 : Cut (present s) (2^1557 ||| 2^1625) 0 := pairCut s h eq 1625 1557 100668568 (by decide +kernel)
include s h eq in
private theorem c208 : Cut (present s) (2^1557 ||| 2^1649) 0 := pairCut s h eq 1649 1557 201337944 (by decide +kernel)
include s h eq in
private theorem c209 : Cut (present s) (2^1557 ||| 2^1655) 0 := pairCut s h eq 1655 1557 371596368 (by decide +kernel)
include s h eq in
private theorem c210 : Cut (present s) (2^790 ||| 2^1557) 0 := pairCut s h eq 790 1557 336013432 (by decide +kernel)
include s h eq in
private theorem c211 : Cut (present s) (2^586 ||| 2^1747) 0 := pairCut s h eq 586 1747 138417169 (by decide +kernel)
include s h eq in
private theorem c212 : Cut (present s) (2^700 ||| 2^1747) 0 := pairCut s h eq 700 1747 340530344 (by decide +kernel)
include s h eq in
private theorem c213 : Cut (present s) (2^587 ||| 2^1747) 0 := pairCut s h eq 587 1747 138417169 (by decide +kernel)
include s h eq in
private theorem c214 : Cut (present s) (2^701 ||| 2^1747) 0 := pairCut s h eq 701 1747 340530344 (by decide +kernel)
include s h eq in
private theorem c215 : Cut (present s) (2^831 ||| 2^1747) 0 := pairCut s h eq 831 1747 340071441 (by decide +kernel)
include s h eq in
private theorem c216 : Cut (present s) (2^939 ||| 2^1747) 0 := pairCut s h eq 939 1747 100668472 (by decide +kernel)
include s h eq in
private theorem c217 : Cut (present s) (2^833 ||| 2^1747) 0 := pairCut s h eq 833 1747 340071441 (by decide +kernel)
include s h eq in
private theorem c218 : Cut (present s) (2^1571 ||| 2^1747) 0 := pairCut s h eq 1571 1747 167778372 (by decide +kernel)
include s h eq in
private theorem c219 : Cut (present s) (2^1625 ||| 2^1747) 0 := pairCut s h eq 1625 1747 340530193 (by decide +kernel)
include s h eq in
private theorem c220 : Cut (present s) (2^1557 ||| 2^1694 ||| 2^1747) 0 := manyCut s h eq {1557,1694,1747} {2} {2} 0 (by decide +kernel)
include s h eq in
private theorem c221 : Cut (present s) (2^1697 ||| 2^1747) 0 := pairCut s h eq 1697 1747 100668433 (by decide +kernel)
include s h eq in
private theorem c222 : Cut (present s) (2^1557 ||| 2^1747 ||| 2^1760) 0 := manyCut s h eq {1557,1747,1760} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c223 : Cut (present s) (2^1557 ||| 2^1747 ||| 2^1763) 0 := manyCut s h eq {1557,1747,1763} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c224 : Cut (present s) (2^1747 ||| 2^1784) 0 := pairCut s h eq 1784 1747 340923409 (by decide +kernel)
include s h eq in
private theorem c225 : Cut (present s) (2^1747 ||| 2^1790) 0 := pairCut s h eq 1790 1747 4456516 (by decide +kernel)
include s h eq in
private theorem c226 : Cut (present s) (2^1747 ||| 2^1796) 0 := pairCut s h eq 1796 1747 4456516 (by decide +kernel)
include s h eq in
private theorem c227 : Cut (present s) (2^1747 ||| 2^1835) 0 := pairCut s h eq 1835 1747 71308898 (by decide +kernel)
include s h eq in
private theorem c228 : Cut (present s) (2^1558 ||| 2^1569) 0 := pairCut s h eq 1558 1569 167783536 (by decide +kernel)
include s h eq in
private theorem c229 : Cut (present s) (2^1569 ||| 2^1570) 0 := pairCut s h eq 1570 1569 34079240 (by decide +kernel)
include s h eq in
private theorem c230 : Cut (present s) (2^1569 ||| 2^1654) 0 := pairCut s h eq 1654 1569 338302506 (by decide +kernel)
include s h eq in
private theorem c231 : Cut (present s) (2^1569 ||| 2^1747) 0 := pairCut s h eq 1747 1569 100668484 (by decide +kernel)
include s h eq in
private theorem c232 : Cut (present s) (2^1559 ||| 2^1569) 0 := pairCut s h eq 1559 1569 167783536 (by decide +kernel)
include s h eq in
private theorem c233 : Cut (present s) (2^1569 ||| 2^1571) 0 := pairCut s h eq 1571 1569 34079240 (by decide +kernel)
include s h eq in
private theorem c234 : Cut (present s) (2^1569 ||| 2^1583) 0 := pairCut s h eq 1583 1569 34079240 (by decide +kernel)
include s h eq in
private theorem c235 : Cut (present s) (2^1569 ||| 2^1625) 0 := pairCut s h eq 1625 1569 34079240 (by decide +kernel)
include s h eq in
private theorem c236 : Cut (present s) (2^1648 ||| 2^1649) 0 := pairCut s h eq 1649 1648 35652128 (by decide +kernel)
include s h eq in
private theorem c237 : Cut (present s) (2^1648 ||| 2^1655) 0 := pairCut s h eq 1655 1648 35652128 (by decide +kernel)
include s h eq in
private theorem c238 : Cut (present s) (2^1648 ||| 2^1694) 0 := pairCut s h eq 1694 1648 35652128 (by decide +kernel)
include s h eq in
private theorem c239 : Cut (present s) (2^1648 ||| 2^1697) 0 := pairCut s h eq 1697 1648 35652128 (by decide +kernel)
include s h eq in
private theorem c240 : Cut (present s) (2^1569 ||| 2^1760) 0 := pairCut s h eq 1760 1569 34079240 (by decide +kernel)
include s h eq in
private theorem c241 : Cut (present s) (2^1569 ||| 2^1763) 0 := pairCut s h eq 1763 1569 34079240 (by decide +kernel)
include s h eq in
private theorem c242 : Cut (present s) (2^1648 ||| 2^1784) 0 := pairCut s h eq 1784 1648 100668434 (by decide +kernel)
include s h eq in
private theorem c243 : Cut (present s) (2^1569 ||| 2^1790) 0 := pairCut s h eq 1790 1569 100668484 (by decide +kernel)
include s h eq in
private theorem c244 : Cut (present s) (2^1648 ||| 2^1796) 0 := pairCut s h eq 1796 1648 100668498 (by decide +kernel)
include s h eq in
private theorem c245 : Cut (present s) (2^1648 ||| 2^1835) 0 := pairCut s h eq 1835 1648 35652128 (by decide +kernel)
include s h eq in
private theorem c246 : Cut (present s) (2^1558 ||| 2^1581) 0 := pairCut s h eq 1558 1581 167779408 (by decide +kernel)
include s h eq in
private theorem c247 : Cut (present s) (2^1570 ||| 2^1581) 0 := pairCut s h eq 1570 1581 34079240 (by decide +kernel)
include s h eq in
private theorem c248 : Cut (present s) (2^1581 ||| 2^1648) 0 := pairCut s h eq 1648 1581 100669996 (by decide +kernel)
include s h eq in
private theorem c249 : Cut (present s) (2^1581 ||| 2^1654) 0 := pairCut s h eq 1654 1581 271454254 (by decide +kernel)
include s h eq in
private theorem c250 : Cut (present s) (2^1559 ||| 2^1581) 0 := pairCut s h eq 1559 1581 167779408 (by decide +kernel)
include s h eq in
private theorem c251 : Cut (present s) (2^1571 ||| 2^1581) 0 := pairCut s h eq 1571 1581 34079240 (by decide +kernel)
include s h eq in
private theorem c252 : Cut (present s) (2^1581 ||| 2^1583) 0 := pairCut s h eq 1583 1581 786444 (by decide +kernel)
include s h eq in
private theorem c253 : Cut (present s) (2^1581 ||| 2^1625) 0 := pairCut s h eq 1625 1581 786444 (by decide +kernel)
include s h eq in
private theorem c254 : Cut (present s) (2^1581 ||| 2^1649) 0 := pairCut s h eq 1649 1581 371989036 (by decide +kernel)
include s h eq in
private theorem c255 : Cut (present s) (2^1581 ||| 2^1655) 0 := pairCut s h eq 1655 1581 271454254 (by decide +kernel)
include s h eq in
private theorem c256 : Cut (present s) (2^1581 ||| 2^1694) 0 := pairCut s h eq 1694 1581 100669996 (by decide +kernel)
include s h eq in
private theorem c257 : Cut (present s) (2^1581 ||| 2^1697) 0 := pairCut s h eq 1697 1581 100669996 (by decide +kernel)
include s h eq in
private theorem c258 : Cut (present s) (2^1581 ||| 2^1760) 0 := pairCut s h eq 1760 1581 34079240 (by decide +kernel)
include s h eq in
private theorem c259 : Cut (present s) (2^1581 ||| 2^1763) 0 := pairCut s h eq 1763 1581 34079240 (by decide +kernel)
include s h eq in
private theorem c260 : Cut (present s) (2^1581 ||| 2^1784) 0 := pairCut s h eq 1784 1581 336795692 (by decide +kernel)
include s h eq in
private theorem c261 : Cut (present s) (2^790 ||| 2^1581) 0 := pairCut s h eq 790 1581 336009768 (by decide +kernel)
include s h eq in
private theorem c262 : Cut (present s) (2^676 ||| 2^1581 ||| 2^1747) 0 := manyCut s h eq {676,1581,1747} {1,2,3} {2} 1 (by decide +kernel)
include s h eq in
private theorem c263 : Cut (present s) (2^1602 ||| 2^1648) 0 := pairCut s h eq 1648 1602 100669458 (by decide +kernel)
include s h eq in
private theorem c264 : Cut (present s) (2^586 ||| 2^1602) 0 := pairCut s h eq 586 1602 336794689 (by decide +kernel)
include s h eq in
private theorem c265 : Cut (present s) (2^700 ||| 2^1602) 0 := pairCut s h eq 700 1602 100668520 (by decide +kernel)
include s h eq in
private theorem c266 : Cut (present s) (2^587 ||| 2^1602) 0 := pairCut s h eq 587 1602 336794689 (by decide +kernel)
include s h eq in
private theorem c267 : Cut (present s) (2^831 ||| 2^1602) 0 := pairCut s h eq 831 1602 135271489 (by decide +kernel)
include s h eq in
private theorem c268 : Cut (present s) (2^939 ||| 2^1602) 0 := pairCut s h eq 939 1602 338826536 (by decide +kernel)
include s h eq in
private theorem c269 : Cut (present s) (2^833 ||| 2^1602) 0 := pairCut s h eq 833 1602 135271489 (by decide +kernel)
include s h eq in
private theorem c270 : Cut (present s) (2^941 ||| 2^1602) 0 := pairCut s h eq 941 1602 338826536 (by decide +kernel)
include s h eq in
private theorem c271 : Cut (present s) (2^1602 ||| 2^1625) 0 := pairCut s h eq 1625 1602 68163100 (by decide +kernel)
include s h eq in
private theorem c272 : Cut (present s) (2^1602 ||| 2^1649) 0 := pairCut s h eq 1649 1602 167778322 (by decide +kernel)
include s h eq in
private theorem c273 : Cut (present s) (2^405 ||| 2^1602) 0 := pairCut s h eq 405 1602 336993298 (by decide +kernel)
include s h eq in
private theorem c274 : Cut (present s) (2^495 ||| 2^1602) 0 := pairCut s h eq 495 1602 470947858 (by decide +kernel)
include s h eq in
private theorem c275 : Cut (present s) (2^540 ||| 2^1602) 0 := pairCut s h eq 540 1602 336993298 (by decide +kernel)
include s h eq in
private theorem c276 : Cut (present s) (2^543 ||| 2^1602) 0 := pairCut s h eq 543 1602 68164626 (by decide +kernel)
include s h eq in
private theorem c277 : Cut (present s) (2^585 ||| 2^1602) 0 := pairCut s h eq 585 1602 336794689 (by decide +kernel)
include s h eq in
private theorem c278 : Cut (present s) (2^832 ||| 2^1602) 0 := pairCut s h eq 832 1602 135271489 (by decide +kernel)
include s h eq in
private theorem c279 : Cut (present s) (2^1558 ||| 2^1559) 0 := pairCut s h eq 1559 1558 201335928 (by decide +kernel)
include s h eq in
private theorem c280 : Cut (present s) (2^1558 ||| 2^1571) 0 := pairCut s h eq 1571 1558 201337968 (by decide +kernel)
include s h eq in
private theorem c281 : Cut (present s) (2^1558 ||| 2^1583) 0 := pairCut s h eq 1583 1558 370023504 (by decide +kernel)
include s h eq in
private theorem c282 : Cut (present s) (2^1558 ||| 2^1655) 0 := pairCut s h eq 1655 1558 371596368 (by decide +kernel)
include s h eq in
private theorem c283 : Cut (present s) (2^1558 ||| 2^1602 ||| 2^1694) 0 := manyCut s h eq {1558,1602,1694} {2} {2} 0 (by decide +kernel)
include s h eq in
private theorem c284 : Cut (present s) (2^1558 ||| 2^1602 ||| 2^1697) 0 := manyCut s h eq {1558,1602,1697} {2} {2} 0 (by decide +kernel)
include s h eq in
private theorem c285 : Cut (present s) (2^1558 ||| 2^1602 ||| 2^1760) 0 := manyCut s h eq {1558,1602,1760} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c286 : Cut (present s) (2^1602 ||| 2^1763) 0 := pairCut s h eq 1763 1602 100668481 (by decide +kernel)
include s h eq in
private theorem c287 : Cut (present s) (2^1602 ||| 2^1784) 0 := pairCut s h eq 1784 1602 1179666 (by decide +kernel)
include s h eq in
private theorem c288 : Cut (present s) (2^1602 ||| 2^1790) 0 := pairCut s h eq 1790 1602 341054529 (by decide +kernel)
include s h eq in
private theorem c289 : Cut (present s) (2^1558 ||| 2^1796) 0 := pairCut s h eq 1796 1558 341187664 (by decide +kernel)
include s h eq in
private theorem c290 : Cut (present s) (2^1558 ||| 2^1835) 0 := pairCut s h eq 1835 1558 100668768 (by decide +kernel)
include s h eq in
private theorem c291 : Cut (present s) (2^855 ||| 2^1570) 0 := pairCut s h eq 855 1570 470881604 (by decide +kernel)
include s h eq in
private theorem c292 : Cut (present s) (2^1032 ||| 2^1570) 0 := pairCut s h eq 1032 1570 100668740 (by decide +kernel)
include s h eq in
private theorem c293 : Cut (present s) (2^857 ||| 2^1570) 0 := pairCut s h eq 857 1570 470881604 (by decide +kernel)
include s h eq in
private theorem c294 : Cut (present s) (2^1559 ||| 2^1570) 0 := pairCut s h eq 1559 1570 167783536 (by decide +kernel)
include s h eq in
private theorem c295 : Cut (present s) (2^1570 ||| 2^1571) 0 := pairCut s h eq 1571 1570 34079240 (by decide +kernel)
include s h eq in
private theorem c296 : Cut (present s) (2^1570 ||| 2^1583) 0 := pairCut s h eq 1583 1570 34079240 (by decide +kernel)
include s h eq in
private theorem c297 : Cut (present s) (2^1570 ||| 2^1625) 0 := pairCut s h eq 1625 1570 34079240 (by decide +kernel)
include s h eq in
private theorem c298 : Cut (present s) (2^1570 ||| 2^1602 ||| 2^1655) 0 := manyCut s h eq {1570,1602,1655} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c299 : Cut (present s) (2^1570 ||| 2^1760) 0 := pairCut s h eq 1760 1570 34079240 (by decide +kernel)
include s h eq in
private theorem c300 : Cut (present s) (2^1570 ||| 2^1763) 0 := pairCut s h eq 1763 1570 34079240 (by decide +kernel)
include s h eq in
private theorem c301 : Cut (present s) (2^1570 ||| 2^1790) 0 := pairCut s h eq 1790 1570 100668484 (by decide +kernel)
include s h eq in
private theorem c302 : Cut (present s) (2^1570 ||| 2^1796) 0 := pairCut s h eq 1796 1570 100668500 (by decide +kernel)
include s h eq in
private theorem c303 : Cut (present s) (2^1570 ||| 2^1835) 0 := pairCut s h eq 1835 1570 100668768 (by decide +kernel)
include s h eq in
private theorem c304 : Cut (present s) (2^790 ||| 2^1570) 0 := pairCut s h eq 790 1570 201332036 (by decide +kernel)
include s h eq in
private theorem c305 : Cut (present s) (2^802 ||| 2^1570) 0 := pairCut s h eq 802 1570 201333792 (by decide +kernel)
include s h eq in
private theorem c306 : Cut (present s) (2^832 ||| 2^1570) 0 := pairCut s h eq 832 1570 470882856 (by decide +kernel)
include s h eq in
private theorem c307 : Cut (present s) (2^417 ||| 2^1694) 0 := pairCut s h eq 417 1694 411702410 (by decide +kernel)
include s h eq in
private theorem c308 : Cut (present s) (2^606 ||| 2^1694) 0 := pairCut s h eq 606 1694 411702410 (by decide +kernel)
include s h eq in
private theorem c309 : Cut (present s) (2^604 ||| 2^801) 0 := pairCut s h eq 604 801 474028322 (by decide +kernel)
include s h eq in
private theorem c310 : Cut (present s) (2^605 ||| 2^801) 0 := pairCut s h eq 605 801 474028322 (by decide +kernel)
include s h eq in
private theorem c311 : Cut (present s) (2^801 ||| 2^803) 0 := pairCut s h eq 803 801 16908546 (by decide +kernel)
include s h eq in
private theorem c312 : Cut (present s) (2^801 ||| 2^845 ||| 2^1570) 0 := manyCut s h eq {801,845,1570} {2,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c313 : Cut (present s) (2^603 ||| 2^801) 0 := pairCut s h eq 603 801 201333026 (by decide +kernel)
include s h eq in
private theorem c314 : Cut (present s) (2^609 ||| 2^801 ||| 2^1570) 0 := manyCut s h eq {609,801,1570} {1,3} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c315 : Cut (present s) (2^636 ||| 2^1694) 0 := pairCut s h eq 636 1694 67377704 (by decide +kernel)
include s h eq in
private theorem c316 : Cut (present s) (2^801 ||| 2^844 ||| 2^1570) 0 := manyCut s h eq {801,844,1570} {2,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c317 : Cut (present s) (2^496 ||| 2^917) 0 := pairCut s h eq 496 917 470881420 (by decide +kernel)
include s h eq in
private theorem c318 : Cut (present s) (2^604 ||| 2^917) 0 := pairCut s h eq 604 917 470881356 (by decide +kernel)
include s h eq in
private theorem c319 : Cut (present s) (2^721 ||| 2^917 ||| 2^1694) 0 := manyCut s h eq {721,917,1694} {4,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c320 : Cut (present s) (2^497 ||| 2^917) 0 := pairCut s h eq 497 917 201331852 (by decide +kernel)
include s h eq in
private theorem c321 : Cut (present s) (2^605 ||| 2^917) 0 := pairCut s h eq 605 917 469832780 (by decide +kernel)
include s h eq in
private theorem c322 : Cut (present s) (2^683 ||| 2^917) 0 := pairCut s h eq 683 917 336800819 (by decide +kernel)
include s h eq in
private theorem c323 : Cut (present s) (2^701 ||| 2^917) 0 := pairCut s h eq 701 917 201331788 (by decide +kernel)
include s h eq in
private theorem c324 : Cut (present s) (2^722 ||| 2^917) 0 := pairCut s h eq 722 917 405941267 (by decide +kernel)
include s h eq in
private theorem c325 : Cut (present s) (2^507 ||| 2^801 ||| 2^917 ||| 2^1570) 0 := manyCut s h eq {507,801,917,1570} {2,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c326 : Cut (present s) (2^603 ||| 2^917) 0 := pairCut s h eq 603 917 470881356 (by decide +kernel)
include s h eq in
private theorem c327 : Cut (present s) (2^648 ||| 2^917) 0 := pairCut s h eq 648 917 470881420 (by decide +kernel)
include s h eq in
private theorem c328 : Cut (present s) (2^844 ||| 2^917) 0 := pairCut s h eq 844 917 336665617 (by decide +kernel)
include s h eq in
private theorem c329 : Cut (present s) (2^892 ||| 2^917) 0 := pairCut s h eq 892 917 18874656 (by decide +kernel)
include s h eq in
private theorem c330 : Cut (present s) (2^917 ||| 2^928) 0 := pairCut s h eq 928 917 18874656 (by decide +kernel)
include s h eq in
private theorem c331 : Cut (present s) (2^801 ||| 2^1015) 0 := pairCut s h eq 1015 801 16908546 (by decide +kernel)
include s h eq in
private theorem c332 : Cut (present s) (2^604 ||| 2^677) 0 := pairCut s h eq 604 677 339811393 (by decide +kernel)
include s h eq in
private theorem c333 : Cut (present s) (2^676 ||| 2^677) 0 := pairCut s h eq 676 677 339811329 (by decide +kernel)
include s h eq in
private theorem c334 : Cut (present s) (2^677 ||| 2^682) 0 := pairCut s h eq 682 677 341908545 (by decide +kernel)
include s h eq in
private theorem c335 : Cut (present s) (2^677 ||| 2^721 ||| 2^917) 0 := manyCut s h eq {677,721,917} {1,2,3} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c336 : Cut (present s) (2^605 ||| 2^1034) 0 := pairCut s h eq 605 1034 340536389 (by decide +kernel)
include s h eq in
private theorem c337 : Cut (present s) (2^683 ||| 2^1034) 0 := pairCut s h eq 683 1034 83891362 (by decide +kernel)
include s h eq in
private theorem c338 : Cut (present s) (2^722 ||| 2^1034) 0 := pairCut s h eq 722 1034 201337863 (by decide +kernel)
include s h eq in
private theorem c339 : Cut (present s) (2^417 ||| 2^1034) 0 := pairCut s h eq 417 1034 345643332 (by decide +kernel)
include s h eq in
private theorem c340 : Cut (present s) (2^507 ||| 2^1034) 0 := pairCut s h eq 507 1034 67639620 (by decide +kernel)
include s h eq in
private theorem c341 : Cut (present s) (2^648 ||| 2^1034) 0 := pairCut s h eq 648 1034 341322759 (by decide +kernel)
include s h eq in
private theorem c342 : Cut (present s) (2^681 ||| 2^801) 0 := pairCut s h eq 681 801 67247394 (by decide +kernel)
include s h eq in
private theorem c343 : Cut (present s) (2^699 ||| 2^1602) 0 := pairCut s h eq 699 1602 100668520 (by decide +kernel)
include s h eq in
private theorem c344 : Cut (present s) (2^732 ||| 2^1570) 0 := pairCut s h eq 732 1570 100668740 (by decide +kernel)
include s h eq in
private theorem c345 : Cut (present s) (2^801 ||| 2^844 ||| 2^1034) 0 := manyCut s h eq {801,844,1034} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c346 : Cut (present s) (2^801 ||| 2^856 ||| 2^1034) 0 := manyCut s h eq {801,856,1034} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c347 : Cut (present s) (2^892 ||| 2^1570) 0 := pairCut s h eq 892 1570 338304040 (by decide +kernel)
include s h eq in
private theorem c348 : Cut (present s) (2^604 ||| 2^675) 0 := pairCut s h eq 604 675 339811393 (by decide +kernel)
include s h eq in
private theorem c349 : Cut (present s) (2^675 ||| 2^676) 0 := pairCut s h eq 676 675 339811329 (by decide +kernel)
include s h eq in
private theorem c350 : Cut (present s) (2^675 ||| 2^682) 0 := pairCut s h eq 682 675 341908545 (by decide +kernel)
include s h eq in
private theorem c351 : Cut (present s) (2^605 ||| 2^675) 0 := pairCut s h eq 605 675 339811393 (by decide +kernel)
include s h eq in
private theorem c352 : Cut (present s) (2^675 ||| 2^677) 0 := pairCut s h eq 677 675 339811329 (by decide +kernel)
include s h eq in
private theorem c353 : Cut (present s) (2^675 ||| 2^701) 0 := pairCut s h eq 701 675 341908545 (by decide +kernel)
include s h eq in
private theorem c354 : Cut (present s) (2^496 ||| 2^497) 0 := pairCut s h eq 496 497 8650884 (by decide +kernel)
include s h eq in
private theorem c355 : Cut (present s) (2^497 ||| 2^675 ||| 2^721) 0 := manyCut s h eq {497,675,721} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c356 : Cut (present s) (2^682 ||| 2^720) 0 := pairCut s h eq 682 720 338826418 (by decide +kernel)
include s h eq in
private theorem c357 : Cut (present s) (2^720 ||| 2^721) 0 := pairCut s h eq 721 720 9437328 (by decide +kernel)
include s h eq in
private theorem c358 : Cut (present s) (2^720 ||| 2^916 ||| 2^1694) 0 := manyCut s h eq {720,916,1694} {4,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c359 : Cut (present s) (2^720 ||| 2^928 ||| 2^1694) 0 := manyCut s h eq {720,928,1694} {4,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c360 : Cut (present s) (2^940 ||| 2^1570) 0 := pairCut s h eq 940 1570 338304552 (by decide +kernel)
include s h eq in
private theorem c361 : Cut (present s) (2^991 ||| 2^1034) 0 := pairCut s h eq 991 1034 20971840 (by decide +kernel)
include s h eq in
private theorem c362 : Cut (present s) (2^1015 ||| 2^1034) 0 := pairCut s h eq 1015 1034 20971840 (by decide +kernel)
include s h eq in
private theorem c363 : Cut (present s) (2^1033 ||| 2^1034) 0 := pairCut s h eq 1033 1034 20971840 (by decide +kernel)
include s h eq in
private theorem c364 : Cut (present s) (2^720 ||| 2^1105) 0 := pairCut s h eq 1105 720 342895623 (by decide +kernel)
include s h eq in
private theorem c365 : Cut (present s) (2^496 ||| 2^880 ||| 2^1694) 0 := manyCut s h eq {496,880,1694} {2,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c366 : Cut (present s) (2^604 ||| 2^880) 0 := pairCut s h eq 604 880 340072740 (by decide +kernel)
include s h eq in
private theorem c367 : Cut (present s) (2^682 ||| 2^880) 0 := pairCut s h eq 682 880 425989266 (by decide +kernel)
include s h eq in
private theorem c368 : Cut (present s) (2^721 ||| 2^880) 0 := pairCut s h eq 721 880 425989266 (by decide +kernel)
include s h eq in
private theorem c369 : Cut (present s) (2^497 ||| 2^880 ||| 2^1694) 0 := manyCut s h eq {497,880,1694} {2,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c370 : Cut (present s) (2^605 ||| 2^880) 0 := pairCut s h eq 605 880 340072740 (by decide +kernel)
include s h eq in
private theorem c371 : Cut (present s) (2^587 ||| 2^676) 0 := pairCut s h eq 587 676 339811393 (by decide +kernel)
include s h eq in
private theorem c372 : Cut (present s) (2^605 ||| 2^676) 0 := pairCut s h eq 605 676 339811393 (by decide +kernel)
include s h eq in
private theorem c373 : Cut (present s) (2^676 ||| 2^683) 0 := pairCut s h eq 683 676 341908545 (by decide +kernel)
include s h eq in
private theorem c374 : Cut (present s) (2^676 ||| 2^701) 0 := pairCut s h eq 701 676 341908545 (by decide +kernel)
include s h eq in
private theorem c375 : Cut (present s) (2^722 ||| 2^880) 0 := pairCut s h eq 722 880 425989266 (by decide +kernel)
include s h eq in
private theorem c376 : Cut (present s) (2^682 ||| 2^843) 0 := pairCut s h eq 682 843 336794786 (by decide +kernel)
include s h eq in
private theorem c377 : Cut (present s) (2^803 ||| 2^843 ||| 2^1570) 0 := manyCut s h eq {803,843,1570} {2,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c378 : Cut (present s) (2^843 ||| 2^845) 0 := pairCut s h eq 845 843 336665601 (by decide +kernel)
include s h eq in
private theorem c379 : Cut (present s) (2^843 ||| 2^857) 0 := pairCut s h eq 857 843 337189905 (by decide +kernel)
include s h eq in
private theorem c380 : Cut (present s) (2^843 ||| 2^917) 0 := pairCut s h eq 917 843 336665617 (by decide +kernel)
include s h eq in
private theorem c381 : Cut (present s) (2^843 ||| 2^941) 0 := pairCut s h eq 941 843 337189905 (by decide +kernel)
include s h eq in
private theorem c382 : Cut (present s) (2^843 ||| 2^844) 0 := pairCut s h eq 844 843 336665601 (by decide +kernel)
include s h eq in
private theorem c383 : Cut (present s) (2^843 ||| 2^856) 0 := pairCut s h eq 856 843 337189905 (by decide +kernel)
include s h eq in
private theorem c384 : Cut (present s) (2^604 ||| 2^843 ||| 2^1034) 0 := manyCut s h eq {604,843,1034} {1,2,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c385 : Cut (present s) (2^843 ||| 2^916) 0 := pairCut s h eq 916 843 336665617 (by decide +kernel)
include s h eq in
private theorem c386 : Cut (present s) (2^925 ||| 2^1602 ||| 2^1694) 0 := manyCut s h eq {925,1602,1694} {0,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c387 : Cut (present s) (2^1034 ||| 2^1105) 0 := pairCut s h eq 1105 1034 20971840 (by decide +kernel)
include s h eq in
private theorem c388 : Cut (present s) (2^497 ||| 2^676 ||| 2^880) 0 := manyCut s h eq {497,676,880} {1,3,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c389 : Cut (present s) (2^496 ||| 2^928 ||| 2^1694) 0 := manyCut s h eq {496,928,1694} {2,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c390 : Cut (present s) (2^721 ||| 2^928 ||| 2^1694) 0 := manyCut s h eq {721,928,1694} {4,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c391 : Cut (present s) (2^497 ||| 2^928 ||| 2^1694) 0 := manyCut s h eq {497,928,1694} {2,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c392 : Cut (present s) (2^606 ||| 2^928) 0 := pairCut s h eq 606 928 354686090 (by decide +kernel)
include s h eq in
private theorem c393 : Cut (present s) (2^496 ||| 2^915) 0 := pairCut s h eq 496 915 470881420 (by decide +kernel)
include s h eq in
private theorem c394 : Cut (present s) (2^604 ||| 2^915) 0 := pairCut s h eq 604 915 470881356 (by decide +kernel)
include s h eq in
private theorem c395 : Cut (present s) (2^721 ||| 2^915 ||| 2^1694) 0 := manyCut s h eq {721,915,1694} {4,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c396 : Cut (present s) (2^497 ||| 2^915) 0 := pairCut s h eq 497 915 470881420 (by decide +kernel)
include s h eq in
private theorem c397 : Cut (present s) (2^417 ||| 2^915) 0 := pairCut s h eq 417 915 403903626 (by decide +kernel)
include s h eq in
private theorem c398 : Cut (present s) (2^844 ||| 2^915) 0 := pairCut s h eq 844 915 336665617 (by decide +kernel)
include s h eq in
private theorem c399 : Cut (present s) (2^856 ||| 2^915) 0 := pairCut s h eq 856 915 403772492 (by decide +kernel)
include s h eq in
private theorem c400 : Cut (present s) (2^892 ||| 2^915) 0 := pairCut s h eq 892 915 18874656 (by decide +kernel)
include s h eq in
private theorem c401 : Cut (present s) (2^915 ||| 2^916) 0 := pairCut s h eq 916 915 273420364 (by decide +kernel)
include s h eq in
private theorem c402 : Cut (present s) (2^915 ||| 2^925) 0 := pairCut s h eq 925 915 18874656 (by decide +kernel)
include s h eq in
private theorem c403 : Cut (present s) (2^915 ||| 2^928) 0 := pairCut s h eq 928 915 18874656 (by decide +kernel)
include s h eq in
private theorem c404 : Cut (present s) (2^915 ||| 2^991) 0 := pairCut s h eq 991 915 83892241 (by decide +kernel)
include s h eq in
private theorem c405 : Cut (present s) (2^994 ||| 2^1570) 0 := pairCut s h eq 994 1570 201332036 (by decide +kernel)
include s h eq in
private theorem c406 : Cut (present s) (2^1015 ||| 2^1694) 0 := pairCut s h eq 1015 1694 338826562 (by decide +kernel)
include s h eq in
private theorem c407 : Cut (present s) (2^1039 ||| 2^1602) 0 := pairCut s h eq 1039 1602 1179666 (by decide +kernel)
include s h eq in
private theorem c408 : Cut (present s) (2^915 ||| 2^1105) 0 := pairCut s h eq 1105 915 18874656 (by decide +kernel)
include s h eq in
private theorem c409 : Cut (present s) (2^604 ||| 2^1033) 0 := pairCut s h eq 604 1033 340536389 (by decide +kernel)
include s h eq in
private theorem c410 : Cut (present s) (2^682 ||| 2^1033) 0 := pairCut s h eq 682 1033 474027170 (by decide +kernel)
include s h eq in
private theorem c411 : Cut (present s) (2^721 ||| 2^1033) 0 := pairCut s h eq 721 1033 201337863 (by decide +kernel)
include s h eq in
private theorem c412 : Cut (present s) (2^676 ||| 2^722 ||| 2^915) 0 := manyCut s h eq {676,722,915} {1,2,3} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c413 : Cut (present s) (2^915 ||| 2^1697) 0 := pairCut s h eq 915 1697 336665617 (by decide +kernel)
include s h eq in
private theorem c414 : Cut (present s) (2^845 ||| 2^1697) 0 := pairCut s h eq 845 1697 336665617 (by decide +kernel)
include s h eq in
private theorem c415 : Cut (present s) (2^917 ||| 2^1697) 0 := pairCut s h eq 917 1697 336665617 (by decide +kernel)
include s h eq in
private theorem c416 : Cut (present s) (2^606 ||| 2^801 ||| 2^1570) 0 := manyCut s h eq {606,801,1570} {1,3} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c417 : Cut (present s) (2^916 ||| 2^1697) 0 := pairCut s h eq 916 1697 336665617 (by decide +kernel)
include s h eq in
private theorem c418 : Cut (present s) (2^928 ||| 2^1697) 0 := pairCut s h eq 928 1697 336927761 (by decide +kernel)
include s h eq in
private theorem c419 : Cut (present s) (2^496 ||| 2^880 ||| 2^1697) 0 := manyCut s h eq {496,880,1697} {2,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c420 : Cut (present s) (2^496 ||| 2^925 ||| 2^1697) 0 := manyCut s h eq {496,925,1697} {2,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c421 : Cut (present s) (2^721 ||| 2^925 ||| 2^1697) 0 := manyCut s h eq {721,925,1697} {4,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c422 : Cut (present s) (2^497 ||| 2^925 ||| 2^1697) 0 := manyCut s h eq {497,925,1697} {2,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c423 : Cut (present s) (2^417 ||| 2^925) 0 := pairCut s h eq 417 925 411702410 (by decide +kernel)
include s h eq in
private theorem c424 : Cut (present s) (2^606 ||| 2^925) 0 := pairCut s h eq 606 925 354686090 (by decide +kernel)
include s h eq in
private theorem c425 : Cut (present s) (2^609 ||| 2^925) 0 := pairCut s h eq 609 925 411703588 (by decide +kernel)
include s h eq in
private theorem c426 : Cut (present s) (2^636 ||| 2^925) 0 := pairCut s h eq 636 925 67377442 (by decide +kernel)
include s h eq in
private theorem c427 : Cut (present s) (2^496 ||| 2^1582) 0 := pairCut s h eq 496 1582 336469132 (by decide +kernel)
include s h eq in
private theorem c428 : Cut (present s) (2^586 ||| 2^1582) 0 := pairCut s h eq 586 1582 336795692 (by decide +kernel)
include s h eq in
private theorem c429 : Cut (present s) (2^604 ||| 2^1582) 0 := pairCut s h eq 604 1582 336403596 (by decide +kernel)
include s h eq in
private theorem c430 : Cut (present s) (2^676 ||| 2^1582) 0 := pairCut s h eq 676 1582 142613004 (by decide +kernel)
include s h eq in
private theorem c431 : Cut (present s) (2^682 ||| 2^1582) 0 := pairCut s h eq 682 1582 67246604 (by decide +kernel)
include s h eq in
private theorem c432 : Cut (present s) (2^700 ||| 2^1582) 0 := pairCut s h eq 700 1582 67640460 (by decide +kernel)
include s h eq in
private theorem c433 : Cut (present s) (2^721 ||| 2^1582) 0 := pairCut s h eq 721 1582 336468492 (by decide +kernel)
include s h eq in
private theorem c434 : Cut (present s) (2^1559 ||| 2^1654) 0 := pairCut s h eq 1559 1654 167779408 (by decide +kernel)
include s h eq in
private theorem c435 : Cut (present s) (2^1571 ||| 2^1654) 0 := pairCut s h eq 1571 1654 371857962 (by decide +kernel)
include s h eq in
private theorem c436 : Cut (present s) (2^1583 ||| 2^1654) 0 := pairCut s h eq 1583 1654 271454254 (by decide +kernel)
include s h eq in
private theorem c437 : Cut (present s) (2^1654 ||| 2^1655) 0 := pairCut s h eq 1655 1654 2228258 (by decide +kernel)
include s h eq in
private theorem c438 : Cut (present s) (2^1654 ||| 2^1694) 0 := pairCut s h eq 1694 1654 35652128 (by decide +kernel)
include s h eq in
private theorem c439 : Cut (present s) (2^1654 ||| 2^1697) 0 := pairCut s h eq 1697 1654 35652128 (by decide +kernel)
include s h eq in
private theorem c440 : Cut (present s) (2^1654 ||| 2^1760) 0 := pairCut s h eq 1760 1654 100669994 (by decide +kernel)
include s h eq in
private theorem c441 : Cut (present s) (2^1602 ||| 2^1796) 0 := pairCut s h eq 1796 1602 1179666 (by decide +kernel)
include s h eq in
private theorem c442 : Cut (present s) (2^1654 ||| 2^1835) 0 := pairCut s h eq 1835 1654 2228258 (by decide +kernel)
include s h eq in
private theorem c443 : Cut (present s) (2^1559 ||| 2^1602 ||| 2^1747) 0 := manyCut s h eq {1559,1602,1747} {1,2} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c444 : Cut (present s) (2^1583 ||| 2^1602 ||| 2^1747) 0 := manyCut s h eq {1583,1602,1747} {1,2} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c445 : Cut (present s) (2^1602 ||| 2^1655 ||| 2^1747) 0 := manyCut s h eq {1602,1655,1747} {1,2} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c446 : Cut (present s) (2^1602 ||| 2^1694 ||| 2^1747) 0 := manyCut s h eq {1602,1694,1747} {2} {2} 0 (by decide +kernel)
include s h eq in
private theorem c447 : Cut (present s) (2^1602 ||| 2^1747 ||| 2^1760) 0 := manyCut s h eq {1602,1747,1760} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c448 : Cut (present s) (2^1558 ||| 2^1647) 0 := pairCut s h eq 1558 1647 167783512 (by decide +kernel)
include s h eq in
private theorem c449 : Cut (present s) (2^1647 ||| 2^1648) 0 := pairCut s h eq 1648 1647 35652128 (by decide +kernel)
include s h eq in
private theorem c450 : Cut (present s) (2^1647 ||| 2^1654) 0 := pairCut s h eq 1654 1647 35652128 (by decide +kernel)
include s h eq in
private theorem c451 : Cut (present s) (2^1559 ||| 2^1647) 0 := pairCut s h eq 1559 1647 167783512 (by decide +kernel)
include s h eq in
private theorem c452 : Cut (present s) (2^405 ||| 2^1647) 0 := pairCut s h eq 405 1647 201331858 (by decide +kernel)
include s h eq in
private theorem c453 : Cut (present s) (2^495 ||| 2^1647) 0 := pairCut s h eq 495 1647 201333768 (by decide +kernel)
include s h eq in
private theorem c454 : Cut (present s) (2^507 ||| 2^1647) 0 := pairCut s h eq 507 1647 338435112 (by decide +kernel)
include s h eq in
private theorem c455 : Cut (present s) (2^540 ||| 2^1647) 0 := pairCut s h eq 540 1647 201331858 (by decide +kernel)
include s h eq in
private theorem c456 : Cut (present s) (2^543 ||| 2^1647) 0 := pairCut s h eq 543 1647 201331858 (by decide +kernel)
include s h eq in
private theorem c457 : Cut (present s) (2^790 ||| 2^1647) 0 := pairCut s h eq 790 1647 491002408 (by decide +kernel)
include s h eq in
private theorem c458 : Cut (present s) (2^682 ||| 2^1647) 0 := pairCut s h eq 682 1647 474027154 (by decide +kernel)
include s h eq in
private theorem c459 : Cut (present s) (2^721 ||| 2^1647) 0 := pairCut s h eq 721 1647 100668562 (by decide +kernel)
include s h eq in
private theorem c460 : Cut (present s) (2^1647 ||| 2^1649) 0 := pairCut s h eq 1649 1647 35652128 (by decide +kernel)
include s h eq in
private theorem c461 : Cut (present s) (2^1647 ||| 2^1655) 0 := pairCut s h eq 1655 1647 35652128 (by decide +kernel)
include s h eq in
private theorem c462 : Cut (present s) (2^1647 ||| 2^1694) 0 := pairCut s h eq 1694 1647 35652128 (by decide +kernel)
include s h eq in
private theorem c463 : Cut (present s) (2^1647 ||| 2^1697) 0 := pairCut s h eq 1697 1647 35652128 (by decide +kernel)
include s h eq in
private theorem c464 : Cut (present s) (2^1647 ||| 2^1784) 0 := pairCut s h eq 1784 1647 100668434 (by decide +kernel)
include s h eq in
private theorem c465 : Cut (present s) (2^1583 ||| 2^1647 ||| 2^1747) 0 := manyCut s h eq {1583,1647,1747} {2} {2} 0 (by decide +kernel)
include s h eq in
private theorem c466 : Cut (present s) (2^585 ||| 2^1747) 0 := pairCut s h eq 585 1747 138417169 (by decide +kernel)
include s h eq in
private theorem c467 : Cut (present s) (2^802 ||| 2^1747) 0 := pairCut s h eq 802 1747 474224708 (by decide +kernel)
include s h eq in
private theorem c468 : Cut (present s) (2^832 ||| 2^1747) 0 := pairCut s h eq 832 1747 340071441 (by decide +kernel)
include s h eq in
private theorem c469 : Cut (present s) (2^606 ||| 2^1747 ||| 2^1760) 0 := manyCut s h eq {606,1747,1760} {0,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c470 : Cut (present s) (2^880 ||| 2^1760) 0 := pairCut s h eq 880 1760 421795108 (by decide +kernel)
include s h eq in
private theorem c471 : Cut (present s) (2^496 ||| 2^677 ||| 2^1647) 0 := manyCut s h eq {496,677,1647} {1,3,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c472 : Cut (present s) (2^683 ||| 2^1647) 0 := pairCut s h eq 683 1647 474027154 (by decide +kernel)
include s h eq in
private theorem c473 : Cut (present s) (2^496 ||| 2^856) 0 := pairCut s h eq 856 496 67378316 (by decide +kernel)
include s h eq in
private theorem c474 : Cut (present s) (2^605 ||| 2^1032 ||| 2^1760) 0 := manyCut s h eq {605,1032,1760} {3,6} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c475 : Cut (present s) (2^605 ||| 2^803) 0 := pairCut s h eq 803 605 201332002 (by decide +kernel)
include s h eq in
private theorem c476 : Cut (present s) (2^605 ||| 2^857) 0 := pairCut s h eq 857 605 340077645 (by decide +kernel)
include s h eq in
private theorem c477 : Cut (present s) (2^605 ||| 2^941) 0 := pairCut s h eq 941 605 201331762 (by decide +kernel)
include s h eq in
private theorem c478 : Cut (present s) (2^417 ||| 2^605) 0 := pairCut s h eq 417 605 8913032 (by decide +kernel)
include s h eq in
private theorem c479 : Cut (present s) (2^603 ||| 2^605) 0 := pairCut s h eq 603 605 271716402 (by decide +kernel)
include s h eq in
private theorem c480 : Cut (present s) (2^605 ||| 2^609) 0 := pairCut s h eq 609 605 8913032 (by decide +kernel)
include s h eq in
private theorem c481 : Cut (present s) (2^605 ||| 2^648) 0 := pairCut s h eq 648 605 8913032 (by decide +kernel)
include s h eq in
private theorem c482 : Cut (present s) (2^605 ||| 2^681) 0 := pairCut s h eq 681 605 406918194 (by decide +kernel)
include s h eq in
private theorem c483 : Cut (present s) (2^845 ||| 2^855) 0 := pairCut s h eq 855 845 337189905 (by decide +kernel)
include s h eq in
private theorem c484 : Cut (present s) (2^722 ||| 2^857) 0 := pairCut s h eq 857 722 75502860 (by decide +kernel)
include s h eq in
private theorem c485 : Cut (present s) (2^722 ||| 2^892) 0 := pairCut s h eq 892 722 69212306 (by decide +kernel)
include s h eq in
private theorem c486 : Cut (present s) (2^496 ||| 2^916) 0 := pairCut s h eq 916 496 201332876 (by decide +kernel)
include s h eq in
private theorem c487 : Cut (present s) (2^925 ||| 2^1760) 0 := pairCut s h eq 925 1760 421795108 (by decide +kernel)
include s h eq in
private theorem c488 : Cut (present s) (2^496 ||| 2^928 ||| 2^1647) 0 := manyCut s h eq {496,928,1647} {2,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c489 : Cut (present s) (2^940 ||| 2^1747) 0 := pairCut s h eq 940 1747 100668472 (by decide +kernel)
include s h eq in
private theorem c490 : Cut (present s) (2^991 ||| 2^1747) 0 := pairCut s h eq 991 1747 340139076 (by decide +kernel)
include s h eq in
private theorem c491 : Cut (present s) (2^994 ||| 2^1747) 0 := pairCut s h eq 994 1747 71310404 (by decide +kernel)
include s h eq in
private theorem c492 : Cut (present s) (2^1015 ||| 2^1760) 0 := pairCut s h eq 1015 1760 67246632 (by decide +kernel)
include s h eq in
private theorem c493 : Cut (present s) (2^1039 ||| 2^1647) 0 := pairCut s h eq 1039 1647 100668562 (by decide +kernel)
include s h eq in
private theorem c494 : Cut (present s) (2^722 ||| 2^1105) 0 := pairCut s h eq 1105 722 342895623 (by decide +kernel)
include s h eq in
private theorem c495 : Cut (present s) (2^844 ||| 2^855) 0 := pairCut s h eq 855 844 337189905 (by decide +kernel)
include s h eq in
private theorem c496 : Cut (present s) (2^844 ||| 2^845) 0 := pairCut s h eq 845 844 336665601 (by decide +kernel)
include s h eq in
private theorem c497 : Cut (present s) (2^844 ||| 2^857) 0 := pairCut s h eq 857 844 337189905 (by decide +kernel)
include s h eq in
private theorem c498 : Cut (present s) (2^844 ||| 2^941) 0 := pairCut s h eq 941 844 337189905 (by decide +kernel)
include s h eq in
private theorem c499 : Cut (present s) (2^803 ||| 2^844 ||| 2^1032) 0 := manyCut s h eq {803,844,1032} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c500 : Cut (present s) (2^855 ||| 2^1033) 0 := pairCut s h eq 855 1033 340530508 (by decide +kernel)
include s h eq in
private theorem c501 : Cut (present s) (2^1032 ||| 2^1033) 0 := pairCut s h eq 1032 1033 20971840 (by decide +kernel)
include s h eq in
private theorem c502 : Cut (present s) (2^603 ||| 2^1033 ||| 2^1760) 0 := manyCut s h eq {603,1033,1760} {3,6} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c503 : Cut (present s) (2^609 ||| 2^1033 ||| 2^1760) 0 := manyCut s h eq {609,1033,1760} {3,6} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c504 : Cut (present s) (2^636 ||| 2^722) 0 := pairCut s h eq 636 722 9437328 (by decide +kernel)
include s h eq in
private theorem c505 : Cut (present s) (2^648 ||| 2^1033) 0 := pairCut s h eq 648 1033 341322759 (by decide +kernel)
include s h eq in
private theorem c506 : Cut (present s) (2^496 ||| 2^675 ||| 2^722) 0 := manyCut s h eq {496,675,722} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c507 : Cut (present s) (2^496 ||| 2^681 ||| 2^722) 0 := manyCut s h eq {496,681,722} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c508 : Cut (present s) (2^699 ||| 2^1647) 0 := pairCut s h eq 699 1647 338435624 (by decide +kernel)
include s h eq in
private theorem c509 : Cut (present s) (2^720 ||| 2^722) 0 := pairCut s h eq 720 722 9437328 (by decide +kernel)
include s h eq in
private theorem c510 : Cut (present s) (2^417 ||| 2^801 ||| 2^1760) 0 := manyCut s h eq {417,801,1760} {1,3} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c511 : Cut (present s) (2^417 ||| 2^855) 0 := pairCut s h eq 855 417 412751172 (by decide +kernel)
include s h eq in
private theorem c512 : Cut (present s) (2^417 ||| 2^1032) 0 := pairCut s h eq 1032 417 412751172 (by decide +kernel)
include s h eq in
private theorem c513 : Cut (present s) (2^417 ||| 2^803 ||| 2^843) 0 := manyCut s h eq {417,803,843} {2,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c514 : Cut (present s) (2^604 ||| 2^803) 0 := pairCut s h eq 803 604 474027298 (by decide +kernel)
include s h eq in
private theorem c515 : Cut (present s) (2^417 ||| 2^604) 0 := pairCut s h eq 417 604 8913032 (by decide +kernel)
include s h eq in
private theorem c516 : Cut (present s) (2^603 ||| 2^604) 0 := pairCut s h eq 603 604 271716402 (by decide +kernel)
include s h eq in
private theorem c517 : Cut (present s) (2^604 ||| 2^606) 0 := pairCut s h eq 606 604 8913032 (by decide +kernel)
include s h eq in
private theorem c518 : Cut (present s) (2^604 ||| 2^609) 0 := pairCut s h eq 609 604 8913032 (by decide +kernel)
include s h eq in
private theorem c519 : Cut (present s) (2^636 ||| 2^1760) 0 := pairCut s h eq 636 1760 340530324 (by decide +kernel)
include s h eq in
private theorem c520 : Cut (present s) (2^604 ||| 2^648) 0 := pairCut s h eq 648 604 8913032 (by decide +kernel)
include s h eq in
private theorem c521 : Cut (present s) (2^604 ||| 2^681) 0 := pairCut s h eq 681 604 406918194 (by decide +kernel)
include s h eq in
private theorem c522 : Cut (present s) (2^732 ||| 2^1747) 0 := pairCut s h eq 732 1747 4456516 (by decide +kernel)
include s h eq in
private theorem c523 : Cut (present s) (2^720 ||| 2^855) 0 := pairCut s h eq 855 720 470881548 (by decide +kernel)
include s h eq in
private theorem c524 : Cut (present s) (2^720 ||| 2^1032) 0 := pairCut s h eq 1032 720 201337863 (by decide +kernel)
include s h eq in
private theorem c525 : Cut (present s) (2^497 ||| 2^676 ||| 2^1647) 0 := manyCut s h eq {497,676,1647} {1,3,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c526 : Cut (present s) (2^676 ||| 2^855) 0 := pairCut s h eq 855 676 340071692 (by decide +kernel)
include s h eq in
private theorem c527 : Cut (present s) (2^585 ||| 2^676) 0 := pairCut s h eq 585 676 339811393 (by decide +kernel)
include s h eq in
private theorem c528 : Cut (present s) (2^603 ||| 2^676) 0 := pairCut s h eq 603 676 339811393 (by decide +kernel)
include s h eq in
private theorem c529 : Cut (present s) (2^648 ||| 2^722) 0 := pairCut s h eq 648 722 9437328 (by decide +kernel)
include s h eq in
private theorem c530 : Cut (present s) (2^676 ||| 2^681) 0 := pairCut s h eq 681 676 341908545 (by decide +kernel)
include s h eq in
private theorem c531 : Cut (present s) (2^676 ||| 2^699) 0 := pairCut s h eq 699 676 341908545 (by decide +kernel)
include s h eq in
private theorem c532 : Cut (present s) (2^609 ||| 2^801 ||| 2^1760) 0 := manyCut s h eq {609,801,1760} {1,3} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c533 : Cut (present s) (2^609 ||| 2^1032 ||| 2^1760) 0 := manyCut s h eq {609,1032,1760} {3,6} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c534 : Cut (present s) (2^609 ||| 2^803 ||| 2^1760) 0 := manyCut s h eq {609,803,1760} {1,3} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c535 : Cut (present s) (2^604 ||| 2^1763) 0 := pairCut s h eq 604 1763 339811393 (by decide +kernel)
include s h eq in
private theorem c536 : Cut (present s) (2^605 ||| 2^1763) 0 := pairCut s h eq 605 1763 339811393 (by decide +kernel)
include s h eq in
private theorem c537 : Cut (present s) (2^677 ||| 2^1763) 0 := pairCut s h eq 677 1763 339811393 (by decide +kernel)
include s h eq in
private theorem c538 : Cut (present s) (2^603 ||| 2^1763) 0 := pairCut s h eq 603 1763 339811393 (by decide +kernel)
include s h eq in
private theorem c539 : Cut (present s) (2^609 ||| 2^1763) 0 := pairCut s h eq 609 1763 339942465 (by decide +kernel)
include s h eq in
private theorem c540 : Cut (present s) (2^496 ||| 2^925 ||| 2^1647) 0 := manyCut s h eq {496,925,1647} {2,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c541 : Cut (present s) (2^417 ||| 2^801 ||| 2^1763) 0 := manyCut s h eq {417,801,1763} {1,3} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c542 : Cut (present s) (2^417 ||| 2^803 ||| 2^1763) 0 := manyCut s h eq {417,803,1763} {1,3} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c543 : Cut (present s) (2^606 ||| 2^801 ||| 2^1763) 0 := manyCut s h eq {606,801,1763} {1,3} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c544 : Cut (present s) (2^606 ||| 2^1032 ||| 2^1763) 0 := manyCut s h eq {606,1032,1763} {3,6} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c545 : Cut (present s) (2^606 ||| 2^1015) 0 := pairCut s h eq 1015 606 67246220 (by decide +kernel)
include s h eq in
private theorem c546 : Cut (present s) (2^606 ||| 2^1033 ||| 2^1763) 0 := manyCut s h eq {606,1033,1763} {3,6} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c547 : Cut (present s) (2^1558 ||| 2^1653) 0 := pairCut s h eq 1558 1653 167779408 (by decide +kernel)
include s h eq in
private theorem c548 : Cut (present s) (2^1570 ||| 2^1653) 0 := pairCut s h eq 1570 1653 100669994 (by decide +kernel)
include s h eq in
private theorem c549 : Cut (present s) (2^1653 ||| 2^1654) 0 := pairCut s h eq 1654 1653 2228258 (by decide +kernel)
include s h eq in
private theorem c550 : Cut (present s) (2^801 ||| 2^1653) 0 := pairCut s h eq 801 1653 338042146 (by decide +kernel)
include s h eq in
private theorem c551 : Cut (present s) (2^831 ||| 2^1653) 0 := pairCut s h eq 831 1653 340072490 (by decide +kernel)
include s h eq in
private theorem c552 : Cut (present s) (2^843 ||| 2^1653) 0 := pairCut s h eq 843 1653 151001634 (by decide +kernel)
include s h eq in
private theorem c553 : Cut (present s) (2^855 ||| 2^1653) 0 := pairCut s h eq 855 1653 67377698 (by decide +kernel)
include s h eq in
private theorem c554 : Cut (present s) (2^915 ||| 2^1653) 0 := pairCut s h eq 915 1653 336796962 (by decide +kernel)
include s h eq in
private theorem c555 : Cut (present s) (2^939 ||| 2^1653) 0 := pairCut s h eq 939 1653 69213474 (by decide +kernel)
include s h eq in
private theorem c556 : Cut (present s) (2^1032 ||| 2^1653) 0 := pairCut s h eq 1032 1653 338041378 (by decide +kernel)
include s h eq in
private theorem c557 : Cut (present s) (2^1582) 0 := propagate (add 532 (c25 s h eq) (add 679 (c46 s h eq) (add 685 (c49 s h eq) (add 688 (c52 s h eq) (add 697 (c55 s h eq) (add 1468 (c127 s h eq) (add 592 (c32 s h eq) (add 1492 (c128 s h eq) (add 724 (c62 s h eq) (add 628 (c39 s h eq) (add 490 (c14 s h eq) (add 508 (c18 s h eq) (add 496 (c427 s h eq) (add 586 (c428 s h eq) (add 604 (c429 s h eq) (add 676 (c430 s h eq) (add 682 (c431 s h eq) (add 700 (c432 s h eq) (add 721 (c433 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c558 : Cut (present s) (2^1835) 0 := propagate (add 1576 (c130 s h eq) (add 1579 (c133 s h eq) (add 2350 (c196 s h eq) (add 1594 (c136 s h eq) (add 1600 (c139 s h eq) (add 1603 (c141 s h eq) (add 1606 (c144 s h eq) (add 2374 (c197 s h eq) (add 1738 (c169 s h eq) (add 1744 (c172 s h eq) (add 1582 (c557 s h eq) (add 1750 (c177 s h eq) (add 1642 (c151 s h eq) (add 1651 (c154 s h eq) (add 1747 (c227 s h eq) (add 1648 (c245 s h eq) (add 1558 (c290 s h eq) (add 1570 (c303 s h eq) (add 1654 (c442 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c559 : Cut (present s) (2^1796) 0 := propagate (add 1576 (c130 s h eq) (add 1579 (c133 s h eq) (add 2350 (c196 s h eq) (add 1594 (c136 s h eq) (add 1600 (c139 s h eq) (add 1603 (c141 s h eq) (add 1606 (c144 s h eq) (add 2374 (c197 s h eq) (add 1738 (c169 s h eq) (add 1744 (c172 s h eq) (add 1582 (c557 s h eq) (add 1750 (c177 s h eq) (add 1642 (c151 s h eq) (add 1651 (c154 s h eq) (add 1575 (c129 s h eq) (add 1578 (c132 s h eq) (add 1593 (c135 s h eq) (add 1599 (c138 s h eq) (add 1605 (c143 s h eq) (add 1737 (c168 s h eq) (add 1743 (c171 s h eq) (add 1746 (c174 s h eq) (add 2133 (c193 s h eq) (add 1749 (c176 s h eq) (add 1641 (c150 s h eq) (add 2037 (c192 s h eq) (add 1650 (c153 s h eq) (add 1747 (c226 s h eq) (add 1648 (c244 s h eq) (add 1558 (c289 s h eq) (add 1570 (c302 s h eq) (add 1602 (c441 s h eq) (add 1654 (c7 s h) (add 1557 (c203 s h eq) (add 1569 (c230 s h eq) (add 1581 (c249 s h eq) (add 1647 (c450 s h eq) (add 1653 (c549 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c560 : Cut (present s) (2^1654 ||| 2^1784) 0 := propagate (add 1575 (c129 s h eq) (add 1578 (c132 s h eq) (add 1593 (c135 s h eq) (add 1599 (c138 s h eq) (add 1605 (c143 s h eq) (add 1737 (c168 s h eq) (add 1743 (c171 s h eq) (add 1746 (c174 s h eq) (add 2133 (c193 s h eq) (add 1749 (c176 s h eq) (add 1641 (c150 s h eq) (add 2037 (c192 s h eq) (add 1650 (c153 s h eq) (add 1647 (c464 s h eq) (add 1602 (c287 s h eq) (add 1581 (c260 s h eq) (add 1557 (c203 s h eq) (add 1569 (c230 s h eq) (add 1653 (c549 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c561 : Cut (present s) (2^1557 ||| 2^1784) 0 := propagate (add 1576 (c130 s h eq) (add 1579 (c133 s h eq) (add 2350 (c196 s h eq) (add 1594 (c136 s h eq) (add 1600 (c139 s h eq) (add 1603 (c141 s h eq) (add 1606 (c144 s h eq) (add 2374 (c197 s h eq) (add 1738 (c169 s h eq) (add 1744 (c172 s h eq) (add 1582 (c557 s h eq) (add 1750 (c177 s h eq) (add 1642 (c151 s h eq) (add 1651 (c154 s h eq) (add 1654 (c560 s h eq) (add 1648 (c242 s h eq) (add 1747 (c224 s h eq) (add 1558 (c200 s h eq) (add 1570 (c201 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c562 : Cut (present s) (2^1569 ||| 2^1784) 0 := propagate (add 1576 (c130 s h eq) (add 1579 (c133 s h eq) (add 2350 (c196 s h eq) (add 1594 (c136 s h eq) (add 1600 (c139 s h eq) (add 1603 (c141 s h eq) (add 1606 (c144 s h eq) (add 2374 (c197 s h eq) (add 1738 (c169 s h eq) (add 1744 (c172 s h eq) (add 1582 (c557 s h eq) (add 1750 (c177 s h eq) (add 1642 (c151 s h eq) (add 1651 (c154 s h eq) (add 1654 (c560 s h eq) (add 1648 (c242 s h eq) (add 1747 (c224 s h eq) (add 1558 (c228 s h eq) (add 1570 (c229 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c563 : Cut (present s) (2^1784) 0 := propagate (add 1575 (c129 s h eq) (add 1578 (c132 s h eq) (add 1593 (c135 s h eq) (add 1599 (c138 s h eq) (add 1605 (c143 s h eq) (add 1737 (c168 s h eq) (add 1743 (c171 s h eq) (add 1746 (c174 s h eq) (add 2133 (c193 s h eq) (add 1749 (c176 s h eq) (add 1641 (c150 s h eq) (add 2037 (c192 s h eq) (add 1650 (c153 s h eq) (add 1576 (c130 s h eq) (add 1579 (c133 s h eq) (add 2350 (c196 s h eq) (add 1594 (c136 s h eq) (add 1600 (c139 s h eq) (add 1603 (c141 s h eq) (add 1606 (c144 s h eq) (add 2374 (c197 s h eq) (add 1738 (c169 s h eq) (add 1744 (c172 s h eq) (add 1582 (c557 s h eq) (add 1750 (c177 s h eq) (add 1642 (c151 s h eq) (add 1651 (c154 s h eq) (add 1747 (c224 s h eq) (add 1648 (c242 s h eq) (add 1581 (c260 s h eq) (add 1602 (c287 s h eq) (add 1647 (c464 s h eq) (add 1654 (c560 s h eq) (add 1557 (c561 s h eq) (add 1569 (c562 s h eq) (add 1653 (c6 s h) (add 1558 (c547 s h eq) (add 1570 (c548 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c564 : Cut (present s) (2^1653) 0 := propagate (add 1419 (c126 s h eq) (add 1035 (c115 s h eq) (add 807 (c67 s h eq) (add 936 (c95 s h eq) (add 1323 (c125 s h eq) (add 825 (c72 s h eq) (add 1011 (c109 s h eq) (add 846 (c77 s h eq) (add 849 (c80 s h eq) (add 852 (c83 s h eq) (add 987 (c104 s h eq) (add 891 (c87 s h eq) (add 801 (c550 s h eq) (add 831 (c551 s h eq) (add 843 (c552 s h eq) (add 855 (c553 s h eq) (add 915 (c554 s h eq) (add 939 (c555 s h eq) (add 1032 (c556 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c565 : Cut (present s) (2^1557) (2^1790 ||| 2^1654) := propagate (add 1576 (c130 s h eq) (add 1579 (c133 s h eq) (add 2350 (c196 s h eq) (add 1594 (c136 s h eq) (add 1600 (c139 s h eq) (add 1603 (c141 s h eq) (add 1606 (c144 s h eq) (add 2374 (c197 s h eq) (add 1738 (c169 s h eq) (add 1744 (c172 s h eq) (add 1582 (c557 s h eq) (add 1750 (c177 s h eq) (add 1642 (c151 s h eq) (add 1651 (c154 s h eq) (add 1664 (c157 s h eq) (add 1793 (c186 s h eq) (add 1667 (c158 s h eq) (add 1670 (c159 s h eq) (add 1799 (c187 s h eq) (add 1673 (c160 s h eq) (add 1676 (c161 s h eq) (add 1679 (c162 s h eq) (add 1685 (c163 s h eq) (add 1688 (c164 s h eq) (add 1691 (c165 s h eq) (add 1700 (c166 s h eq) (add 1829 (c188 s h eq) (add 1703 (c167 s h eq) (add 1832 (c189 s h eq) (add 1577 (c131 s h eq) (add 2219 (c194 s h eq) (add 1835 (c558 s h eq) (add 1580 (c134 s h eq) (add 1838 (c190 s h eq) (add 2225 (c195 s h eq) (add 1841 (c191 s h eq) (add 1595 (c137 s h eq) (add 1601 (c140 s h eq) (add 1604 (c142 s h eq) (add 1607 (c145 s h eq) (add 1739 (c170 s h eq) (add 1613 (c146 s h eq) (add 1616 (c147 s h eq) (add 1745 (c173 s h eq) (add 2387 (c198 s h eq) (add 1619 (c148 s h eq) (add 1748 (c175 s h eq) (add 1622 (c149 s h eq) (add 1751 (c178 s h eq) (add 2393 (c199 s h eq) (add 1757 (c179 s h eq) (add 1784 (c563 s h eq) (add 1766 (c180 s h eq) (add 1769 (c181 s h eq) (add 1643 (c152 s h eq) (add 1772 (c182 s h eq) (add 1775 (c183 s h eq) (add 1796 (c559 s h eq) (add 1652 (c155 s h eq) (add 1781 (c184 s h eq) (add 1787 (c185 s h eq) (add 1661 (c156 s h eq) (add 1558 (c200 s h eq) (add 1570 (c201 s h eq) (add 1648 (c202 s h eq) (add 1559 (c204 s h eq) (add 1571 (c205 s h eq) (add 1583 (c206 s h eq) (add 1625 (c207 s h eq) (add 1649 (c208 s h eq) (add 1655 (c209 s h eq) (add 1747 (c7 s h) (add 1694 (c220 s h eq) (add 1697 (c221 s h eq) (add 1760 (c222 s h eq) (add 1763 (c223 s h eq) (add 0 (c8 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c566 : Cut (present s) (2^1569) (2^1790 ||| 2^1654) := propagate (add 1576 (c130 s h eq) (add 1579 (c133 s h eq) (add 2350 (c196 s h eq) (add 1594 (c136 s h eq) (add 1600 (c139 s h eq) (add 1603 (c141 s h eq) (add 1606 (c144 s h eq) (add 2374 (c197 s h eq) (add 1738 (c169 s h eq) (add 1744 (c172 s h eq) (add 1582 (c557 s h eq) (add 1750 (c177 s h eq) (add 1642 (c151 s h eq) (add 1651 (c154 s h eq) (add 1664 (c157 s h eq) (add 1793 (c186 s h eq) (add 1667 (c158 s h eq) (add 1670 (c159 s h eq) (add 1799 (c187 s h eq) (add 1673 (c160 s h eq) (add 1676 (c161 s h eq) (add 1679 (c162 s h eq) (add 1685 (c163 s h eq) (add 1688 (c164 s h eq) (add 1691 (c165 s h eq) (add 1700 (c166 s h eq) (add 1829 (c188 s h eq) (add 1703 (c167 s h eq) (add 1832 (c189 s h eq) (add 1577 (c131 s h eq) (add 2219 (c194 s h eq) (add 1835 (c558 s h eq) (add 1580 (c134 s h eq) (add 1838 (c190 s h eq) (add 2225 (c195 s h eq) (add 1841 (c191 s h eq) (add 1595 (c137 s h eq) (add 1601 (c140 s h eq) (add 1604 (c142 s h eq) (add 1607 (c145 s h eq) (add 1739 (c170 s h eq) (add 1613 (c146 s h eq) (add 1616 (c147 s h eq) (add 1745 (c173 s h eq) (add 2387 (c198 s h eq) (add 1619 (c148 s h eq) (add 1748 (c175 s h eq) (add 1622 (c149 s h eq) (add 1751 (c178 s h eq) (add 2393 (c199 s h eq) (add 1757 (c179 s h eq) (add 1784 (c563 s h eq) (add 1766 (c180 s h eq) (add 1769 (c181 s h eq) (add 1643 (c152 s h eq) (add 1772 (c182 s h eq) (add 1775 (c183 s h eq) (add 1796 (c559 s h eq) (add 1652 (c155 s h eq) (add 1781 (c184 s h eq) (add 1787 (c185 s h eq) (add 1661 (c156 s h eq) (add 1558 (c228 s h eq) (add 1570 (c229 s h eq) (add 1747 (c231 s h eq) (add 1559 (c232 s h eq) (add 1571 (c233 s h eq) (add 1583 (c234 s h eq) (add 1625 (c235 s h eq) (add 1760 (c240 s h eq) (add 1763 (c241 s h eq) (add 1648 (c7 s h) (add 1649 (c236 s h eq) (add 1655 (c237 s h eq) (add 1694 (c238 s h eq) (add 1697 (c239 s h eq) (add 0 (c8 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c567 : Cut (present s) (2^1581) (2^1790) := propagate (add 1664 (c157 s h eq) (add 1793 (c186 s h eq) (add 1667 (c158 s h eq) (add 1670 (c159 s h eq) (add 1799 (c187 s h eq) (add 1673 (c160 s h eq) (add 1676 (c161 s h eq) (add 1679 (c162 s h eq) (add 1685 (c163 s h eq) (add 1688 (c164 s h eq) (add 1691 (c165 s h eq) (add 1700 (c166 s h eq) (add 1829 (c188 s h eq) (add 1703 (c167 s h eq) (add 1832 (c189 s h eq) (add 1577 (c131 s h eq) (add 2219 (c194 s h eq) (add 1835 (c558 s h eq) (add 1580 (c134 s h eq) (add 1838 (c190 s h eq) (add 2225 (c195 s h eq) (add 1841 (c191 s h eq) (add 1595 (c137 s h eq) (add 1601 (c140 s h eq) (add 1604 (c142 s h eq) (add 1607 (c145 s h eq) (add 1739 (c170 s h eq) (add 1613 (c146 s h eq) (add 1616 (c147 s h eq) (add 1745 (c173 s h eq) (add 2387 (c198 s h eq) (add 1619 (c148 s h eq) (add 1748 (c175 s h eq) (add 1622 (c149 s h eq) (add 1751 (c178 s h eq) (add 2393 (c199 s h eq) (add 1757 (c179 s h eq) (add 1784 (c563 s h eq) (add 1766 (c180 s h eq) (add 1769 (c181 s h eq) (add 1643 (c152 s h eq) (add 1772 (c182 s h eq) (add 1775 (c183 s h eq) (add 1796 (c559 s h eq) (add 1652 (c155 s h eq) (add 1781 (c184 s h eq) (add 1787 (c185 s h eq) (add 1661 (c156 s h eq) (add 1559 (c250 s h eq) (add 1571 (c251 s h eq) (add 1583 (c252 s h eq) (add 1625 (c253 s h eq) (add 1649 (c254 s h eq) (add 1655 (c255 s h eq) (add 1694 (c256 s h eq) (add 1697 (c257 s h eq) (add 1760 (c258 s h eq) (add 1763 (c259 s h eq) (add 0 (c8 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c568 : Cut (present s) (2^1559 ||| 2^1602) (2^1654) := propagate (add 1576 (c130 s h eq) (add 1579 (c133 s h eq) (add 2350 (c196 s h eq) (add 1594 (c136 s h eq) (add 1600 (c139 s h eq) (add 1603 (c141 s h eq) (add 1606 (c144 s h eq) (add 2374 (c197 s h eq) (add 1738 (c169 s h eq) (add 1744 (c172 s h eq) (add 1582 (c557 s h eq) (add 1750 (c177 s h eq) (add 1642 (c151 s h eq) (add 1651 (c154 s h eq) (add 1648 (c263 s h eq) (add 1558 (c279 s h eq) (add 1570 (c294 s h eq) (add 1747 (c443 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c569 : Cut (present s) (2^1571) (2^1654 ||| 2^1648) := propagate (add 1576 (c130 s h eq) (add 1579 (c133 s h eq) (add 2350 (c196 s h eq) (add 1594 (c136 s h eq) (add 1600 (c139 s h eq) (add 1603 (c141 s h eq) (add 1606 (c144 s h eq) (add 2374 (c197 s h eq) (add 1738 (c169 s h eq) (add 1744 (c172 s h eq) (add 1582 (c557 s h eq) (add 1750 (c177 s h eq) (add 1642 (c151 s h eq) (add 1651 (c154 s h eq) (add 1747 (c218 s h eq) (add 1558 (c280 s h eq) (add 1570 (c295 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c570 : Cut (present s) (2^1583 ||| 2^1602) (2^1654) := propagate (add 1576 (c130 s h eq) (add 1579 (c133 s h eq) (add 2350 (c196 s h eq) (add 1594 (c136 s h eq) (add 1600 (c139 s h eq) (add 1603 (c141 s h eq) (add 1606 (c144 s h eq) (add 2374 (c197 s h eq) (add 1738 (c169 s h eq) (add 1744 (c172 s h eq) (add 1582 (c557 s h eq) (add 1750 (c177 s h eq) (add 1642 (c151 s h eq) (add 1651 (c154 s h eq) (add 1648 (c263 s h eq) (add 1558 (c281 s h eq) (add 1570 (c296 s h eq) (add 1747 (c444 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c571 : Cut (present s) (2^1602 ||| 2^1655) (2^1654) := propagate (add 1576 (c130 s h eq) (add 1579 (c133 s h eq) (add 2350 (c196 s h eq) (add 1594 (c136 s h eq) (add 1600 (c139 s h eq) (add 1603 (c141 s h eq) (add 1606 (c144 s h eq) (add 2374 (c197 s h eq) (add 1738 (c169 s h eq) (add 1744 (c172 s h eq) (add 1582 (c557 s h eq) (add 1750 (c177 s h eq) (add 1642 (c151 s h eq) (add 1651 (c154 s h eq) (add 1648 (c263 s h eq) (add 1558 (c282 s h eq) (add 1570 (c298 s h eq) (add 1747 (c445 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c572 : Cut (present s) (2^801 ||| 2^1570 ||| 2^1602) (2^1034 ||| 2^917) := propagate (add 1037 (c117 s h eq) (add 809 (c69 s h eq) (add 938 (c97 s h eq) (add 827 (c74 s h eq) (add 2393 (c199 s h eq) (add 848 (c79 s h eq) (add 2387 (c198 s h eq) (add 851 (c82 s h eq) (add 854 (c85 s h eq) (add 1013 (c111 s h eq) (add 989 (c106 s h eq) (add 893 (c88 s h eq) (add 857 (c293 s h eq) (add 941 (c270 s h eq) (add 833 (c269 s h eq) (add 803 (c311 s h eq) (add 845 (c312 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c573 : Cut (present s) (2^1105 ||| 2^1570 ||| 2^1602) (2^917) := propagate (add 1419 (c126 s h eq) (add 1035 (c115 s h eq) (add 807 (c67 s h eq) (add 936 (c95 s h eq) (add 1323 (c125 s h eq) (add 825 (c72 s h eq) (add 1011 (c109 s h eq) (add 846 (c77 s h eq) (add 849 (c80 s h eq) (add 852 (c83 s h eq) (add 987 (c104 s h eq) (add 891 (c87 s h eq) (add 1037 (c117 s h eq) (add 809 (c69 s h eq) (add 938 (c97 s h eq) (add 827 (c74 s h eq) (add 2393 (c199 s h eq) (add 848 (c79 s h eq) (add 2387 (c198 s h eq) (add 851 (c82 s h eq) (add 854 (c85 s h eq) (add 1013 (c111 s h eq) (add 989 (c106 s h eq) (add 893 (c88 s h eq) (add 915 (c408 s h eq) (add 1034 (c387 s h eq) (add 857 (c293 s h eq) (add 1032 (c292 s h eq) (add 855 (c291 s h eq) (add 941 (c270 s h eq) (add 833 (c269 s h eq) (add 939 (c268 s h eq) (add 831 (c267 s h eq) (add 801 (c572 s h eq) (add 843 (c3 s h) (add 845 (c378 s h eq) (add 803 (c377 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c574 : Cut (present s) (2^1105 ||| 2^1602 ||| 2^1694) 0 := propagate (add 1651 (c154 s h eq) (add 1642 (c151 s h eq) (add 1750 (c177 s h eq) (add 1582 (c557 s h eq) (add 1744 (c172 s h eq) (add 1738 (c169 s h eq) (add 2374 (c197 s h eq) (add 1606 (c144 s h eq) (add 1603 (c141 s h eq) (add 1600 (c139 s h eq) (add 1594 (c136 s h eq) (add 2350 (c196 s h eq) (add 1579 (c133 s h eq) (add 1576 (c130 s h eq) (add 1035 (c115 s h eq) (add 807 (c67 s h eq) (add 936 (c95 s h eq) (add 825 (c72 s h eq) (add 1011 (c109 s h eq) (add 846 (c77 s h eq) (add 849 (c80 s h eq) (add 852 (c83 s h eq) (add 987 (c104 s h eq) (add 891 (c87 s h eq) (add 513 (c21 s h eq) (add 516 (c22 s h eq) (add 519 (c23 s h eq) (add 1419 (c126 s h eq) (add 651 (c44 s h eq) (add 531 (c24 s h eq) (add 534 (c27 s h eq) (add 537 (c28 s h eq) (add 678 (c45 s h eq) (add 423 (c9 s h eq) (add 552 (c29 s h eq) (add 1323 (c125 s h eq) (add 555 (c30 s h eq) (add 684 (c48 s h eq) (add 687 (c51 s h eq) (add 696 (c54 s h eq) (add 441 (c10 s h eq) (add 702 (c57 s h eq) (add 447 (c11 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 711 (c60 s h eq) (add 459 (c12 s h eq) (add 591 (c31 s h eq) (add 594 (c34 s h eq) (add 723 (c61 s h eq) (add 2133 (c193 s h eq) (add 597 (c35 s h eq) (add 726 (c64 s h eq) (add 729 (c65 s h eq) (add 735 (c66 s h eq) (add 612 (c36 s h eq) (add 615 (c37 s h eq) (add 489 (c13 s h eq) (add 498 (c16 s h eq) (add 627 (c38 s h eq) (add 2037 (c192 s h eq) (add 501 (c17 s h eq) (add 630 (c41 s h eq) (add 633 (c42 s h eq) (add 639 (c43 s h eq) (add 510 (c20 s h eq) (add 533 (c26 s h eq) (add 680 (c47 s h eq) (add 2219 (c194 s h eq) (add 686 (c50 s h eq) (add 2225 (c195 s h eq) (add 689 (c53 s h eq) (add 698 (c56 s h eq) (add 593 (c33 s h eq) (add 725 (c63 s h eq) (add 629 (c40 s h eq) (add 491 (c15 s h eq) (add 509 (c19 s h eq) (add 1558 (c283 s h eq) (add 1654 (c438 s h eq) (add 1648 (c263 s h eq) (add 1747 (c446 s h eq) (add 1570 (c7 s h) (add 732 (c344 s h eq) (add 1032 (c292 s h eq) (add 855 (c291 s h eq) (add 636 (c315 s h eq) (add 606 (c308 s h eq) (add 417 (c307 s h eq) (add 699 (c343 s h eq) (add 585 (c277 s h eq) (add 543 (c276 s h eq) (add 540 (c275 s h eq) (add 495 (c274 s h eq) (add 405 (c273 s h eq) (add 939 (c268 s h eq) (add 831 (c267 s h eq) (add 587 (c266 s h eq) (add 720 (c364 s h eq) (add 915 (c408 s h eq) (add 722 (c494 s h eq) (add 917 (c573 s h eq) (add 497 (c320 s h eq) (add 605 (c321 s h eq) (add 603 (c326 s h eq) (add 843 (c380 s h eq) (add 801 (c3 s h) (add 683 (c322 s h eq) (add 507 (c325 s h eq) (add 609 (c314 s h eq) (add 701 (c323 s h eq) (add 648 (c327 s h eq) (add 681 (c342 s h eq) (add 675 (c0 s h) (add 677 (c2 s h) (add 0 (c352 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c575 : Cut (present s) (2^917 ||| 2^1602) (2^497) := propagate (add 533 (c26 s h eq) (add 680 (c47 s h eq) (add 2219 (c194 s h eq) (add 686 (c50 s h eq) (add 2225 (c195 s h eq) (add 689 (c53 s h eq) (add 698 (c56 s h eq) (add 593 (c33 s h eq) (add 725 (c63 s h eq) (add 629 (c40 s h eq) (add 491 (c15 s h eq) (add 509 (c19 s h eq) (add 532 (c25 s h eq) (add 679 (c46 s h eq) (add 685 (c49 s h eq) (add 688 (c52 s h eq) (add 697 (c55 s h eq) (add 1468 (c127 s h eq) (add 592 (c32 s h eq) (add 1492 (c128 s h eq) (add 724 (c62 s h eq) (add 628 (c39 s h eq) (add 490 (c14 s h eq) (add 508 (c18 s h eq) (add 587 (c266 s h eq) (add 700 (c265 s h eq) (add 586 (c264 s h eq) (add 496 (c317 s h eq) (add 604 (c318 s h eq) (add 605 (c321 s h eq) (add 683 (c322 s h eq) (add 701 (c323 s h eq) (add 722 (c324 s h eq) (add 677 (c2 s h) (add 676 (c333 s h eq) (add 682 (c334 s h eq) (add 721 (c335 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c576 : Cut (present s) (2^496 ||| 2^1570 ||| 2^1602 ||| 2^1694) (2^1105 ||| 2^1033 ||| 2^1015 ||| 2^991 ||| 2^844) := propagate (add 1024 (c114 s h eq) (add 898 (c90 s h eq) (add 901 (c91 s h eq) (add 904 (c92 s h eq) (add 1036 (c116 s h eq) (add 1042 (c118 s h eq) (add 1045 (c119 s h eq) (add 919 (c93 s h eq) (add 1048 (c120 s h eq) (add 922 (c94 s h eq) (add 1060 (c121 s h eq) (add 808 (c68 s h eq) (add 937 (c96 s h eq) (add 811 (c70 s h eq) (add 2350 (c196 s h eq) (add 814 (c71 s h eq) (add 943 (c98 s h eq) (add 946 (c99 s h eq) (add 949 (c100 s h eq) (add 952 (c101 s h eq) (add 1081 (c122 s h eq) (add 826 (c73 s h eq) (add 1468 (c127 s h eq) (add 1084 (c123 s h eq) (add 835 (c75 s h eq) (add 2374 (c197 s h eq) (add 838 (c76 s h eq) (add 970 (c102 s h eq) (add 847 (c78 s h eq) (add 976 (c103 s h eq) (add 850 (c81 s h eq) (add 1492 (c128 s h eq) (add 1108 (c124 s h eq) (add 853 (c84 s h eq) (add 988 (c105 s h eq) (add 997 (c107 s h eq) (add 1000 (c108 s h eq) (add 874 (c86 s h eq) (add 1012 (c110 s h eq) (add 1021 (c113 s h eq) (add 1018 (c112 s h eq) (add 895 (c89 s h eq) (add 916 (c486 s h eq) (add 856 (c473 s h eq) (add 994 (c405 s h eq) (add 940 (c360 s h eq) (add 892 (c347 s h eq) (add 802 (c305 s h eq) (add 790 (c304 s h eq) (add 1039 (c407 s h eq) (add 832 (c278 s h eq) (add 925 (c386 s h eq) (add 880 (c365 s h eq) (add 928 (c389 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c577 : Cut (present s) (2^496 ||| 2^801 ||| 2^1570 ||| 2^1602) (2^1105 ||| 2^917) := propagate (add 1664 (c157 s h eq) (add 1793 (c186 s h eq) (add 1667 (c158 s h eq) (add 1670 (c159 s h eq) (add 1799 (c187 s h eq) (add 1673 (c160 s h eq) (add 1676 (c161 s h eq) (add 1679 (c162 s h eq) (add 1685 (c163 s h eq) (add 1688 (c164 s h eq) (add 1691 (c165 s h eq) (add 1700 (c166 s h eq) (add 1829 (c188 s h eq) (add 1703 (c167 s h eq) (add 1832 (c189 s h eq) (add 1577 (c131 s h eq) (add 2219 (c194 s h eq) (add 1835 (c558 s h eq) (add 1580 (c134 s h eq) (add 1838 (c190 s h eq) (add 2225 (c195 s h eq) (add 1841 (c191 s h eq) (add 1595 (c137 s h eq) (add 1601 (c140 s h eq) (add 1604 (c142 s h eq) (add 1607 (c145 s h eq) (add 1739 (c170 s h eq) (add 1613 (c146 s h eq) (add 1616 (c147 s h eq) (add 1745 (c173 s h eq) (add 2387 (c198 s h eq) (add 1619 (c148 s h eq) (add 1748 (c175 s h eq) (add 1622 (c149 s h eq) (add 1751 (c178 s h eq) (add 2393 (c199 s h eq) (add 1757 (c179 s h eq) (add 1784 (c563 s h eq) (add 1766 (c180 s h eq) (add 1769 (c181 s h eq) (add 1643 (c152 s h eq) (add 1772 (c182 s h eq) (add 1775 (c183 s h eq) (add 1796 (c559 s h eq) (add 1652 (c155 s h eq) (add 1781 (c184 s h eq) (add 1787 (c185 s h eq) (add 1661 (c156 s h eq) (add 1024 (c114 s h eq) (add 898 (c90 s h eq) (add 901 (c91 s h eq) (add 904 (c92 s h eq) (add 1036 (c116 s h eq) (add 1042 (c118 s h eq) (add 1045 (c119 s h eq) (add 919 (c93 s h eq) (add 1048 (c120 s h eq) (add 922 (c94 s h eq) (add 1060 (c121 s h eq) (add 808 (c68 s h eq) (add 937 (c96 s h eq) (add 811 (c70 s h eq) (add 2350 (c196 s h eq) (add 814 (c71 s h eq) (add 943 (c98 s h eq) (add 946 (c99 s h eq) (add 949 (c100 s h eq) (add 952 (c101 s h eq) (add 1081 (c122 s h eq) (add 826 (c73 s h eq) (add 1468 (c127 s h eq) (add 1084 (c123 s h eq) (add 835 (c75 s h eq) (add 2374 (c197 s h eq) (add 838 (c76 s h eq) (add 970 (c102 s h eq) (add 847 (c78 s h eq) (add 976 (c103 s h eq) (add 850 (c81 s h eq) (add 1492 (c128 s h eq) (add 1108 (c124 s h eq) (add 853 (c84 s h eq) (add 988 (c105 s h eq) (add 997 (c107 s h eq) (add 1000 (c108 s h eq) (add 874 (c86 s h eq) (add 1012 (c110 s h eq) (add 1021 (c113 s h eq) (add 1018 (c112 s h eq) (add 895 (c89 s h eq) (add 916 (c486 s h eq) (add 856 (c473 s h eq) (add 1655 (c298 s h eq) (add 994 (c405 s h eq) (add 940 (c360 s h eq) (add 892 (c347 s h eq) (add 802 (c305 s h eq) (add 790 (c304 s h eq) (add 1760 (c299 s h eq) (add 1583 (c296 s h eq) (add 1571 (c295 s h eq) (add 1559 (c294 s h eq) (add 1039 (c407 s h eq) (add 1790 (c288 s h eq) (add 1763 (c286 s h eq) (add 832 (c278 s h eq) (add 1649 (c272 s h eq) (add 1625 (c271 s h eq) (add 844 (c316 s h eq) (add 1015 (c331 s h eq) (add 1034 (c572 s h eq) (add 991 (c361 s h eq) (add 1033 (c363 s h eq) (add 1694 (c576 s h eq) (add 1697 (c8 s h) (add 928 (c418 s h eq) (add 880 (c419 s h eq) (add 925 (c420 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c578 : Cut (present s) (2^496 ||| 2^1570 ||| 2^1602) (2^1105 ||| 2^917) := propagate (add 1419 (c126 s h eq) (add 1035 (c115 s h eq) (add 807 (c67 s h eq) (add 936 (c95 s h eq) (add 1323 (c125 s h eq) (add 825 (c72 s h eq) (add 1011 (c109 s h eq) (add 846 (c77 s h eq) (add 849 (c80 s h eq) (add 852 (c83 s h eq) (add 987 (c104 s h eq) (add 891 (c87 s h eq) (add 1037 (c117 s h eq) (add 809 (c69 s h eq) (add 938 (c97 s h eq) (add 827 (c74 s h eq) (add 848 (c79 s h eq) (add 851 (c82 s h eq) (add 854 (c85 s h eq) (add 1013 (c111 s h eq) (add 989 (c106 s h eq) (add 893 (c88 s h eq) (add 1664 (c157 s h eq) (add 1793 (c186 s h eq) (add 1667 (c158 s h eq) (add 1670 (c159 s h eq) (add 1799 (c187 s h eq) (add 1673 (c160 s h eq) (add 1676 (c161 s h eq) (add 1679 (c162 s h eq) (add 1685 (c163 s h eq) (add 1688 (c164 s h eq) (add 1691 (c165 s h eq) (add 1700 (c166 s h eq) (add 1829 (c188 s h eq) (add 1703 (c167 s h eq) (add 1832 (c189 s h eq) (add 1577 (c131 s h eq) (add 2219 (c194 s h eq) (add 1835 (c558 s h eq) (add 1580 (c134 s h eq) (add 1838 (c190 s h eq) (add 2225 (c195 s h eq) (add 1841 (c191 s h eq) (add 1595 (c137 s h eq) (add 1601 (c140 s h eq) (add 1604 (c142 s h eq) (add 1607 (c145 s h eq) (add 1739 (c170 s h eq) (add 1613 (c146 s h eq) (add 1616 (c147 s h eq) (add 1745 (c173 s h eq) (add 2387 (c198 s h eq) (add 1619 (c148 s h eq) (add 1748 (c175 s h eq) (add 1622 (c149 s h eq) (add 1751 (c178 s h eq) (add 2393 (c199 s h eq) (add 1757 (c179 s h eq) (add 1784 (c563 s h eq) (add 1766 (c180 s h eq) (add 1769 (c181 s h eq) (add 1643 (c152 s h eq) (add 1772 (c182 s h eq) (add 1775 (c183 s h eq) (add 1796 (c559 s h eq) (add 1652 (c155 s h eq) (add 1781 (c184 s h eq) (add 1787 (c185 s h eq) (add 1661 (c156 s h eq) (add 1024 (c114 s h eq) (add 898 (c90 s h eq) (add 901 (c91 s h eq) (add 904 (c92 s h eq) (add 1036 (c116 s h eq) (add 1042 (c118 s h eq) (add 1045 (c119 s h eq) (add 919 (c93 s h eq) (add 1048 (c120 s h eq) (add 922 (c94 s h eq) (add 1060 (c121 s h eq) (add 808 (c68 s h eq) (add 937 (c96 s h eq) (add 811 (c70 s h eq) (add 2350 (c196 s h eq) (add 814 (c71 s h eq) (add 943 (c98 s h eq) (add 946 (c99 s h eq) (add 949 (c100 s h eq) (add 952 (c101 s h eq) (add 1081 (c122 s h eq) (add 826 (c73 s h eq) (add 1468 (c127 s h eq) (add 1084 (c123 s h eq) (add 835 (c75 s h eq) (add 2374 (c197 s h eq) (add 838 (c76 s h eq) (add 970 (c102 s h eq) (add 847 (c78 s h eq) (add 976 (c103 s h eq) (add 850 (c81 s h eq) (add 1492 (c128 s h eq) (add 1108 (c124 s h eq) (add 853 (c84 s h eq) (add 988 (c105 s h eq) (add 997 (c107 s h eq) (add 1000 (c108 s h eq) (add 874 (c86 s h eq) (add 1012 (c110 s h eq) (add 1021 (c113 s h eq) (add 1018 (c112 s h eq) (add 895 (c89 s h eq) (add 1655 (c298 s h eq) (add 994 (c405 s h eq) (add 940 (c360 s h eq) (add 892 (c347 s h eq) (add 802 (c305 s h eq) (add 790 (c304 s h eq) (add 1760 (c299 s h eq) (add 1583 (c296 s h eq) (add 1571 (c295 s h eq) (add 1559 (c294 s h eq) (add 857 (c293 s h eq) (add 1032 (c292 s h eq) (add 855 (c291 s h eq) (add 1039 (c407 s h eq) (add 1790 (c288 s h eq) (add 1763 (c286 s h eq) (add 832 (c278 s h eq) (add 1649 (c272 s h eq) (add 1625 (c271 s h eq) (add 941 (c270 s h eq) (add 833 (c269 s h eq) (add 939 (c268 s h eq) (add 831 (c267 s h eq) (add 915 (c393 s h eq) (add 856 (c473 s h eq) (add 916 (c486 s h eq) (add 801 (c577 s h eq) (add 843 (c3 s h) (add 845 (c378 s h eq) (add 844 (c382 s h eq) (add 803 (c377 s h eq) (add 1034 (c5 s h) (add 991 (c361 s h eq) (add 1015 (c362 s h eq) (add 1033 (c363 s h eq) (add 1694 (c576 s h eq) (add 1697 (c8 s h) (add 928 (c418 s h eq) (add 880 (c419 s h eq) (add 925 (c420 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c579 : Cut (present s) (2^721 ||| 2^1570 ||| 2^1602 ||| 2^1697) (2^1105 ||| 2^801) := propagate (add 1419 (c126 s h eq) (add 1035 (c115 s h eq) (add 807 (c67 s h eq) (add 936 (c95 s h eq) (add 1323 (c125 s h eq) (add 825 (c72 s h eq) (add 1011 (c109 s h eq) (add 846 (c77 s h eq) (add 849 (c80 s h eq) (add 852 (c83 s h eq) (add 987 (c104 s h eq) (add 891 (c87 s h eq) (add 1037 (c117 s h eq) (add 809 (c69 s h eq) (add 938 (c97 s h eq) (add 827 (c74 s h eq) (add 2393 (c199 s h eq) (add 848 (c79 s h eq) (add 2387 (c198 s h eq) (add 851 (c82 s h eq) (add 854 (c85 s h eq) (add 1013 (c111 s h eq) (add 989 (c106 s h eq) (add 893 (c88 s h eq) (add 1024 (c114 s h eq) (add 898 (c90 s h eq) (add 901 (c91 s h eq) (add 904 (c92 s h eq) (add 1036 (c116 s h eq) (add 1042 (c118 s h eq) (add 1045 (c119 s h eq) (add 919 (c93 s h eq) (add 1048 (c120 s h eq) (add 922 (c94 s h eq) (add 1060 (c121 s h eq) (add 808 (c68 s h eq) (add 937 (c96 s h eq) (add 811 (c70 s h eq) (add 2350 (c196 s h eq) (add 814 (c71 s h eq) (add 943 (c98 s h eq) (add 946 (c99 s h eq) (add 949 (c100 s h eq) (add 952 (c101 s h eq) (add 1081 (c122 s h eq) (add 826 (c73 s h eq) (add 1468 (c127 s h eq) (add 1084 (c123 s h eq) (add 835 (c75 s h eq) (add 2374 (c197 s h eq) (add 838 (c76 s h eq) (add 970 (c102 s h eq) (add 847 (c78 s h eq) (add 976 (c103 s h eq) (add 850 (c81 s h eq) (add 1492 (c128 s h eq) (add 1108 (c124 s h eq) (add 853 (c84 s h eq) (add 988 (c105 s h eq) (add 997 (c107 s h eq) (add 1000 (c108 s h eq) (add 874 (c86 s h eq) (add 1012 (c110 s h eq) (add 1021 (c113 s h eq) (add 1018 (c112 s h eq) (add 895 (c89 s h eq) (add 994 (c405 s h eq) (add 940 (c360 s h eq) (add 892 (c347 s h eq) (add 802 (c305 s h eq) (add 790 (c304 s h eq) (add 857 (c293 s h eq) (add 1032 (c292 s h eq) (add 855 (c291 s h eq) (add 1033 (c411 s h eq) (add 880 (c368 s h eq) (add 1039 (c407 s h eq) (add 832 (c278 s h eq) (add 941 (c270 s h eq) (add 833 (c269 s h eq) (add 939 (c268 s h eq) (add 831 (c267 s h eq) (add 915 (c413 s h eq) (add 845 (c414 s h eq) (add 917 (c415 s h eq) (add 916 (c417 s h eq) (add 928 (c418 s h eq) (add 925 (c421 s h eq) (add 843 (c3 s h) (add 844 (c382 s h eq) (add 856 (c383 s h eq) (add 803 (c377 s h eq) (add 1034 (c5 s h) (add 991 (c361 s h eq) (add 1015 (c362 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c580 : Cut (present s) (2^721 ||| 2^1570 ||| 2^1602) (2^1105 ||| 2^801) := propagate (add 1664 (c157 s h eq) (add 1793 (c186 s h eq) (add 1667 (c158 s h eq) (add 1670 (c159 s h eq) (add 1799 (c187 s h eq) (add 1673 (c160 s h eq) (add 1676 (c161 s h eq) (add 1679 (c162 s h eq) (add 1685 (c163 s h eq) (add 1688 (c164 s h eq) (add 1691 (c165 s h eq) (add 1700 (c166 s h eq) (add 1829 (c188 s h eq) (add 1703 (c167 s h eq) (add 1832 (c189 s h eq) (add 1577 (c131 s h eq) (add 2219 (c194 s h eq) (add 1835 (c558 s h eq) (add 1580 (c134 s h eq) (add 1838 (c190 s h eq) (add 2225 (c195 s h eq) (add 1841 (c191 s h eq) (add 1595 (c137 s h eq) (add 1601 (c140 s h eq) (add 1604 (c142 s h eq) (add 1607 (c145 s h eq) (add 1739 (c170 s h eq) (add 1613 (c146 s h eq) (add 1616 (c147 s h eq) (add 1745 (c173 s h eq) (add 1619 (c148 s h eq) (add 1748 (c175 s h eq) (add 1622 (c149 s h eq) (add 1751 (c178 s h eq) (add 1757 (c179 s h eq) (add 1784 (c563 s h eq) (add 1766 (c180 s h eq) (add 1769 (c181 s h eq) (add 1643 (c152 s h eq) (add 1772 (c182 s h eq) (add 1775 (c183 s h eq) (add 1796 (c559 s h eq) (add 1652 (c155 s h eq) (add 1781 (c184 s h eq) (add 1787 (c185 s h eq) (add 1661 (c156 s h eq) (add 1419 (c126 s h eq) (add 1035 (c115 s h eq) (add 807 (c67 s h eq) (add 936 (c95 s h eq) (add 1323 (c125 s h eq) (add 825 (c72 s h eq) (add 1011 (c109 s h eq) (add 846 (c77 s h eq) (add 849 (c80 s h eq) (add 852 (c83 s h eq) (add 987 (c104 s h eq) (add 891 (c87 s h eq) (add 1024 (c114 s h eq) (add 898 (c90 s h eq) (add 901 (c91 s h eq) (add 904 (c92 s h eq) (add 1036 (c116 s h eq) (add 1042 (c118 s h eq) (add 1045 (c119 s h eq) (add 919 (c93 s h eq) (add 1048 (c120 s h eq) (add 922 (c94 s h eq) (add 1060 (c121 s h eq) (add 808 (c68 s h eq) (add 937 (c96 s h eq) (add 811 (c70 s h eq) (add 2350 (c196 s h eq) (add 814 (c71 s h eq) (add 943 (c98 s h eq) (add 946 (c99 s h eq) (add 949 (c100 s h eq) (add 952 (c101 s h eq) (add 1081 (c122 s h eq) (add 826 (c73 s h eq) (add 1468 (c127 s h eq) (add 1084 (c123 s h eq) (add 835 (c75 s h eq) (add 2374 (c197 s h eq) (add 838 (c76 s h eq) (add 970 (c102 s h eq) (add 847 (c78 s h eq) (add 976 (c103 s h eq) (add 850 (c81 s h eq) (add 1492 (c128 s h eq) (add 1108 (c124 s h eq) (add 853 (c84 s h eq) (add 988 (c105 s h eq) (add 997 (c107 s h eq) (add 1000 (c108 s h eq) (add 874 (c86 s h eq) (add 1012 (c110 s h eq) (add 1021 (c113 s h eq) (add 1018 (c112 s h eq) (add 895 (c89 s h eq) (add 1037 (c117 s h eq) (add 809 (c69 s h eq) (add 938 (c97 s h eq) (add 827 (c74 s h eq) (add 2393 (c199 s h eq) (add 848 (c79 s h eq) (add 2387 (c198 s h eq) (add 851 (c82 s h eq) (add 854 (c85 s h eq) (add 1013 (c111 s h eq) (add 989 (c106 s h eq) (add 893 (c88 s h eq) (add 1655 (c298 s h eq) (add 994 (c405 s h eq) (add 940 (c360 s h eq) (add 892 (c347 s h eq) (add 802 (c305 s h eq) (add 790 (c304 s h eq) (add 1760 (c299 s h eq) (add 1583 (c296 s h eq) (add 1571 (c295 s h eq) (add 1559 (c294 s h eq) (add 857 (c293 s h eq) (add 1032 (c292 s h eq) (add 855 (c291 s h eq) (add 1033 (c411 s h eq) (add 880 (c368 s h eq) (add 1039 (c407 s h eq) (add 1790 (c288 s h eq) (add 1763 (c286 s h eq) (add 832 (c278 s h eq) (add 1649 (c272 s h eq) (add 1625 (c271 s h eq) (add 941 (c270 s h eq) (add 833 (c269 s h eq) (add 939 (c268 s h eq) (add 831 (c267 s h eq) (add 1697 (c579 s h eq) (add 1694 (c8 s h) (add 1015 (c406 s h eq) (add 925 (c386 s h eq) (add 917 (c319 s h eq) (add 928 (c390 s h eq) (add 915 (c395 s h eq) (add 843 (c3 s h) (add 845 (c378 s h eq) (add 844 (c382 s h eq) (add 856 (c383 s h eq) (add 916 (c385 s h eq) (add 803 (c377 s h eq) (add 991 (c4 s h) (add 1034 (c5 s h) (add 0 (c361 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c581 : Cut (present s) (2^721 ||| 2^801 ||| 2^1570 ||| 2^1602 ||| 2^1694) 0 := propagate (add 513 (c21 s h eq) (add 516 (c22 s h eq) (add 519 (c23 s h eq) (add 1419 (c126 s h eq) (add 651 (c44 s h eq) (add 531 (c24 s h eq) (add 534 (c27 s h eq) (add 537 (c28 s h eq) (add 678 (c45 s h eq) (add 423 (c9 s h eq) (add 552 (c29 s h eq) (add 1323 (c125 s h eq) (add 555 (c30 s h eq) (add 684 (c48 s h eq) (add 687 (c51 s h eq) (add 696 (c54 s h eq) (add 441 (c10 s h eq) (add 702 (c57 s h eq) (add 447 (c11 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 711 (c60 s h eq) (add 459 (c12 s h eq) (add 591 (c31 s h eq) (add 594 (c34 s h eq) (add 723 (c61 s h eq) (add 2133 (c193 s h eq) (add 597 (c35 s h eq) (add 726 (c64 s h eq) (add 729 (c65 s h eq) (add 735 (c66 s h eq) (add 612 (c36 s h eq) (add 615 (c37 s h eq) (add 489 (c13 s h eq) (add 498 (c16 s h eq) (add 627 (c38 s h eq) (add 2037 (c192 s h eq) (add 501 (c17 s h eq) (add 630 (c41 s h eq) (add 633 (c42 s h eq) (add 639 (c43 s h eq) (add 510 (c20 s h eq) (add 533 (c26 s h eq) (add 680 (c47 s h eq) (add 2219 (c194 s h eq) (add 686 (c50 s h eq) (add 2225 (c195 s h eq) (add 689 (c53 s h eq) (add 698 (c56 s h eq) (add 593 (c33 s h eq) (add 725 (c63 s h eq) (add 629 (c40 s h eq) (add 491 (c15 s h eq) (add 509 (c19 s h eq) (add 609 (c314 s h eq) (add 606 (c416 s h eq) (add 681 (c342 s h eq) (add 603 (c313 s h eq) (add 605 (c310 s h eq) (add 732 (c344 s h eq) (add 720 (c357 s h eq) (add 699 (c343 s h eq) (add 585 (c277 s h eq) (add 543 (c276 s h eq) (add 540 (c275 s h eq) (add 495 (c274 s h eq) (add 405 (c273 s h eq) (add 587 (c266 s h eq) (add 417 (c307 s h eq) (add 636 (c315 s h eq) (add 917 (c319 s h eq) (add 1034 (c572 s h eq) (add 683 (c337 s h eq) (add 722 (c338 s h eq) (add 507 (c340 s h eq) (add 648 (c341 s h eq) (add 675 (c0 s h) (add 677 (c352 s h eq) (add 701 (c353 s h eq) (add 497 (c355 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c582 : Cut (present s) (2^721 ||| 2^1570 ||| 2^1602) (2^1105) := propagate (add 1664 (c157 s h eq) (add 1793 (c186 s h eq) (add 1667 (c158 s h eq) (add 1670 (c159 s h eq) (add 1799 (c187 s h eq) (add 1673 (c160 s h eq) (add 1676 (c161 s h eq) (add 1679 (c162 s h eq) (add 1685 (c163 s h eq) (add 1688 (c164 s h eq) (add 1691 (c165 s h eq) (add 1700 (c166 s h eq) (add 1829 (c188 s h eq) (add 1703 (c167 s h eq) (add 1832 (c189 s h eq) (add 1577 (c131 s h eq) (add 2219 (c194 s h eq) (add 1835 (c558 s h eq) (add 1580 (c134 s h eq) (add 1838 (c190 s h eq) (add 2225 (c195 s h eq) (add 1841 (c191 s h eq) (add 1595 (c137 s h eq) (add 1601 (c140 s h eq) (add 1604 (c142 s h eq) (add 1607 (c145 s h eq) (add 1739 (c170 s h eq) (add 1613 (c146 s h eq) (add 1616 (c147 s h eq) (add 1745 (c173 s h eq) (add 2387 (c198 s h eq) (add 1619 (c148 s h eq) (add 1748 (c175 s h eq) (add 1622 (c149 s h eq) (add 1751 (c178 s h eq) (add 2393 (c199 s h eq) (add 1757 (c179 s h eq) (add 1784 (c563 s h eq) (add 1766 (c180 s h eq) (add 1769 (c181 s h eq) (add 1643 (c152 s h eq) (add 1772 (c182 s h eq) (add 1775 (c183 s h eq) (add 1796 (c559 s h eq) (add 1652 (c155 s h eq) (add 1781 (c184 s h eq) (add 1787 (c185 s h eq) (add 1661 (c156 s h eq) (add 1024 (c114 s h eq) (add 898 (c90 s h eq) (add 901 (c91 s h eq) (add 904 (c92 s h eq) (add 1036 (c116 s h eq) (add 1042 (c118 s h eq) (add 1045 (c119 s h eq) (add 919 (c93 s h eq) (add 1048 (c120 s h eq) (add 922 (c94 s h eq) (add 1060 (c121 s h eq) (add 808 (c68 s h eq) (add 937 (c96 s h eq) (add 811 (c70 s h eq) (add 2350 (c196 s h eq) (add 814 (c71 s h eq) (add 943 (c98 s h eq) (add 946 (c99 s h eq) (add 949 (c100 s h eq) (add 952 (c101 s h eq) (add 1081 (c122 s h eq) (add 826 (c73 s h eq) (add 1468 (c127 s h eq) (add 1084 (c123 s h eq) (add 835 (c75 s h eq) (add 2374 (c197 s h eq) (add 838 (c76 s h eq) (add 970 (c102 s h eq) (add 847 (c78 s h eq) (add 976 (c103 s h eq) (add 850 (c81 s h eq) (add 1492 (c128 s h eq) (add 1108 (c124 s h eq) (add 853 (c84 s h eq) (add 988 (c105 s h eq) (add 997 (c107 s h eq) (add 1000 (c108 s h eq) (add 874 (c86 s h eq) (add 1012 (c110 s h eq) (add 1021 (c113 s h eq) (add 1018 (c112 s h eq) (add 895 (c89 s h eq) (add 1033 (c411 s h eq) (add 880 (c368 s h eq) (add 1039 (c407 s h eq) (add 1790 (c288 s h eq) (add 1763 (c286 s h eq) (add 832 (c278 s h eq) (add 1649 (c272 s h eq) (add 1625 (c271 s h eq) (add 1559 (c294 s h eq) (add 1571 (c295 s h eq) (add 1583 (c296 s h eq) (add 1760 (c299 s h eq) (add 790 (c304 s h eq) (add 802 (c305 s h eq) (add 892 (c347 s h eq) (add 940 (c360 s h eq) (add 994 (c405 s h eq) (add 1655 (c298 s h eq) (add 801 (c580 s h eq) (add 844 (c316 s h eq) (add 1015 (c331 s h eq) (add 1694 (c581 s h eq) (add 1697 (c8 s h) (add 917 (c415 s h eq) (add 916 (c417 s h eq) (add 928 (c418 s h eq) (add 925 (c421 s h eq) (add 1034 (c572 s h eq) (add 991 (c361 s h eq) (add 856 (c346 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c583 : Cut (present s) (2^1602 ||| 2^1697) (2^1570) := propagate (add 1576 (c130 s h eq) (add 1579 (c133 s h eq) (add 2350 (c196 s h eq) (add 1594 (c136 s h eq) (add 1600 (c139 s h eq) (add 1603 (c141 s h eq) (add 1606 (c144 s h eq) (add 2374 (c197 s h eq) (add 1738 (c169 s h eq) (add 1744 (c172 s h eq) (add 1582 (c557 s h eq) (add 1750 (c177 s h eq) (add 1642 (c151 s h eq) (add 1651 (c154 s h eq) (add 1648 (c263 s h eq) (add 1747 (c221 s h eq) (add 1558 (c284 s h eq) (add 1654 (c439 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c584 : Cut (present s) (2^1602) (2^1760 ||| 2^1697 ||| 2^1694 ||| 2^1654) := propagate (add 1664 (c157 s h eq) (add 1793 (c186 s h eq) (add 1667 (c158 s h eq) (add 1670 (c159 s h eq) (add 1799 (c187 s h eq) (add 1673 (c160 s h eq) (add 1676 (c161 s h eq) (add 1679 (c162 s h eq) (add 1685 (c163 s h eq) (add 1688 (c164 s h eq) (add 1691 (c165 s h eq) (add 1700 (c166 s h eq) (add 1829 (c188 s h eq) (add 1703 (c167 s h eq) (add 1832 (c189 s h eq) (add 1577 (c131 s h eq) (add 2219 (c194 s h eq) (add 1835 (c558 s h eq) (add 1580 (c134 s h eq) (add 1838 (c190 s h eq) (add 2225 (c195 s h eq) (add 1841 (c191 s h eq) (add 1595 (c137 s h eq) (add 1601 (c140 s h eq) (add 1604 (c142 s h eq) (add 1607 (c145 s h eq) (add 1739 (c170 s h eq) (add 1613 (c146 s h eq) (add 1616 (c147 s h eq) (add 1745 (c173 s h eq) (add 2387 (c198 s h eq) (add 1619 (c148 s h eq) (add 1748 (c175 s h eq) (add 1622 (c149 s h eq) (add 1751 (c178 s h eq) (add 2393 (c199 s h eq) (add 1757 (c179 s h eq) (add 1784 (c563 s h eq) (add 1766 (c180 s h eq) (add 1769 (c181 s h eq) (add 1643 (c152 s h eq) (add 1772 (c182 s h eq) (add 1775 (c183 s h eq) (add 1796 (c559 s h eq) (add 1652 (c155 s h eq) (add 1781 (c184 s h eq) (add 1787 (c185 s h eq) (add 1661 (c156 s h eq) (add 1790 (c288 s h eq) (add 1763 (c286 s h eq) (add 1649 (c272 s h eq) (add 1625 (c271 s h eq) (add 1648 (c263 s h eq) (add 1559 (c568 s h eq) (add 1583 (c570 s h eq) (add 1655 (c571 s h eq) (add 1571 (c569 s h eq) (add 0 (c8 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c585 : Cut (present s) (2^1602) (2^1760 ||| 2^1697 ||| 2^1694) := propagate (add 1664 (c157 s h eq) (add 1793 (c186 s h eq) (add 1667 (c158 s h eq) (add 1670 (c159 s h eq) (add 1799 (c187 s h eq) (add 1673 (c160 s h eq) (add 1676 (c161 s h eq) (add 1679 (c162 s h eq) (add 1685 (c163 s h eq) (add 1688 (c164 s h eq) (add 1691 (c165 s h eq) (add 1700 (c166 s h eq) (add 1829 (c188 s h eq) (add 1703 (c167 s h eq) (add 1832 (c189 s h eq) (add 1577 (c131 s h eq) (add 2219 (c194 s h eq) (add 1835 (c558 s h eq) (add 1580 (c134 s h eq) (add 1838 (c190 s h eq) (add 2225 (c195 s h eq) (add 1841 (c191 s h eq) (add 1595 (c137 s h eq) (add 1601 (c140 s h eq) (add 1604 (c142 s h eq) (add 1607 (c145 s h eq) (add 1739 (c170 s h eq) (add 1613 (c146 s h eq) (add 1616 (c147 s h eq) (add 1745 (c173 s h eq) (add 2387 (c198 s h eq) (add 1619 (c148 s h eq) (add 1748 (c175 s h eq) (add 1622 (c149 s h eq) (add 1751 (c178 s h eq) (add 2393 (c199 s h eq) (add 1757 (c179 s h eq) (add 1784 (c563 s h eq) (add 1766 (c180 s h eq) (add 1769 (c181 s h eq) (add 1643 (c152 s h eq) (add 1772 (c182 s h eq) (add 1775 (c183 s h eq) (add 1796 (c559 s h eq) (add 1652 (c155 s h eq) (add 1781 (c184 s h eq) (add 1787 (c185 s h eq) (add 1661 (c156 s h eq) (add 1790 (c288 s h eq) (add 1763 (c286 s h eq) (add 1649 (c272 s h eq) (add 1625 (c271 s h eq) (add 1654 (c584 s h eq) (add 1559 (c434 s h eq) (add 1571 (c435 s h eq) (add 1583 (c436 s h eq) (add 1655 (c437 s h eq) (add 0 (c8 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c586 : Cut (present s) (2^1602 ||| 2^1760) (2^1570) := propagate (add 1576 (c130 s h eq) (add 1579 (c133 s h eq) (add 2350 (c196 s h eq) (add 1594 (c136 s h eq) (add 1600 (c139 s h eq) (add 1603 (c141 s h eq) (add 1606 (c144 s h eq) (add 2374 (c197 s h eq) (add 1738 (c169 s h eq) (add 1744 (c172 s h eq) (add 1582 (c557 s h eq) (add 1750 (c177 s h eq) (add 1642 (c151 s h eq) (add 1651 (c154 s h eq) (add 1648 (c263 s h eq) (add 1558 (c285 s h eq) (add 1654 (c440 s h eq) (add 1747 (c447 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c587 : Cut (present s) (2^1602) (2^1570) := propagate (add 1576 (c130 s h eq) (add 1579 (c133 s h eq) (add 2350 (c196 s h eq) (add 1594 (c136 s h eq) (add 1600 (c139 s h eq) (add 1603 (c141 s h eq) (add 1606 (c144 s h eq) (add 2374 (c197 s h eq) (add 1738 (c169 s h eq) (add 1744 (c172 s h eq) (add 1582 (c557 s h eq) (add 1750 (c177 s h eq) (add 1642 (c151 s h eq) (add 1651 (c154 s h eq) (add 1648 (c263 s h eq) (add 1697 (c583 s h eq) (add 1760 (c586 s h eq) (add 1694 (c585 s h eq) (add 1558 (c283 s h eq) (add 1654 (c438 s h eq) (add 1747 (c446 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c588 : Cut (present s) (2^801 ||| 2^880 ||| 2^1034 ||| 2^1602 ||| 2^1694) 0 := propagate (add 532 (c25 s h eq) (add 679 (c46 s h eq) (add 685 (c49 s h eq) (add 688 (c52 s h eq) (add 697 (c55 s h eq) (add 1468 (c127 s h eq) (add 592 (c32 s h eq) (add 1492 (c128 s h eq) (add 724 (c62 s h eq) (add 628 (c39 s h eq) (add 490 (c14 s h eq) (add 508 (c18 s h eq) (add 533 (c26 s h eq) (add 680 (c47 s h eq) (add 2219 (c194 s h eq) (add 686 (c50 s h eq) (add 2225 (c195 s h eq) (add 689 (c53 s h eq) (add 698 (c56 s h eq) (add 593 (c33 s h eq) (add 725 (c63 s h eq) (add 629 (c40 s h eq) (add 491 (c15 s h eq) (add 509 (c19 s h eq) (add 1105 (c574 s h eq) (add 1570 (c587 s h eq) (add 844 (c316 s h eq) (add 1015 (c406 s h eq) (add 1033 (c363 s h eq) (add 991 (c361 s h eq) (add 496 (c576 s h eq) (add 722 (c338 s h eq) (add 683 (c337 s h eq) (add 605 (c310 s h eq) (add 604 (c309 s h eq) (add 721 (c582 s h eq) (add 587 (c266 s h eq) (add 700 (c265 s h eq) (add 586 (c264 s h eq) (add 682 (c367 s h eq) (add 497 (c369 s h eq) (add 676 (c1 s h) (add 677 (c333 s h eq) (add 701 (c374 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c589 : Cut (present s) (2^675 ||| 2^1602) (2^721 ||| 2^604 ||| 2^496) := propagate (add 532 (c25 s h eq) (add 679 (c46 s h eq) (add 685 (c49 s h eq) (add 688 (c52 s h eq) (add 697 (c55 s h eq) (add 1468 (c127 s h eq) (add 592 (c32 s h eq) (add 1492 (c128 s h eq) (add 724 (c62 s h eq) (add 628 (c39 s h eq) (add 490 (c14 s h eq) (add 508 (c18 s h eq) (add 700 (c265 s h eq) (add 586 (c264 s h eq) (add 676 (c349 s h eq) (add 682 (c350 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c590 : Cut (present s) (2^801 ||| 2^1034 ||| 2^1602 ||| 2^1694) 0 := propagate (add 513 (c21 s h eq) (add 516 (c22 s h eq) (add 519 (c23 s h eq) (add 1419 (c126 s h eq) (add 651 (c44 s h eq) (add 531 (c24 s h eq) (add 534 (c27 s h eq) (add 537 (c28 s h eq) (add 678 (c45 s h eq) (add 423 (c9 s h eq) (add 552 (c29 s h eq) (add 1323 (c125 s h eq) (add 555 (c30 s h eq) (add 684 (c48 s h eq) (add 687 (c51 s h eq) (add 696 (c54 s h eq) (add 441 (c10 s h eq) (add 702 (c57 s h eq) (add 447 (c11 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 711 (c60 s h eq) (add 459 (c12 s h eq) (add 591 (c31 s h eq) (add 594 (c34 s h eq) (add 723 (c61 s h eq) (add 2133 (c193 s h eq) (add 597 (c35 s h eq) (add 726 (c64 s h eq) (add 729 (c65 s h eq) (add 735 (c66 s h eq) (add 612 (c36 s h eq) (add 615 (c37 s h eq) (add 489 (c13 s h eq) (add 498 (c16 s h eq) (add 627 (c38 s h eq) (add 2037 (c192 s h eq) (add 501 (c17 s h eq) (add 630 (c41 s h eq) (add 633 (c42 s h eq) (add 639 (c43 s h eq) (add 510 (c20 s h eq) (add 1024 (c114 s h eq) (add 898 (c90 s h eq) (add 901 (c91 s h eq) (add 904 (c92 s h eq) (add 1036 (c116 s h eq) (add 1042 (c118 s h eq) (add 1045 (c119 s h eq) (add 919 (c93 s h eq) (add 1048 (c120 s h eq) (add 922 (c94 s h eq) (add 1060 (c121 s h eq) (add 808 (c68 s h eq) (add 937 (c96 s h eq) (add 811 (c70 s h eq) (add 2350 (c196 s h eq) (add 814 (c71 s h eq) (add 943 (c98 s h eq) (add 946 (c99 s h eq) (add 949 (c100 s h eq) (add 952 (c101 s h eq) (add 1081 (c122 s h eq) (add 826 (c73 s h eq) (add 1468 (c127 s h eq) (add 1084 (c123 s h eq) (add 835 (c75 s h eq) (add 2374 (c197 s h eq) (add 838 (c76 s h eq) (add 970 (c102 s h eq) (add 847 (c78 s h eq) (add 976 (c103 s h eq) (add 850 (c81 s h eq) (add 1492 (c128 s h eq) (add 1108 (c124 s h eq) (add 853 (c84 s h eq) (add 988 (c105 s h eq) (add 997 (c107 s h eq) (add 1000 (c108 s h eq) (add 874 (c86 s h eq) (add 1012 (c110 s h eq) (add 1021 (c113 s h eq) (add 1018 (c112 s h eq) (add 895 (c89 s h eq) (add 1570 (c587 s h eq) (add 609 (c314 s h eq) (add 681 (c342 s h eq) (add 844 (c316 s h eq) (add 603 (c313 s h eq) (add 604 (c309 s h eq) (add 1105 (c574 s h eq) (add 721 (c582 s h eq) (add 925 (c386 s h eq) (add 1015 (c406 s h eq) (add 636 (c315 s h eq) (add 606 (c308 s h eq) (add 417 (c307 s h eq) (add 994 (c405 s h eq) (add 940 (c360 s h eq) (add 892 (c347 s h eq) (add 732 (c344 s h eq) (add 802 (c305 s h eq) (add 790 (c304 s h eq) (add 1039 (c407 s h eq) (add 699 (c343 s h eq) (add 832 (c278 s h eq) (add 585 (c277 s h eq) (add 543 (c276 s h eq) (add 540 (c275 s h eq) (add 495 (c274 s h eq) (add 405 (c273 s h eq) (add 507 (c340 s h eq) (add 648 (c341 s h eq) (add 991 (c361 s h eq) (add 1033 (c363 s h eq) (add 856 (c346 s h eq) (add 496 (c576 s h eq) (add 880 (c588 s h eq) (add 675 (c589 s h eq) (add 720 (c0 s h) (add 916 (c358 s h eq) (add 928 (c359 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c591 : Cut (present s) (2^917 ||| 2^1602) 0 := propagate (add 497 (c320 s h eq) (add 0 (c575 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c592 : Cut (present s) (2^676) (2^722 ||| 2^683 ||| 2^605 ||| 2^587 ||| 2^497) := propagate (add 533 (c26 s h eq) (add 680 (c47 s h eq) (add 2219 (c194 s h eq) (add 686 (c50 s h eq) (add 2225 (c195 s h eq) (add 689 (c53 s h eq) (add 698 (c56 s h eq) (add 593 (c33 s h eq) (add 725 (c63 s h eq) (add 629 (c40 s h eq) (add 491 (c15 s h eq) (add 509 (c19 s h eq) (add 677 (c333 s h eq) (add 701 (c374 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c593 : Cut (present s) (2^682 ||| 2^801 ||| 2^1602) 0 := propagate (add 513 (c21 s h eq) (add 516 (c22 s h eq) (add 519 (c23 s h eq) (add 1419 (c126 s h eq) (add 651 (c44 s h eq) (add 531 (c24 s h eq) (add 534 (c27 s h eq) (add 537 (c28 s h eq) (add 678 (c45 s h eq) (add 423 (c9 s h eq) (add 552 (c29 s h eq) (add 1323 (c125 s h eq) (add 555 (c30 s h eq) (add 684 (c48 s h eq) (add 687 (c51 s h eq) (add 696 (c54 s h eq) (add 441 (c10 s h eq) (add 702 (c57 s h eq) (add 447 (c11 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 711 (c60 s h eq) (add 459 (c12 s h eq) (add 591 (c31 s h eq) (add 594 (c34 s h eq) (add 723 (c61 s h eq) (add 2133 (c193 s h eq) (add 597 (c35 s h eq) (add 726 (c64 s h eq) (add 729 (c65 s h eq) (add 735 (c66 s h eq) (add 612 (c36 s h eq) (add 615 (c37 s h eq) (add 489 (c13 s h eq) (add 498 (c16 s h eq) (add 627 (c38 s h eq) (add 2037 (c192 s h eq) (add 501 (c17 s h eq) (add 630 (c41 s h eq) (add 633 (c42 s h eq) (add 639 (c43 s h eq) (add 510 (c20 s h eq) (add 1024 (c114 s h eq) (add 898 (c90 s h eq) (add 901 (c91 s h eq) (add 904 (c92 s h eq) (add 1036 (c116 s h eq) (add 1042 (c118 s h eq) (add 1045 (c119 s h eq) (add 919 (c93 s h eq) (add 1048 (c120 s h eq) (add 922 (c94 s h eq) (add 1060 (c121 s h eq) (add 808 (c68 s h eq) (add 937 (c96 s h eq) (add 811 (c70 s h eq) (add 2350 (c196 s h eq) (add 814 (c71 s h eq) (add 943 (c98 s h eq) (add 946 (c99 s h eq) (add 949 (c100 s h eq) (add 952 (c101 s h eq) (add 1081 (c122 s h eq) (add 826 (c73 s h eq) (add 1468 (c127 s h eq) (add 1084 (c123 s h eq) (add 835 (c75 s h eq) (add 2374 (c197 s h eq) (add 838 (c76 s h eq) (add 970 (c102 s h eq) (add 847 (c78 s h eq) (add 976 (c103 s h eq) (add 850 (c81 s h eq) (add 1492 (c128 s h eq) (add 1108 (c124 s h eq) (add 853 (c84 s h eq) (add 988 (c105 s h eq) (add 997 (c107 s h eq) (add 1000 (c108 s h eq) (add 874 (c86 s h eq) (add 1012 (c110 s h eq) (add 1021 (c113 s h eq) (add 1018 (c112 s h eq) (add 895 (c89 s h eq) (add 1570 (c587 s h eq) (add 1760 (c299 s h eq) (add 917 (c591 s h eq) (add 1034 (c572 s h eq) (add 1694 (c590 s h eq) (add 1697 (c585 s h eq) (add 928 (c418 s h eq) (add 916 (c417 s h eq) (add 856 (c346 s h eq) (add 1033 (c363 s h eq) (add 991 (c361 s h eq) (add 648 (c341 s h eq) (add 507 (c340 s h eq) (add 417 (c339 s h eq) (add 1105 (c573 s h eq) (add 721 (c582 s h eq) (add 496 (c578 s h eq) (add 604 (c309 s h eq) (add 675 (c589 s h eq) (add 609 (c314 s h eq) (add 606 (c416 s h eq) (add 681 (c342 s h eq) (add 1015 (c331 s h eq) (add 844 (c316 s h eq) (add 603 (c313 s h eq) (add 994 (c405 s h eq) (add 940 (c360 s h eq) (add 892 (c347 s h eq) (add 732 (c344 s h eq) (add 802 (c305 s h eq) (add 790 (c304 s h eq) (add 1039 (c407 s h eq) (add 699 (c343 s h eq) (add 832 (c278 s h eq) (add 585 (c277 s h eq) (add 543 (c276 s h eq) (add 540 (c275 s h eq) (add 495 (c274 s h eq) (add 405 (c273 s h eq) (add 720 (c356 s h eq) (add 880 (c367 s h eq) (add 636 (c0 s h) (add 925 (c4 s h) (add 0 (c426 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c594 : Cut (present s) (2^801 ||| 2^1602) 0 := propagate (add 532 (c25 s h eq) (add 679 (c46 s h eq) (add 685 (c49 s h eq) (add 688 (c52 s h eq) (add 697 (c55 s h eq) (add 592 (c32 s h eq) (add 724 (c62 s h eq) (add 628 (c39 s h eq) (add 490 (c14 s h eq) (add 508 (c18 s h eq) (add 1024 (c114 s h eq) (add 898 (c90 s h eq) (add 901 (c91 s h eq) (add 904 (c92 s h eq) (add 1036 (c116 s h eq) (add 1042 (c118 s h eq) (add 1045 (c119 s h eq) (add 919 (c93 s h eq) (add 1048 (c120 s h eq) (add 922 (c94 s h eq) (add 1060 (c121 s h eq) (add 808 (c68 s h eq) (add 937 (c96 s h eq) (add 811 (c70 s h eq) (add 2350 (c196 s h eq) (add 814 (c71 s h eq) (add 943 (c98 s h eq) (add 946 (c99 s h eq) (add 949 (c100 s h eq) (add 952 (c101 s h eq) (add 1081 (c122 s h eq) (add 826 (c73 s h eq) (add 1468 (c127 s h eq) (add 1084 (c123 s h eq) (add 835 (c75 s h eq) (add 2374 (c197 s h eq) (add 838 (c76 s h eq) (add 970 (c102 s h eq) (add 847 (c78 s h eq) (add 976 (c103 s h eq) (add 850 (c81 s h eq) (add 1492 (c128 s h eq) (add 1108 (c124 s h eq) (add 853 (c84 s h eq) (add 988 (c105 s h eq) (add 997 (c107 s h eq) (add 1000 (c108 s h eq) (add 874 (c86 s h eq) (add 1012 (c110 s h eq) (add 1021 (c113 s h eq) (add 1018 (c112 s h eq) (add 895 (c89 s h eq) (add 1570 (c587 s h eq) (add 917 (c591 s h eq) (add 1105 (c573 s h eq) (add 721 (c582 s h eq) (add 496 (c578 s h eq) (add 994 (c405 s h eq) (add 940 (c360 s h eq) (add 892 (c347 s h eq) (add 802 (c305 s h eq) (add 790 (c304 s h eq) (add 1760 (c299 s h eq) (add 1039 (c407 s h eq) (add 832 (c278 s h eq) (add 587 (c266 s h eq) (add 700 (c265 s h eq) (add 586 (c264 s h eq) (add 604 (c309 s h eq) (add 605 (c310 s h eq) (add 844 (c316 s h eq) (add 1015 (c331 s h eq) (add 1034 (c572 s h eq) (add 683 (c337 s h eq) (add 722 (c338 s h eq) (add 991 (c361 s h eq) (add 1033 (c363 s h eq) (add 856 (c346 s h eq) (add 1694 (c590 s h eq) (add 1697 (c585 s h eq) (add 916 (c417 s h eq) (add 928 (c418 s h eq) (add 682 (c593 s h eq) (add 676 (c1 s h) (add 497 (c592 s h eq) (add 880 (c388 s h eq) (add 925 (c422 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c595 : Cut (present s) (2^856 ||| 2^1602) 0 := propagate (add 1419 (c126 s h eq) (add 1035 (c115 s h eq) (add 807 (c67 s h eq) (add 936 (c95 s h eq) (add 1323 (c125 s h eq) (add 825 (c72 s h eq) (add 1011 (c109 s h eq) (add 846 (c77 s h eq) (add 849 (c80 s h eq) (add 852 (c83 s h eq) (add 987 (c104 s h eq) (add 891 (c87 s h eq) (add 801 (c594 s h eq) (add 1570 (c587 s h eq) (add 1032 (c292 s h eq) (add 855 (c291 s h eq) (add 939 (c268 s h eq) (add 831 (c267 s h eq) (add 843 (c383 s h eq) (add 915 (c399 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c596 : Cut (present s) (2^676 ||| 2^880) (2^587) := propagate (add 683 (c373 s h eq) (add 605 (c372 s h eq) (add 722 (c375 s h eq) (add 497 (c388 s h eq) (add 0 (c592 s h eq) (nil (present s))))))) (by decide +kernel)
include s h eq in
private theorem c597 : Cut (present s) (2^916 ||| 2^1602) 0 := propagate (add 1419 (c126 s h eq) (add 1035 (c115 s h eq) (add 807 (c67 s h eq) (add 936 (c95 s h eq) (add 1323 (c125 s h eq) (add 825 (c72 s h eq) (add 1011 (c109 s h eq) (add 846 (c77 s h eq) (add 849 (c80 s h eq) (add 852 (c83 s h eq) (add 987 (c104 s h eq) (add 891 (c87 s h eq) (add 801 (c594 s h eq) (add 1570 (c587 s h eq) (add 1032 (c292 s h eq) (add 855 (c291 s h eq) (add 939 (c268 s h eq) (add 831 (c267 s h eq) (add 843 (c385 s h eq) (add 915 (c401 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c598 : Cut (present s) (2^676 ||| 2^925 ||| 2^1602) 0 := propagate (add 1419 (c126 s h eq) (add 1035 (c115 s h eq) (add 807 (c67 s h eq) (add 936 (c95 s h eq) (add 1323 (c125 s h eq) (add 825 (c72 s h eq) (add 1011 (c109 s h eq) (add 846 (c77 s h eq) (add 849 (c80 s h eq) (add 852 (c83 s h eq) (add 987 (c104 s h eq) (add 891 (c87 s h eq) (add 1037 (c117 s h eq) (add 809 (c69 s h eq) (add 938 (c97 s h eq) (add 827 (c74 s h eq) (add 2393 (c199 s h eq) (add 848 (c79 s h eq) (add 2387 (c198 s h eq) (add 851 (c82 s h eq) (add 854 (c85 s h eq) (add 1013 (c111 s h eq) (add 989 (c106 s h eq) (add 893 (c88 s h eq) (add 683 (c373 s h eq) (add 605 (c372 s h eq) (add 801 (c594 s h eq) (add 917 (c591 s h eq) (add 1570 (c587 s h eq) (add 1760 (c299 s h eq) (add 857 (c293 s h eq) (add 1032 (c292 s h eq) (add 855 (c291 s h eq) (add 941 (c270 s h eq) (add 833 (c269 s h eq) (add 939 (c268 s h eq) (add 831 (c267 s h eq) (add 587 (c266 s h eq) (add 1694 (c386 s h eq) (add 915 (c402 s h eq) (add 1697 (c585 s h eq) (add 843 (c3 s h) (add 845 (c414 s h eq) (add 497 (c422 s h eq) (add 803 (c377 s h eq) (add 722 (c592 s h eq) (add 1034 (c5 s h) (add 0 (c338 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c599 : Cut (present s) (2^676 ||| 2^928 ||| 2^1602) 0 := propagate (add 1419 (c126 s h eq) (add 1035 (c115 s h eq) (add 807 (c67 s h eq) (add 936 (c95 s h eq) (add 1323 (c125 s h eq) (add 825 (c72 s h eq) (add 1011 (c109 s h eq) (add 846 (c77 s h eq) (add 849 (c80 s h eq) (add 852 (c83 s h eq) (add 987 (c104 s h eq) (add 891 (c87 s h eq) (add 1664 (c157 s h eq) (add 1793 (c186 s h eq) (add 1667 (c158 s h eq) (add 1670 (c159 s h eq) (add 1799 (c187 s h eq) (add 1673 (c160 s h eq) (add 1676 (c161 s h eq) (add 1679 (c162 s h eq) (add 1685 (c163 s h eq) (add 1688 (c164 s h eq) (add 1691 (c165 s h eq) (add 1700 (c166 s h eq) (add 1829 (c188 s h eq) (add 1703 (c167 s h eq) (add 1832 (c189 s h eq) (add 1577 (c131 s h eq) (add 2219 (c194 s h eq) (add 1835 (c558 s h eq) (add 1580 (c134 s h eq) (add 1838 (c190 s h eq) (add 2225 (c195 s h eq) (add 1841 (c191 s h eq) (add 1595 (c137 s h eq) (add 1601 (c140 s h eq) (add 1604 (c142 s h eq) (add 1607 (c145 s h eq) (add 1739 (c170 s h eq) (add 1613 (c146 s h eq) (add 1616 (c147 s h eq) (add 1745 (c173 s h eq) (add 1619 (c148 s h eq) (add 1748 (c175 s h eq) (add 1622 (c149 s h eq) (add 1751 (c178 s h eq) (add 1757 (c179 s h eq) (add 1784 (c563 s h eq) (add 1766 (c180 s h eq) (add 1769 (c181 s h eq) (add 1643 (c152 s h eq) (add 1772 (c182 s h eq) (add 1775 (c183 s h eq) (add 1796 (c559 s h eq) (add 1652 (c155 s h eq) (add 1781 (c184 s h eq) (add 1787 (c185 s h eq) (add 1661 (c156 s h eq) (add 1037 (c117 s h eq) (add 809 (c69 s h eq) (add 938 (c97 s h eq) (add 827 (c74 s h eq) (add 2393 (c199 s h eq) (add 848 (c79 s h eq) (add 2387 (c198 s h eq) (add 851 (c82 s h eq) (add 854 (c85 s h eq) (add 1013 (c111 s h eq) (add 989 (c106 s h eq) (add 893 (c88 s h eq) (add 683 (c373 s h eq) (add 605 (c372 s h eq) (add 801 (c594 s h eq) (add 917 (c591 s h eq) (add 1570 (c587 s h eq) (add 1655 (c298 s h eq) (add 1760 (c299 s h eq) (add 1583 (c296 s h eq) (add 1571 (c295 s h eq) (add 1559 (c294 s h eq) (add 857 (c293 s h eq) (add 1032 (c292 s h eq) (add 855 (c291 s h eq) (add 1790 (c288 s h eq) (add 1763 (c286 s h eq) (add 1649 (c272 s h eq) (add 1625 (c271 s h eq) (add 941 (c270 s h eq) (add 833 (c269 s h eq) (add 939 (c268 s h eq) (add 831 (c267 s h eq) (add 587 (c266 s h eq) (add 915 (c403 s h eq) (add 1697 (c418 s h eq) (add 843 (c3 s h) (add 1694 (c8 s h) (add 845 (c378 s h eq) (add 803 (c377 s h eq) (add 497 (c391 s h eq) (add 1034 (c5 s h) (add 722 (c592 s h eq) (add 0 (c338 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c600 : Cut (present s) (2^844 ||| 2^1602) 0 := propagate (add 1419 (c126 s h eq) (add 1035 (c115 s h eq) (add 807 (c67 s h eq) (add 936 (c95 s h eq) (add 1323 (c125 s h eq) (add 825 (c72 s h eq) (add 1011 (c109 s h eq) (add 846 (c77 s h eq) (add 849 (c80 s h eq) (add 852 (c83 s h eq) (add 987 (c104 s h eq) (add 891 (c87 s h eq) (add 801 (c594 s h eq) (add 1570 (c587 s h eq) (add 1032 (c292 s h eq) (add 855 (c291 s h eq) (add 939 (c268 s h eq) (add 831 (c267 s h eq) (add 843 (c382 s h eq) (add 915 (c398 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c601 : Cut (present s) (2^991 ||| 2^1602) 0 := propagate (add 1419 (c126 s h eq) (add 1035 (c115 s h eq) (add 807 (c67 s h eq) (add 936 (c95 s h eq) (add 1323 (c125 s h eq) (add 825 (c72 s h eq) (add 1011 (c109 s h eq) (add 846 (c77 s h eq) (add 849 (c80 s h eq) (add 852 (c83 s h eq) (add 987 (c104 s h eq) (add 891 (c87 s h eq) (add 1037 (c117 s h eq) (add 809 (c69 s h eq) (add 938 (c97 s h eq) (add 827 (c74 s h eq) (add 2393 (c199 s h eq) (add 848 (c79 s h eq) (add 2387 (c198 s h eq) (add 851 (c82 s h eq) (add 854 (c85 s h eq) (add 1013 (c111 s h eq) (add 989 (c106 s h eq) (add 893 (c88 s h eq) (add 801 (c594 s h eq) (add 917 (c591 s h eq) (add 1570 (c587 s h eq) (add 857 (c293 s h eq) (add 1032 (c292 s h eq) (add 855 (c291 s h eq) (add 941 (c270 s h eq) (add 833 (c269 s h eq) (add 939 (c268 s h eq) (add 831 (c267 s h eq) (add 1034 (c361 s h eq) (add 915 (c404 s h eq) (add 843 (c3 s h) (add 845 (c378 s h eq) (add 803 (c377 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c602 : Cut (present s) (2^1015 ||| 2^1602) 0 := propagate (add 1419 (c126 s h eq) (add 1035 (c115 s h eq) (add 807 (c67 s h eq) (add 936 (c95 s h eq) (add 1323 (c125 s h eq) (add 825 (c72 s h eq) (add 1011 (c109 s h eq) (add 846 (c77 s h eq) (add 849 (c80 s h eq) (add 852 (c83 s h eq) (add 987 (c104 s h eq) (add 891 (c87 s h eq) (add 1037 (c117 s h eq) (add 809 (c69 s h eq) (add 938 (c97 s h eq) (add 827 (c74 s h eq) (add 2393 (c199 s h eq) (add 848 (c79 s h eq) (add 2387 (c198 s h eq) (add 851 (c82 s h eq) (add 854 (c85 s h eq) (add 1013 (c111 s h eq) (add 989 (c106 s h eq) (add 893 (c88 s h eq) (add 801 (c594 s h eq) (add 917 (c591 s h eq) (add 1570 (c587 s h eq) (add 1760 (c299 s h eq) (add 857 (c293 s h eq) (add 1032 (c292 s h eq) (add 855 (c291 s h eq) (add 941 (c270 s h eq) (add 833 (c269 s h eq) (add 939 (c268 s h eq) (add 831 (c267 s h eq) (add 1034 (c362 s h eq) (add 1694 (c406 s h eq) (add 1697 (c585 s h eq) (add 915 (c413 s h eq) (add 845 (c414 s h eq) (add 843 (c3 s h) (add 803 (c5 s h) (add 0 (c377 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c603 : Cut (present s) (2^843 ||| 2^1602) (2^1034) := propagate (add 1037 (c117 s h eq) (add 809 (c69 s h eq) (add 938 (c97 s h eq) (add 827 (c74 s h eq) (add 2393 (c199 s h eq) (add 848 (c79 s h eq) (add 2387 (c198 s h eq) (add 851 (c82 s h eq) (add 854 (c85 s h eq) (add 1013 (c111 s h eq) (add 989 (c106 s h eq) (add 893 (c88 s h eq) (add 917 (c591 s h eq) (add 1570 (c587 s h eq) (add 857 (c293 s h eq) (add 941 (c270 s h eq) (add 833 (c269 s h eq) (add 845 (c378 s h eq) (add 803 (c377 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c604 : Cut (present s) (2^676 ||| 2^1602) 0 := propagate (add 1024 (c114 s h eq) (add 898 (c90 s h eq) (add 901 (c91 s h eq) (add 904 (c92 s h eq) (add 1036 (c116 s h eq) (add 1042 (c118 s h eq) (add 1045 (c119 s h eq) (add 919 (c93 s h eq) (add 1048 (c120 s h eq) (add 922 (c94 s h eq) (add 1060 (c121 s h eq) (add 808 (c68 s h eq) (add 937 (c96 s h eq) (add 811 (c70 s h eq) (add 2350 (c196 s h eq) (add 814 (c71 s h eq) (add 943 (c98 s h eq) (add 946 (c99 s h eq) (add 949 (c100 s h eq) (add 952 (c101 s h eq) (add 1081 (c122 s h eq) (add 826 (c73 s h eq) (add 1468 (c127 s h eq) (add 1084 (c123 s h eq) (add 835 (c75 s h eq) (add 2374 (c197 s h eq) (add 838 (c76 s h eq) (add 970 (c102 s h eq) (add 847 (c78 s h eq) (add 976 (c103 s h eq) (add 850 (c81 s h eq) (add 1492 (c128 s h eq) (add 1108 (c124 s h eq) (add 853 (c84 s h eq) (add 988 (c105 s h eq) (add 997 (c107 s h eq) (add 1000 (c108 s h eq) (add 874 (c86 s h eq) (add 1012 (c110 s h eq) (add 1021 (c113 s h eq) (add 1018 (c112 s h eq) (add 895 (c89 s h eq) (add 1419 (c126 s h eq) (add 1035 (c115 s h eq) (add 807 (c67 s h eq) (add 936 (c95 s h eq) (add 1323 (c125 s h eq) (add 825 (c72 s h eq) (add 1011 (c109 s h eq) (add 846 (c77 s h eq) (add 849 (c80 s h eq) (add 852 (c83 s h eq) (add 987 (c104 s h eq) (add 891 (c87 s h eq) (add 1015 (c602 s h eq) (add 991 (c601 s h eq) (add 844 (c600 s h eq) (add 916 (c597 s h eq) (add 856 (c595 s h eq) (add 801 (c594 s h eq) (add 1570 (c587 s h eq) (add 917 (c591 s h eq) (add 1105 (c573 s h eq) (add 994 (c405 s h eq) (add 940 (c360 s h eq) (add 892 (c347 s h eq) (add 802 (c305 s h eq) (add 790 (c304 s h eq) (add 1032 (c292 s h eq) (add 855 (c291 s h eq) (add 1039 (c407 s h eq) (add 832 (c278 s h eq) (add 939 (c268 s h eq) (add 831 (c267 s h eq) (add 587 (c266 s h eq) (add 605 (c372 s h eq) (add 683 (c373 s h eq) (add 880 (c596 s h eq) (add 925 (c598 s h eq) (add 928 (c599 s h eq) (add 1033 (c4 s h) (add 1034 (c363 s h eq) (add 843 (c603 s h eq) (add 915 (c3 s h) (add 497 (c396 s h eq) (add 722 (c412 s h eq) (add 0 (c592 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c605 : Cut (present s) (2^682 ||| 2^1602) 0 := propagate (add 1419 (c126 s h eq) (add 1035 (c115 s h eq) (add 807 (c67 s h eq) (add 936 (c95 s h eq) (add 1323 (c125 s h eq) (add 825 (c72 s h eq) (add 1011 (c109 s h eq) (add 846 (c77 s h eq) (add 849 (c80 s h eq) (add 852 (c83 s h eq) (add 987 (c104 s h eq) (add 891 (c87 s h eq) (add 1024 (c114 s h eq) (add 898 (c90 s h eq) (add 901 (c91 s h eq) (add 904 (c92 s h eq) (add 1036 (c116 s h eq) (add 1042 (c118 s h eq) (add 1045 (c119 s h eq) (add 919 (c93 s h eq) (add 1048 (c120 s h eq) (add 922 (c94 s h eq) (add 1060 (c121 s h eq) (add 808 (c68 s h eq) (add 937 (c96 s h eq) (add 811 (c70 s h eq) (add 2350 (c196 s h eq) (add 814 (c71 s h eq) (add 943 (c98 s h eq) (add 946 (c99 s h eq) (add 949 (c100 s h eq) (add 952 (c101 s h eq) (add 1081 (c122 s h eq) (add 826 (c73 s h eq) (add 1468 (c127 s h eq) (add 1084 (c123 s h eq) (add 835 (c75 s h eq) (add 2374 (c197 s h eq) (add 838 (c76 s h eq) (add 970 (c102 s h eq) (add 847 (c78 s h eq) (add 976 (c103 s h eq) (add 850 (c81 s h eq) (add 1492 (c128 s h eq) (add 1108 (c124 s h eq) (add 853 (c84 s h eq) (add 988 (c105 s h eq) (add 997 (c107 s h eq) (add 1000 (c108 s h eq) (add 874 (c86 s h eq) (add 1012 (c110 s h eq) (add 1021 (c113 s h eq) (add 1018 (c112 s h eq) (add 895 (c89 s h eq) (add 1015 (c602 s h eq) (add 991 (c601 s h eq) (add 844 (c600 s h eq) (add 916 (c597 s h eq) (add 856 (c595 s h eq) (add 801 (c594 s h eq) (add 1570 (c587 s h eq) (add 917 (c591 s h eq) (add 1105 (c573 s h eq) (add 994 (c405 s h eq) (add 940 (c360 s h eq) (add 892 (c347 s h eq) (add 802 (c305 s h eq) (add 790 (c304 s h eq) (add 1032 (c292 s h eq) (add 855 (c291 s h eq) (add 1039 (c407 s h eq) (add 832 (c278 s h eq) (add 939 (c268 s h eq) (add 831 (c267 s h eq) (add 880 (c367 s h eq) (add 843 (c376 s h eq) (add 1033 (c410 s h eq) (add 915 (c3 s h) (add 925 (c402 s h eq) (add 928 (c403 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c606 : Cut (present s) (2^1602) 0 := propagate (add 532 (c25 s h eq) (add 679 (c46 s h eq) (add 685 (c49 s h eq) (add 688 (c52 s h eq) (add 697 (c55 s h eq) (add 1468 (c127 s h eq) (add 592 (c32 s h eq) (add 1492 (c128 s h eq) (add 724 (c62 s h eq) (add 628 (c39 s h eq) (add 490 (c14 s h eq) (add 508 (c18 s h eq) (add 1419 (c126 s h eq) (add 1035 (c115 s h eq) (add 807 (c67 s h eq) (add 936 (c95 s h eq) (add 1323 (c125 s h eq) (add 825 (c72 s h eq) (add 1011 (c109 s h eq) (add 846 (c77 s h eq) (add 849 (c80 s h eq) (add 852 (c83 s h eq) (add 987 (c104 s h eq) (add 891 (c87 s h eq) (add 586 (c264 s h eq) (add 700 (c265 s h eq) (add 831 (c267 s h eq) (add 939 (c268 s h eq) (add 1570 (c587 s h eq) (add 855 (c291 s h eq) (add 1032 (c292 s h eq) (add 917 (c591 s h eq) (add 1105 (c573 s h eq) (add 496 (c578 s h eq) (add 721 (c582 s h eq) (add 801 (c594 s h eq) (add 676 (c604 s h eq) (add 682 (c605 s h eq) (add 604 (c1 s h) (add 915 (c394 s h eq) (add 843 (c3 s h) (add 1034 (c384 s h eq) (add 0 (c603 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c607 : Cut (present s) (2^1569) 0 := propagate (add 1654 (c230 s h eq) (add 1790 (c243 s h eq) (add 0 (c566 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c608 : Cut (present s) (2^790) 0 := propagate (add 1602 (c606 s h eq) (add 1575 (c129 s h eq) (add 1578 (c132 s h eq) (add 1569 (c607 s h eq) (add 1593 (c135 s h eq) (add 1599 (c138 s h eq) (add 1653 (c564 s h eq) (add 1605 (c143 s h eq) (add 1737 (c168 s h eq) (add 1743 (c171 s h eq) (add 1746 (c174 s h eq) (add 2133 (c193 s h eq) (add 1749 (c176 s h eq) (add 1641 (c150 s h eq) (add 2037 (c192 s h eq) (add 1650 (c153 s h eq) (add 1557 (c210 s h eq) (add 1581 (c261 s h eq) (add 1647 (c457 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c609 : Cut (present s) (2^1558) 0 := propagate (add 1602 (c606 s h eq) (add 1575 (c129 s h eq) (add 1578 (c132 s h eq) (add 1569 (c607 s h eq) (add 1593 (c135 s h eq) (add 1599 (c138 s h eq) (add 1653 (c564 s h eq) (add 1605 (c143 s h eq) (add 1737 (c168 s h eq) (add 1743 (c171 s h eq) (add 1746 (c174 s h eq) (add 2133 (c193 s h eq) (add 1749 (c176 s h eq) (add 1641 (c150 s h eq) (add 2037 (c192 s h eq) (add 1650 (c153 s h eq) (add 1557 (c200 s h eq) (add 1581 (c246 s h eq) (add 1647 (c448 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c610 : Cut (present s) (2^1648) 0 := propagate (add 1602 (c606 s h eq) (add 1575 (c129 s h eq) (add 1578 (c132 s h eq) (add 1569 (c607 s h eq) (add 1593 (c135 s h eq) (add 1599 (c138 s h eq) (add 1653 (c564 s h eq) (add 1605 (c143 s h eq) (add 1737 (c168 s h eq) (add 1743 (c171 s h eq) (add 1746 (c174 s h eq) (add 2133 (c193 s h eq) (add 1749 (c176 s h eq) (add 1641 (c150 s h eq) (add 2037 (c192 s h eq) (add 1650 (c153 s h eq) (add 1557 (c202 s h eq) (add 1581 (c248 s h eq) (add 1647 (c449 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c611 : Cut (present s) (2^1654) 0 := propagate (add 1602 (c606 s h eq) (add 1575 (c129 s h eq) (add 1578 (c132 s h eq) (add 1569 (c607 s h eq) (add 1593 (c135 s h eq) (add 1599 (c138 s h eq) (add 1653 (c564 s h eq) (add 1605 (c143 s h eq) (add 1737 (c168 s h eq) (add 1743 (c171 s h eq) (add 1746 (c174 s h eq) (add 2133 (c193 s h eq) (add 1749 (c176 s h eq) (add 1641 (c150 s h eq) (add 2037 (c192 s h eq) (add 1650 (c153 s h eq) (add 1557 (c203 s h eq) (add 1581 (c249 s h eq) (add 1647 (c450 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c612 : Cut (present s) (2^1571) 0 := propagate (add 1654 (c611 s h eq) (add 1648 (c610 s h eq) (add 0 (c569 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c613 : Cut (present s) (2^802) 0 := propagate (add 1654 (c611 s h eq) (add 1648 (c610 s h eq) (add 1576 (c130 s h eq) (add 1579 (c133 s h eq) (add 2350 (c196 s h eq) (add 1558 (c609 s h eq) (add 1594 (c136 s h eq) (add 1600 (c139 s h eq) (add 1603 (c141 s h eq) (add 1606 (c144 s h eq) (add 2374 (c197 s h eq) (add 1738 (c169 s h eq) (add 1744 (c172 s h eq) (add 1582 (c557 s h eq) (add 1750 (c177 s h eq) (add 1642 (c151 s h eq) (add 1651 (c154 s h eq) (add 1570 (c305 s h eq) (add 1747 (c467 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c614 : Cut (present s) (2^832) 0 := propagate (add 1654 (c611 s h eq) (add 1648 (c610 s h eq) (add 1576 (c130 s h eq) (add 1579 (c133 s h eq) (add 2350 (c196 s h eq) (add 1558 (c609 s h eq) (add 1594 (c136 s h eq) (add 1600 (c139 s h eq) (add 1603 (c141 s h eq) (add 1606 (c144 s h eq) (add 2374 (c197 s h eq) (add 1738 (c169 s h eq) (add 1744 (c172 s h eq) (add 1582 (c557 s h eq) (add 1750 (c177 s h eq) (add 1642 (c151 s h eq) (add 1651 (c154 s h eq) (add 1570 (c306 s h eq) (add 1747 (c468 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c615 : Cut (present s) (2^676 ||| 2^1032 ||| 2^1747 ||| 2^1763) 0 := propagate (add 1650 (c153 s h eq) (add 1641 (c150 s h eq) (add 1749 (c176 s h eq) (add 1746 (c174 s h eq) (add 1743 (c171 s h eq) (add 1737 (c168 s h eq) (add 1605 (c143 s h eq) (add 1653 (c564 s h eq) (add 1599 (c138 s h eq) (add 1593 (c135 s h eq) (add 1569 (c607 s h eq) (add 1578 (c132 s h eq) (add 1575 (c129 s h eq) (add 1654 (c611 s h eq) (add 1602 (c606 s h eq) (add 513 (c21 s h eq) (add 516 (c22 s h eq) (add 519 (c23 s h eq) (add 1419 (c126 s h eq) (add 651 (c44 s h eq) (add 531 (c24 s h eq) (add 534 (c27 s h eq) (add 537 (c28 s h eq) (add 678 (c45 s h eq) (add 423 (c9 s h eq) (add 552 (c29 s h eq) (add 1323 (c125 s h eq) (add 555 (c30 s h eq) (add 684 (c48 s h eq) (add 687 (c51 s h eq) (add 696 (c54 s h eq) (add 441 (c10 s h eq) (add 702 (c57 s h eq) (add 447 (c11 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 711 (c60 s h eq) (add 459 (c12 s h eq) (add 591 (c31 s h eq) (add 594 (c34 s h eq) (add 723 (c61 s h eq) (add 2133 (c193 s h eq) (add 597 (c35 s h eq) (add 726 (c64 s h eq) (add 729 (c65 s h eq) (add 735 (c66 s h eq) (add 612 (c36 s h eq) (add 615 (c37 s h eq) (add 489 (c13 s h eq) (add 498 (c16 s h eq) (add 627 (c38 s h eq) (add 2037 (c192 s h eq) (add 501 (c17 s h eq) (add 630 (c41 s h eq) (add 633 (c42 s h eq) (add 639 (c43 s h eq) (add 510 (c20 s h eq) (add 417 (c512 s h eq) (add 587 (c371 s h eq) (add 605 (c372 s h eq) (add 683 (c373 s h eq) (add 1790 (c225 s h eq) (add 1557 (c565 s h eq) (add 1581 (c262 s h eq) (add 1647 (c6 s h) (add 497 (c525 s h eq) (add 722 (c592 s h eq) (add 648 (c529 s h eq) (add 720 (c509 s h eq) (add 636 (c504 s h eq) (add 543 (c456 s h eq) (add 540 (c455 s h eq) (add 507 (c454 s h eq) (add 495 (c453 s h eq) (add 405 (c452 s h eq) (add 732 (c522 s h eq) (add 699 (c531 s h eq) (add 681 (c530 s h eq) (add 603 (c528 s h eq) (add 585 (c527 s h eq) (add 675 (c349 s h eq) (add 609 (c539 s h eq) (add 606 (c544 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c616 : Cut (present s) (2^676 ||| 2^1032 ||| 2^1747) 0 := propagate (add 1650 (c153 s h eq) (add 1641 (c150 s h eq) (add 1749 (c176 s h eq) (add 1746 (c174 s h eq) (add 1743 (c171 s h eq) (add 1737 (c168 s h eq) (add 1605 (c143 s h eq) (add 1653 (c564 s h eq) (add 1599 (c138 s h eq) (add 1593 (c135 s h eq) (add 1569 (c607 s h eq) (add 1578 (c132 s h eq) (add 1575 (c129 s h eq) (add 1654 (c611 s h eq) (add 1602 (c606 s h eq) (add 1664 (c157 s h eq) (add 1793 (c186 s h eq) (add 1667 (c158 s h eq) (add 1670 (c159 s h eq) (add 1799 (c187 s h eq) (add 1673 (c160 s h eq) (add 1676 (c161 s h eq) (add 1679 (c162 s h eq) (add 1685 (c163 s h eq) (add 1688 (c164 s h eq) (add 1691 (c165 s h eq) (add 1571 (c612 s h eq) (add 1700 (c166 s h eq) (add 1829 (c188 s h eq) (add 1703 (c167 s h eq) (add 1832 (c189 s h eq) (add 1577 (c131 s h eq) (add 2219 (c194 s h eq) (add 1835 (c558 s h eq) (add 1580 (c134 s h eq) (add 1838 (c190 s h eq) (add 2225 (c195 s h eq) (add 1841 (c191 s h eq) (add 1595 (c137 s h eq) (add 1601 (c140 s h eq) (add 1604 (c142 s h eq) (add 1607 (c145 s h eq) (add 1739 (c170 s h eq) (add 1613 (c146 s h eq) (add 1616 (c147 s h eq) (add 1745 (c173 s h eq) (add 2387 (c198 s h eq) (add 1619 (c148 s h eq) (add 1748 (c175 s h eq) (add 1622 (c149 s h eq) (add 1751 (c178 s h eq) (add 2393 (c199 s h eq) (add 1757 (c179 s h eq) (add 1784 (c563 s h eq) (add 1766 (c180 s h eq) (add 1769 (c181 s h eq) (add 1643 (c152 s h eq) (add 1772 (c182 s h eq) (add 1775 (c183 s h eq) (add 1796 (c559 s h eq) (add 1652 (c155 s h eq) (add 1781 (c184 s h eq) (add 1787 (c185 s h eq) (add 1661 (c156 s h eq) (add 513 (c21 s h eq) (add 516 (c22 s h eq) (add 519 (c23 s h eq) (add 1419 (c126 s h eq) (add 651 (c44 s h eq) (add 531 (c24 s h eq) (add 534 (c27 s h eq) (add 537 (c28 s h eq) (add 678 (c45 s h eq) (add 423 (c9 s h eq) (add 552 (c29 s h eq) (add 1323 (c125 s h eq) (add 555 (c30 s h eq) (add 684 (c48 s h eq) (add 687 (c51 s h eq) (add 696 (c54 s h eq) (add 441 (c10 s h eq) (add 702 (c57 s h eq) (add 447 (c11 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 711 (c60 s h eq) (add 459 (c12 s h eq) (add 591 (c31 s h eq) (add 594 (c34 s h eq) (add 723 (c61 s h eq) (add 2133 (c193 s h eq) (add 597 (c35 s h eq) (add 726 (c64 s h eq) (add 729 (c65 s h eq) (add 735 (c66 s h eq) (add 612 (c36 s h eq) (add 615 (c37 s h eq) (add 489 (c13 s h eq) (add 498 (c16 s h eq) (add 627 (c38 s h eq) (add 2037 (c192 s h eq) (add 501 (c17 s h eq) (add 630 (c41 s h eq) (add 633 (c42 s h eq) (add 639 (c43 s h eq) (add 510 (c20 s h eq) (add 587 (c371 s h eq) (add 605 (c372 s h eq) (add 683 (c373 s h eq) (add 1790 (c225 s h eq) (add 1557 (c565 s h eq) (add 1581 (c262 s h eq) (add 1647 (c6 s h) (add 497 (c525 s h eq) (add 722 (c592 s h eq) (add 648 (c529 s h eq) (add 720 (c509 s h eq) (add 636 (c504 s h eq) (add 1583 (c465 s h eq) (add 1694 (c462 s h eq) (add 1655 (c461 s h eq) (add 1649 (c460 s h eq) (add 543 (c456 s h eq) (add 540 (c455 s h eq) (add 507 (c454 s h eq) (add 495 (c453 s h eq) (add 405 (c452 s h eq) (add 1559 (c451 s h eq) (add 732 (c522 s h eq) (add 1697 (c221 s h eq) (add 1625 (c219 s h eq) (add 699 (c531 s h eq) (add 681 (c530 s h eq) (add 603 (c528 s h eq) (add 585 (c527 s h eq) (add 675 (c349 s h eq) (add 417 (c512 s h eq) (add 1763 (c615 s h eq) (add 1760 (c8 s h) (add 606 (c469 s h eq) (add 609 (c0 s h) (add 0 (c533 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c617 : Cut (present s) (2^676 ||| 2^801 ||| 2^1747 ||| 2^1760) 0 := propagate (add 1650 (c153 s h eq) (add 1641 (c150 s h eq) (add 1749 (c176 s h eq) (add 1746 (c174 s h eq) (add 1743 (c171 s h eq) (add 1737 (c168 s h eq) (add 1605 (c143 s h eq) (add 1653 (c564 s h eq) (add 1599 (c138 s h eq) (add 1593 (c135 s h eq) (add 1569 (c607 s h eq) (add 1578 (c132 s h eq) (add 1575 (c129 s h eq) (add 1654 (c611 s h eq) (add 1602 (c606 s h eq) (add 513 (c21 s h eq) (add 516 (c22 s h eq) (add 519 (c23 s h eq) (add 1419 (c126 s h eq) (add 651 (c44 s h eq) (add 531 (c24 s h eq) (add 534 (c27 s h eq) (add 537 (c28 s h eq) (add 678 (c45 s h eq) (add 423 (c9 s h eq) (add 552 (c29 s h eq) (add 1323 (c125 s h eq) (add 555 (c30 s h eq) (add 684 (c48 s h eq) (add 687 (c51 s h eq) (add 696 (c54 s h eq) (add 441 (c10 s h eq) (add 702 (c57 s h eq) (add 447 (c11 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 711 (c60 s h eq) (add 459 (c12 s h eq) (add 591 (c31 s h eq) (add 594 (c34 s h eq) (add 723 (c61 s h eq) (add 2133 (c193 s h eq) (add 597 (c35 s h eq) (add 726 (c64 s h eq) (add 729 (c65 s h eq) (add 735 (c66 s h eq) (add 612 (c36 s h eq) (add 615 (c37 s h eq) (add 489 (c13 s h eq) (add 498 (c16 s h eq) (add 627 (c38 s h eq) (add 2037 (c192 s h eq) (add 501 (c17 s h eq) (add 630 (c41 s h eq) (add 633 (c42 s h eq) (add 639 (c43 s h eq) (add 510 (c20 s h eq) (add 587 (c371 s h eq) (add 605 (c372 s h eq) (add 683 (c373 s h eq) (add 1790 (c225 s h eq) (add 1557 (c565 s h eq) (add 1581 (c262 s h eq) (add 1647 (c6 s h) (add 497 (c525 s h eq) (add 722 (c592 s h eq) (add 648 (c529 s h eq) (add 720 (c509 s h eq) (add 636 (c504 s h eq) (add 543 (c456 s h eq) (add 540 (c455 s h eq) (add 507 (c454 s h eq) (add 495 (c453 s h eq) (add 405 (c452 s h eq) (add 732 (c522 s h eq) (add 699 (c531 s h eq) (add 681 (c530 s h eq) (add 603 (c528 s h eq) (add 585 (c527 s h eq) (add 675 (c349 s h eq) (add 606 (c469 s h eq) (add 417 (c510 s h eq) (add 609 (c532 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c618 : Cut (present s) (2^676 ||| 2^856 ||| 2^1747) 0 := propagate (add 1654 (c611 s h eq) (add 1602 (c606 s h eq) (add 1575 (c129 s h eq) (add 1578 (c132 s h eq) (add 1569 (c607 s h eq) (add 1593 (c135 s h eq) (add 1599 (c138 s h eq) (add 1653 (c564 s h eq) (add 1605 (c143 s h eq) (add 1737 (c168 s h eq) (add 1743 (c171 s h eq) (add 1746 (c174 s h eq) (add 1749 (c176 s h eq) (add 1641 (c150 s h eq) (add 1650 (c153 s h eq) (add 1035 (c115 s h eq) (add 807 (c67 s h eq) (add 936 (c95 s h eq) (add 825 (c72 s h eq) (add 1011 (c109 s h eq) (add 846 (c77 s h eq) (add 849 (c80 s h eq) (add 852 (c83 s h eq) (add 987 (c104 s h eq) (add 891 (c87 s h eq) (add 1664 (c157 s h eq) (add 1793 (c186 s h eq) (add 1667 (c158 s h eq) (add 1670 (c159 s h eq) (add 1799 (c187 s h eq) (add 1673 (c160 s h eq) (add 1676 (c161 s h eq) (add 1679 (c162 s h eq) (add 1685 (c163 s h eq) (add 1688 (c164 s h eq) (add 1691 (c165 s h eq) (add 1571 (c612 s h eq) (add 1700 (c166 s h eq) (add 1829 (c188 s h eq) (add 1703 (c167 s h eq) (add 1832 (c189 s h eq) (add 1577 (c131 s h eq) (add 2219 (c194 s h eq) (add 1835 (c558 s h eq) (add 1580 (c134 s h eq) (add 1838 (c190 s h eq) (add 2225 (c195 s h eq) (add 1841 (c191 s h eq) (add 1595 (c137 s h eq) (add 1601 (c140 s h eq) (add 1604 (c142 s h eq) (add 1607 (c145 s h eq) (add 1739 (c170 s h eq) (add 1613 (c146 s h eq) (add 1616 (c147 s h eq) (add 1745 (c173 s h eq) (add 2387 (c198 s h eq) (add 1619 (c148 s h eq) (add 1748 (c175 s h eq) (add 1622 (c149 s h eq) (add 1751 (c178 s h eq) (add 2393 (c199 s h eq) (add 1757 (c179 s h eq) (add 1784 (c563 s h eq) (add 1766 (c180 s h eq) (add 1769 (c181 s h eq) (add 1643 (c152 s h eq) (add 1772 (c182 s h eq) (add 1775 (c183 s h eq) (add 1796 (c559 s h eq) (add 1652 (c155 s h eq) (add 1781 (c184 s h eq) (add 1787 (c185 s h eq) (add 1661 (c156 s h eq) (add 513 (c21 s h eq) (add 516 (c22 s h eq) (add 519 (c23 s h eq) (add 1419 (c126 s h eq) (add 651 (c44 s h eq) (add 531 (c24 s h eq) (add 534 (c27 s h eq) (add 537 (c28 s h eq) (add 678 (c45 s h eq) (add 423 (c9 s h eq) (add 552 (c29 s h eq) (add 1323 (c125 s h eq) (add 555 (c30 s h eq) (add 684 (c48 s h eq) (add 687 (c51 s h eq) (add 696 (c54 s h eq) (add 441 (c10 s h eq) (add 702 (c57 s h eq) (add 447 (c11 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 711 (c60 s h eq) (add 459 (c12 s h eq) (add 591 (c31 s h eq) (add 594 (c34 s h eq) (add 723 (c61 s h eq) (add 2133 (c193 s h eq) (add 597 (c35 s h eq) (add 726 (c64 s h eq) (add 729 (c65 s h eq) (add 735 (c66 s h eq) (add 612 (c36 s h eq) (add 615 (c37 s h eq) (add 489 (c13 s h eq) (add 498 (c16 s h eq) (add 627 (c38 s h eq) (add 2037 (c192 s h eq) (add 501 (c17 s h eq) (add 630 (c41 s h eq) (add 633 (c42 s h eq) (add 639 (c43 s h eq) (add 510 (c20 s h eq) (add 699 (c531 s h eq) (add 681 (c530 s h eq) (add 603 (c528 s h eq) (add 585 (c527 s h eq) (add 855 (c526 s h eq) (add 683 (c373 s h eq) (add 605 (c372 s h eq) (add 587 (c371 s h eq) (add 675 (c349 s h eq) (add 915 (c399 s h eq) (add 843 (c383 s h eq) (add 831 (c215 s h eq) (add 939 (c216 s h eq) (add 1625 (c219 s h eq) (add 1697 (c221 s h eq) (add 1790 (c225 s h eq) (add 1581 (c262 s h eq) (add 732 (c522 s h eq) (add 1557 (c565 s h eq) (add 1647 (c6 s h) (add 1559 (c451 s h eq) (add 405 (c452 s h eq) (add 495 (c453 s h eq) (add 507 (c454 s h eq) (add 540 (c455 s h eq) (add 543 (c456 s h eq) (add 1649 (c460 s h eq) (add 1655 (c461 s h eq) (add 1694 (c462 s h eq) (add 497 (c525 s h eq) (add 1583 (c465 s h eq) (add 722 (c592 s h eq) (add 636 (c504 s h eq) (add 720 (c509 s h eq) (add 648 (c529 s h eq) (add 1032 (c616 s h eq) (add 801 (c3 s h) (add 1760 (c617 s h eq) (add 1763 (c8 s h) (add 609 (c539 s h eq) (add 606 (c543 s h eq) (add 417 (c541 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c619 : Cut (present s) (2^1570) 0 := propagate (add 1602 (c606 s h eq) (add 1575 (c129 s h eq) (add 1578 (c132 s h eq) (add 1569 (c607 s h eq) (add 1593 (c135 s h eq) (add 1599 (c138 s h eq) (add 1653 (c564 s h eq) (add 1605 (c143 s h eq) (add 1737 (c168 s h eq) (add 1743 (c171 s h eq) (add 1746 (c174 s h eq) (add 2133 (c193 s h eq) (add 1749 (c176 s h eq) (add 1641 (c150 s h eq) (add 2037 (c192 s h eq) (add 1650 (c153 s h eq) (add 1664 (c157 s h eq) (add 1793 (c186 s h eq) (add 1667 (c158 s h eq) (add 1670 (c159 s h eq) (add 1799 (c187 s h eq) (add 1673 (c160 s h eq) (add 1676 (c161 s h eq) (add 1679 (c162 s h eq) (add 1685 (c163 s h eq) (add 1688 (c164 s h eq) (add 1691 (c165 s h eq) (add 1571 (c612 s h eq) (add 1700 (c166 s h eq) (add 1829 (c188 s h eq) (add 1703 (c167 s h eq) (add 1832 (c189 s h eq) (add 1577 (c131 s h eq) (add 2219 (c194 s h eq) (add 1835 (c558 s h eq) (add 1580 (c134 s h eq) (add 1838 (c190 s h eq) (add 2225 (c195 s h eq) (add 1841 (c191 s h eq) (add 1595 (c137 s h eq) (add 1601 (c140 s h eq) (add 1604 (c142 s h eq) (add 1607 (c145 s h eq) (add 1739 (c170 s h eq) (add 1613 (c146 s h eq) (add 1616 (c147 s h eq) (add 1745 (c173 s h eq) (add 2387 (c198 s h eq) (add 1619 (c148 s h eq) (add 1748 (c175 s h eq) (add 1622 (c149 s h eq) (add 1751 (c178 s h eq) (add 2393 (c199 s h eq) (add 1757 (c179 s h eq) (add 1784 (c563 s h eq) (add 1766 (c180 s h eq) (add 1769 (c181 s h eq) (add 1643 (c152 s h eq) (add 1772 (c182 s h eq) (add 1775 (c183 s h eq) (add 1796 (c559 s h eq) (add 1652 (c155 s h eq) (add 1781 (c184 s h eq) (add 1787 (c185 s h eq) (add 1661 (c156 s h eq) (add 1557 (c201 s h eq) (add 1581 (c247 s h eq) (add 1559 (c294 s h eq) (add 1583 (c296 s h eq) (add 1625 (c297 s h eq) (add 1760 (c299 s h eq) (add 1763 (c300 s h eq) (add 1790 (c301 s h eq) (add 1647 (c6 s h) (add 1649 (c460 s h eq) (add 1655 (c461 s h eq) (add 1694 (c462 s h eq) (add 1697 (c463 s h eq) (add 0 (c8 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c620 : Cut (present s) 0 (2^1747) := propagate (add 1570 (c619 s h eq) (add 1651 (c154 s h eq) (add 1642 (c151 s h eq) (add 1750 (c177 s h eq) (add 1582 (c557 s h eq) (add 1744 (c172 s h eq) (add 1738 (c169 s h eq) (add 2374 (c197 s h eq) (add 1606 (c144 s h eq) (add 1603 (c141 s h eq) (add 1600 (c139 s h eq) (add 1594 (c136 s h eq) (add 1558 (c609 s h eq) (add 2350 (c196 s h eq) (add 1579 (c133 s h eq) (add 1576 (c130 s h eq) (add 1648 (c610 s h eq) (add 1654 (c611 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c621 : Cut (present s) (2^586) 0 := propagate (add 1747 (c620 s h eq) (add 0 (c211 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c622 : Cut (present s) (2^587) 0 := propagate (add 1747 (c620 s h eq) (add 0 (c213 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c623 : Cut (present s) (2^701) 0 := propagate (add 1747 (c620 s h eq) (add 0 (c214 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c624 : Cut (present s) (2^831) 0 := propagate (add 1747 (c620 s h eq) (add 0 (c215 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c625 : Cut (present s) (2^939) 0 := propagate (add 1747 (c620 s h eq) (add 0 (c216 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c626 : Cut (present s) (2^833) 0 := propagate (add 1747 (c620 s h eq) (add 0 (c217 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c627 : Cut (present s) (2^1625) 0 := propagate (add 1747 (c620 s h eq) (add 0 (c219 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c628 : Cut (present s) (2^1697) 0 := propagate (add 1747 (c620 s h eq) (add 0 (c221 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c629 : Cut (present s) (2^1790) 0 := propagate (add 1747 (c620 s h eq) (add 0 (c225 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c630 : Cut (present s) (2^585) 0 := propagate (add 1747 (c620 s h eq) (add 0 (c466 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c631 : Cut (present s) (2^732) 0 := propagate (add 1747 (c620 s h eq) (add 0 (c522 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c632 : Cut (present s) (2^1581) 0 := propagate (add 1790 (c629 s h eq) (add 0 (c567 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c633 : Cut (present s) (2^1557) 0 := propagate (add 1790 (c629 s h eq) (add 1654 (c611 s h eq) (add 0 (c565 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c634 : Cut (present s) 0 (2^1647) := propagate (add 1581 (c632 s h eq) (add 1650 (c153 s h eq) (add 2037 (c192 s h eq) (add 1641 (c150 s h eq) (add 1749 (c176 s h eq) (add 2133 (c193 s h eq) (add 1746 (c174 s h eq) (add 1743 (c171 s h eq) (add 1737 (c168 s h eq) (add 1605 (c143 s h eq) (add 1653 (c564 s h eq) (add 1599 (c138 s h eq) (add 1593 (c135 s h eq) (add 1569 (c607 s h eq) (add 1578 (c132 s h eq) (add 1575 (c129 s h eq) (add 1557 (c633 s h eq) (add 1602 (c606 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c635 : Cut (present s) (2^700) 0 := propagate (add 1747 (c620 s h eq) (add 0 (c212 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c636 : Cut (present s) (2^1559) 0 := propagate (add 1647 (c634 s h eq) (add 0 (c451 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c637 : Cut (present s) (2^405) 0 := propagate (add 1647 (c634 s h eq) (add 0 (c452 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c638 : Cut (present s) (2^495) 0 := propagate (add 1647 (c634 s h eq) (add 0 (c453 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c639 : Cut (present s) (2^507) 0 := propagate (add 1647 (c634 s h eq) (add 0 (c454 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c640 : Cut (present s) (2^540) 0 := propagate (add 1647 (c634 s h eq) (add 0 (c455 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c641 : Cut (present s) (2^543) 0 := propagate (add 1647 (c634 s h eq) (add 0 (c456 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c642 : Cut (present s) (2^682) 0 := propagate (add 1647 (c634 s h eq) (add 0 (c458 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c643 : Cut (present s) (2^1649) 0 := propagate (add 1647 (c634 s h eq) (add 0 (c460 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c644 : Cut (present s) (2^1655) 0 := propagate (add 1647 (c634 s h eq) (add 0 (c461 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c645 : Cut (present s) (2^1694) 0 := propagate (add 1647 (c634 s h eq) (add 0 (c462 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c646 : Cut (present s) (2^683) 0 := propagate (add 1647 (c634 s h eq) (add 0 (c472 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c647 : Cut (present s) (2^699) 0 := propagate (add 1647 (c634 s h eq) (add 0 (c508 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c648 : Cut (present s) (2^1583) 0 := propagate (add 1647 (c634 s h eq) (add 1747 (c620 s h eq) (add 0 (c465 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c649 : Cut (present s) (2^604 ||| 2^856) 0 := propagate (add 1664 (c157 s h eq) (add 1793 (c186 s h eq) (add 1667 (c158 s h eq) (add 1694 (c645 s h eq) (add 1670 (c159 s h eq) (add 1799 (c187 s h eq) (add 1673 (c160 s h eq) (add 1676 (c161 s h eq) (add 1679 (c162 s h eq) (add 1685 (c163 s h eq) (add 1649 (c643 s h eq) (add 1688 (c164 s h eq) (add 1691 (c165 s h eq) (add 1571 (c612 s h eq) (add 1655 (c644 s h eq) (add 1625 (c627 s h eq) (add 1700 (c166 s h eq) (add 1829 (c188 s h eq) (add 1703 (c167 s h eq) (add 1832 (c189 s h eq) (add 1577 (c131 s h eq) (add 2219 (c194 s h eq) (add 1835 (c558 s h eq) (add 1580 (c134 s h eq) (add 1838 (c190 s h eq) (add 1583 (c648 s h eq) (add 2225 (c195 s h eq) (add 1841 (c191 s h eq) (add 1595 (c137 s h eq) (add 1601 (c140 s h eq) (add 1604 (c142 s h eq) (add 1607 (c145 s h eq) (add 1739 (c170 s h eq) (add 1613 (c146 s h eq) (add 1616 (c147 s h eq) (add 1745 (c173 s h eq) (add 2387 (c198 s h eq) (add 1619 (c148 s h eq) (add 1748 (c175 s h eq) (add 1622 (c149 s h eq) (add 1751 (c178 s h eq) (add 2393 (c199 s h eq) (add 1559 (c636 s h eq) (add 1757 (c179 s h eq) (add 1790 (c629 s h eq) (add 1784 (c563 s h eq) (add 1766 (c180 s h eq) (add 1769 (c181 s h eq) (add 1643 (c152 s h eq) (add 1772 (c182 s h eq) (add 1775 (c183 s h eq) (add 1796 (c559 s h eq) (add 1652 (c155 s h eq) (add 1781 (c184 s h eq) (add 1697 (c628 s h eq) (add 1787 (c185 s h eq) (add 1661 (c156 s h eq) (add 513 (c21 s h eq) (add 516 (c22 s h eq) (add 519 (c23 s h eq) (add 507 (c639 s h eq) (add 651 (c44 s h eq) (add 531 (c24 s h eq) (add 405 (c637 s h eq) (add 534 (c27 s h eq) (add 537 (c28 s h eq) (add 540 (c640 s h eq) (add 543 (c641 s h eq) (add 678 (c45 s h eq) (add 423 (c9 s h eq) (add 552 (c29 s h eq) (add 732 (c631 s h eq) (add 555 (c30 s h eq) (add 684 (c48 s h eq) (add 687 (c51 s h eq) (add 696 (c54 s h eq) (add 441 (c10 s h eq) (add 699 (c647 s h eq) (add 702 (c57 s h eq) (add 447 (c11 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 711 (c60 s h eq) (add 585 (c630 s h eq) (add 459 (c12 s h eq) (add 591 (c31 s h eq) (add 594 (c34 s h eq) (add 723 (c61 s h eq) (add 2133 (c193 s h eq) (add 597 (c35 s h eq) (add 726 (c64 s h eq) (add 729 (c65 s h eq) (add 735 (c66 s h eq) (add 612 (c36 s h eq) (add 615 (c37 s h eq) (add 489 (c13 s h eq) (add 495 (c638 s h eq) (add 498 (c16 s h eq) (add 627 (c38 s h eq) (add 2037 (c192 s h eq) (add 501 (c17 s h eq) (add 630 (c41 s h eq) (add 633 (c42 s h eq) (add 639 (c43 s h eq) (add 510 (c20 s h eq) (add 939 (c625 s h eq) (add 1419 (c126 s h eq) (add 1035 (c115 s h eq) (add 831 (c624 s h eq) (add 807 (c67 s h eq) (add 936 (c95 s h eq) (add 1323 (c125 s h eq) (add 825 (c72 s h eq) (add 1011 (c109 s h eq) (add 846 (c77 s h eq) (add 849 (c80 s h eq) (add 852 (c83 s h eq) (add 987 (c104 s h eq) (add 891 (c87 s h eq) (add 915 (c399 s h eq) (add 843 (c383 s h eq) (add 801 (c309 s h eq) (add 675 (c348 s h eq) (add 417 (c515 s h eq) (add 603 (c516 s h eq) (add 606 (c517 s h eq) (add 609 (c518 s h eq) (add 648 (c520 s h eq) (add 681 (c521 s h eq) (add 1763 (c535 s h eq) (add 1760 (c8 s h) (add 636 (c519 s h eq) (add 720 (c0 s h) (add 855 (c523 s h eq) (add 1032 (c524 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c650 : Cut (present s) (2^721) 0 := propagate (add 1647 (c634 s h eq) (add 0 (c459 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c651 : Cut (present s) (2^856) 0 := propagate (add 1747 (c620 s h eq) (add 532 (c25 s h eq) (add 700 (c635 s h eq) (add 679 (c46 s h eq) (add 685 (c49 s h eq) (add 688 (c52 s h eq) (add 697 (c55 s h eq) (add 1468 (c127 s h eq) (add 721 (c650 s h eq) (add 682 (c642 s h eq) (add 592 (c32 s h eq) (add 586 (c621 s h eq) (add 1492 (c128 s h eq) (add 724 (c62 s h eq) (add 628 (c39 s h eq) (add 490 (c14 s h eq) (add 508 (c18 s h eq) (add 496 (c473 s h eq) (add 676 (c618 s h eq) (add 604 (c649 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c652 : Cut (present s) (2^880) 0 := propagate (add 1664 (c157 s h eq) (add 1793 (c186 s h eq) (add 1667 (c158 s h eq) (add 1694 (c645 s h eq) (add 1670 (c159 s h eq) (add 1799 (c187 s h eq) (add 1673 (c160 s h eq) (add 1676 (c161 s h eq) (add 1679 (c162 s h eq) (add 1685 (c163 s h eq) (add 1649 (c643 s h eq) (add 1688 (c164 s h eq) (add 1691 (c165 s h eq) (add 1571 (c612 s h eq) (add 1655 (c644 s h eq) (add 1625 (c627 s h eq) (add 1700 (c166 s h eq) (add 1829 (c188 s h eq) (add 1703 (c167 s h eq) (add 1832 (c189 s h eq) (add 1577 (c131 s h eq) (add 1835 (c558 s h eq) (add 1580 (c134 s h eq) (add 1838 (c190 s h eq) (add 1583 (c648 s h eq) (add 1841 (c191 s h eq) (add 1595 (c137 s h eq) (add 1601 (c140 s h eq) (add 1604 (c142 s h eq) (add 1607 (c145 s h eq) (add 1739 (c170 s h eq) (add 1613 (c146 s h eq) (add 1616 (c147 s h eq) (add 1745 (c173 s h eq) (add 2387 (c198 s h eq) (add 1619 (c148 s h eq) (add 1748 (c175 s h eq) (add 1622 (c149 s h eq) (add 1751 (c178 s h eq) (add 2393 (c199 s h eq) (add 1559 (c636 s h eq) (add 1757 (c179 s h eq) (add 1790 (c629 s h eq) (add 1784 (c563 s h eq) (add 1766 (c180 s h eq) (add 1769 (c181 s h eq) (add 1643 (c152 s h eq) (add 1772 (c182 s h eq) (add 1775 (c183 s h eq) (add 1796 (c559 s h eq) (add 1652 (c155 s h eq) (add 1781 (c184 s h eq) (add 1697 (c628 s h eq) (add 1787 (c185 s h eq) (add 1661 (c156 s h eq) (add 532 (c25 s h eq) (add 700 (c635 s h eq) (add 679 (c46 s h eq) (add 685 (c49 s h eq) (add 688 (c52 s h eq) (add 697 (c55 s h eq) (add 1468 (c127 s h eq) (add 721 (c650 s h eq) (add 682 (c642 s h eq) (add 592 (c32 s h eq) (add 586 (c621 s h eq) (add 1492 (c128 s h eq) (add 724 (c62 s h eq) (add 628 (c39 s h eq) (add 490 (c14 s h eq) (add 508 (c18 s h eq) (add 533 (c26 s h eq) (add 680 (c47 s h eq) (add 2219 (c194 s h eq) (add 683 (c646 s h eq) (add 686 (c50 s h eq) (add 2225 (c195 s h eq) (add 689 (c53 s h eq) (add 698 (c56 s h eq) (add 701 (c623 s h eq) (add 587 (c622 s h eq) (add 593 (c33 s h eq) (add 725 (c63 s h eq) (add 629 (c40 s h eq) (add 491 (c15 s h eq) (add 509 (c19 s h eq) (add 604 (c366 s h eq) (add 605 (c370 s h eq) (add 722 (c375 s h eq) (add 1760 (c470 s h eq) (add 676 (c596 s h eq) (add 1763 (c8 s h) (add 496 (c1 s h) (add 677 (c537 s h eq) (add 497 (c354 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c653 : Cut (present s) (2^1763) (2^722 ||| 2^676) := propagate (add 532 (c25 s h eq) (add 700 (c635 s h eq) (add 679 (c46 s h eq) (add 685 (c49 s h eq) (add 688 (c52 s h eq) (add 697 (c55 s h eq) (add 1468 (c127 s h eq) (add 721 (c650 s h eq) (add 682 (c642 s h eq) (add 592 (c32 s h eq) (add 586 (c621 s h eq) (add 1492 (c128 s h eq) (add 724 (c62 s h eq) (add 628 (c39 s h eq) (add 490 (c14 s h eq) (add 508 (c18 s h eq) (add 533 (c26 s h eq) (add 680 (c47 s h eq) (add 2219 (c194 s h eq) (add 683 (c646 s h eq) (add 686 (c50 s h eq) (add 2225 (c195 s h eq) (add 689 (c53 s h eq) (add 698 (c56 s h eq) (add 701 (c623 s h eq) (add 587 (c622 s h eq) (add 593 (c33 s h eq) (add 725 (c63 s h eq) (add 629 (c40 s h eq) (add 491 (c15 s h eq) (add 509 (c19 s h eq) (add 604 (c535 s h eq) (add 605 (c536 s h eq) (add 677 (c537 s h eq) (add 496 (c1 s h) (add 497 (c2 s h) (add 0 (c354 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c654 : Cut (present s) (2^605 ||| 2^843) (2^917) := propagate (add 1037 (c117 s h eq) (add 809 (c69 s h eq) (add 938 (c97 s h eq) (add 827 (c74 s h eq) (add 833 (c626 s h eq) (add 2393 (c199 s h eq) (add 848 (c79 s h eq) (add 2387 (c198 s h eq) (add 851 (c82 s h eq) (add 854 (c85 s h eq) (add 1013 (c111 s h eq) (add 989 (c106 s h eq) (add 893 (c88 s h eq) (add 941 (c381 s h eq) (add 857 (c379 s h eq) (add 845 (c378 s h eq) (add 1034 (c336 s h eq) (add 803 (c475 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c655 : Cut (present s) (2^677) (2^676) := propagate (add 1647 (c634 s h eq) (add 532 (c25 s h eq) (add 700 (c635 s h eq) (add 679 (c46 s h eq) (add 685 (c49 s h eq) (add 688 (c52 s h eq) (add 697 (c55 s h eq) (add 1468 (c127 s h eq) (add 721 (c650 s h eq) (add 682 (c642 s h eq) (add 592 (c32 s h eq) (add 586 (c621 s h eq) (add 1492 (c128 s h eq) (add 724 (c62 s h eq) (add 628 (c39 s h eq) (add 490 (c14 s h eq) (add 508 (c18 s h eq) (add 604 (c332 s h eq) (add 496 (c471 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c656 : Cut (present s) (2^843 ||| 2^892) (2^676) := propagate (add 533 (c26 s h eq) (add 680 (c47 s h eq) (add 2219 (c194 s h eq) (add 683 (c646 s h eq) (add 686 (c50 s h eq) (add 2225 (c195 s h eq) (add 689 (c53 s h eq) (add 698 (c56 s h eq) (add 701 (c623 s h eq) (add 587 (c622 s h eq) (add 593 (c33 s h eq) (add 725 (c63 s h eq) (add 629 (c40 s h eq) (add 491 (c15 s h eq) (add 509 (c19 s h eq) (add 532 (c25 s h eq) (add 700 (c635 s h eq) (add 679 (c46 s h eq) (add 685 (c49 s h eq) (add 688 (c52 s h eq) (add 697 (c55 s h eq) (add 1468 (c127 s h eq) (add 721 (c650 s h eq) (add 682 (c642 s h eq) (add 592 (c32 s h eq) (add 586 (c621 s h eq) (add 1492 (c128 s h eq) (add 724 (c62 s h eq) (add 628 (c39 s h eq) (add 490 (c14 s h eq) (add 508 (c18 s h eq) (add 1037 (c117 s h eq) (add 809 (c69 s h eq) (add 938 (c97 s h eq) (add 827 (c74 s h eq) (add 833 (c626 s h eq) (add 2393 (c199 s h eq) (add 848 (c79 s h eq) (add 2387 (c198 s h eq) (add 851 (c82 s h eq) (add 854 (c85 s h eq) (add 1013 (c111 s h eq) (add 989 (c106 s h eq) (add 893 (c88 s h eq) (add 677 (c655 s h eq) (add 722 (c485 s h eq) (add 917 (c329 s h eq) (add 845 (c378 s h eq) (add 857 (c379 s h eq) (add 941 (c381 s h eq) (add 605 (c654 s h eq) (add 497 (c2 s h) (add 496 (c354 s h eq) (add 604 (c1 s h) (add 803 (c514 s h eq) (add 1034 (c384 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c657 : Cut (present s) (2^604 ||| 2^855 ||| 2^1760) 0 := propagate (add 1747 (c620 s h eq) (add 513 (c21 s h eq) (add 516 (c22 s h eq) (add 519 (c23 s h eq) (add 507 (c639 s h eq) (add 1419 (c126 s h eq) (add 651 (c44 s h eq) (add 531 (c24 s h eq) (add 405 (c637 s h eq) (add 534 (c27 s h eq) (add 537 (c28 s h eq) (add 540 (c640 s h eq) (add 543 (c641 s h eq) (add 678 (c45 s h eq) (add 423 (c9 s h eq) (add 552 (c29 s h eq) (add 732 (c631 s h eq) (add 1323 (c125 s h eq) (add 555 (c30 s h eq) (add 684 (c48 s h eq) (add 687 (c51 s h eq) (add 696 (c54 s h eq) (add 441 (c10 s h eq) (add 699 (c647 s h eq) (add 702 (c57 s h eq) (add 447 (c11 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 711 (c60 s h eq) (add 585 (c630 s h eq) (add 459 (c12 s h eq) (add 591 (c31 s h eq) (add 594 (c34 s h eq) (add 723 (c61 s h eq) (add 2133 (c193 s h eq) (add 597 (c35 s h eq) (add 726 (c64 s h eq) (add 729 (c65 s h eq) (add 735 (c66 s h eq) (add 612 (c36 s h eq) (add 615 (c37 s h eq) (add 489 (c13 s h eq) (add 495 (c638 s h eq) (add 498 (c16 s h eq) (add 627 (c38 s h eq) (add 2037 (c192 s h eq) (add 501 (c17 s h eq) (add 630 (c41 s h eq) (add 633 (c42 s h eq) (add 639 (c43 s h eq) (add 510 (c20 s h eq) (add 720 (c523 s h eq) (add 417 (c511 s h eq) (add 636 (c519 s h eq) (add 606 (c469 s h eq) (add 675 (c348 s h eq) (add 603 (c516 s h eq) (add 609 (c518 s h eq) (add 648 (c520 s h eq) (add 681 (c521 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c658 : Cut (present s) (2^855 ||| 2^892) (2^676) := propagate (add 1661 (c156 s h eq) (add 1787 (c185 s h eq) (add 1697 (c628 s h eq) (add 1781 (c184 s h eq) (add 1652 (c155 s h eq) (add 1796 (c559 s h eq) (add 1775 (c183 s h eq) (add 1772 (c182 s h eq) (add 1643 (c152 s h eq) (add 1769 (c181 s h eq) (add 1766 (c180 s h eq) (add 1784 (c563 s h eq) (add 1790 (c629 s h eq) (add 1757 (c179 s h eq) (add 1559 (c636 s h eq) (add 1751 (c178 s h eq) (add 1622 (c149 s h eq) (add 1748 (c175 s h eq) (add 1619 (c148 s h eq) (add 1745 (c173 s h eq) (add 1616 (c147 s h eq) (add 1613 (c146 s h eq) (add 1739 (c170 s h eq) (add 1607 (c145 s h eq) (add 1604 (c142 s h eq) (add 1601 (c140 s h eq) (add 1595 (c137 s h eq) (add 1841 (c191 s h eq) (add 1583 (c648 s h eq) (add 1838 (c190 s h eq) (add 1580 (c134 s h eq) (add 1835 (c558 s h eq) (add 1577 (c131 s h eq) (add 1832 (c189 s h eq) (add 1703 (c167 s h eq) (add 1829 (c188 s h eq) (add 1700 (c166 s h eq) (add 1625 (c627 s h eq) (add 1655 (c644 s h eq) (add 1571 (c612 s h eq) (add 1691 (c165 s h eq) (add 1688 (c164 s h eq) (add 1649 (c643 s h eq) (add 1685 (c163 s h eq) (add 1679 (c162 s h eq) (add 1676 (c161 s h eq) (add 1673 (c160 s h eq) (add 1799 (c187 s h eq) (add 1670 (c159 s h eq) (add 1694 (c645 s h eq) (add 1667 (c158 s h eq) (add 1793 (c186 s h eq) (add 1664 (c157 s h eq) (add 532 (c25 s h eq) (add 700 (c635 s h eq) (add 679 (c46 s h eq) (add 685 (c49 s h eq) (add 688 (c52 s h eq) (add 697 (c55 s h eq) (add 1468 (c127 s h eq) (add 721 (c650 s h eq) (add 682 (c642 s h eq) (add 592 (c32 s h eq) (add 586 (c621 s h eq) (add 1492 (c128 s h eq) (add 724 (c62 s h eq) (add 628 (c39 s h eq) (add 490 (c14 s h eq) (add 508 (c18 s h eq) (add 533 (c26 s h eq) (add 680 (c47 s h eq) (add 2219 (c194 s h eq) (add 683 (c646 s h eq) (add 686 (c50 s h eq) (add 2225 (c195 s h eq) (add 689 (c53 s h eq) (add 698 (c56 s h eq) (add 701 (c623 s h eq) (add 587 (c622 s h eq) (add 593 (c33 s h eq) (add 725 (c63 s h eq) (add 629 (c40 s h eq) (add 491 (c15 s h eq) (add 509 (c19 s h eq) (add 1037 (c117 s h eq) (add 809 (c69 s h eq) (add 938 (c97 s h eq) (add 827 (c74 s h eq) (add 833 (c626 s h eq) (add 2393 (c199 s h eq) (add 848 (c79 s h eq) (add 2387 (c198 s h eq) (add 851 (c82 s h eq) (add 854 (c85 s h eq) (add 1013 (c111 s h eq) (add 989 (c106 s h eq) (add 893 (c88 s h eq) (add 677 (c655 s h eq) (add 722 (c485 s h eq) (add 1763 (c653 s h eq) (add 1760 (c8 s h) (add 917 (c329 s h eq) (add 845 (c483 s h eq) (add 604 (c657 s h eq) (add 496 (c1 s h) (add 497 (c354 s h eq) (add 605 (c2 s h) (add 1034 (c336 s h eq) (add 803 (c475 s h eq) (add 857 (c476 s h eq) (add 941 (c477 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c659 : Cut (present s) (2^1032) (2^722 ||| 2^676) := propagate (add 1747 (c620 s h eq) (add 1661 (c156 s h eq) (add 1787 (c185 s h eq) (add 1697 (c628 s h eq) (add 1781 (c184 s h eq) (add 1652 (c155 s h eq) (add 1796 (c559 s h eq) (add 1775 (c183 s h eq) (add 1772 (c182 s h eq) (add 1643 (c152 s h eq) (add 1769 (c181 s h eq) (add 1766 (c180 s h eq) (add 1784 (c563 s h eq) (add 1790 (c629 s h eq) (add 1757 (c179 s h eq) (add 1559 (c636 s h eq) (add 2393 (c199 s h eq) (add 1751 (c178 s h eq) (add 1622 (c149 s h eq) (add 1748 (c175 s h eq) (add 1619 (c148 s h eq) (add 2387 (c198 s h eq) (add 1745 (c173 s h eq) (add 1616 (c147 s h eq) (add 1613 (c146 s h eq) (add 1739 (c170 s h eq) (add 1607 (c145 s h eq) (add 1604 (c142 s h eq) (add 1601 (c140 s h eq) (add 1595 (c137 s h eq) (add 1841 (c191 s h eq) (add 1583 (c648 s h eq) (add 1838 (c190 s h eq) (add 1580 (c134 s h eq) (add 1835 (c558 s h eq) (add 1577 (c131 s h eq) (add 1832 (c189 s h eq) (add 1703 (c167 s h eq) (add 1829 (c188 s h eq) (add 1700 (c166 s h eq) (add 1625 (c627 s h eq) (add 1655 (c644 s h eq) (add 1571 (c612 s h eq) (add 1691 (c165 s h eq) (add 1688 (c164 s h eq) (add 1649 (c643 s h eq) (add 1685 (c163 s h eq) (add 1679 (c162 s h eq) (add 1676 (c161 s h eq) (add 1673 (c160 s h eq) (add 1799 (c187 s h eq) (add 1670 (c159 s h eq) (add 1694 (c645 s h eq) (add 1667 (c158 s h eq) (add 1793 (c186 s h eq) (add 1664 (c157 s h eq) (add 533 (c26 s h eq) (add 680 (c47 s h eq) (add 2219 (c194 s h eq) (add 683 (c646 s h eq) (add 686 (c50 s h eq) (add 2225 (c195 s h eq) (add 689 (c53 s h eq) (add 698 (c56 s h eq) (add 701 (c623 s h eq) (add 587 (c622 s h eq) (add 593 (c33 s h eq) (add 725 (c63 s h eq) (add 629 (c40 s h eq) (add 491 (c15 s h eq) (add 509 (c19 s h eq) (add 532 (c25 s h eq) (add 700 (c635 s h eq) (add 679 (c46 s h eq) (add 685 (c49 s h eq) (add 688 (c52 s h eq) (add 697 (c55 s h eq) (add 1468 (c127 s h eq) (add 721 (c650 s h eq) (add 682 (c642 s h eq) (add 592 (c32 s h eq) (add 586 (c621 s h eq) (add 1492 (c128 s h eq) (add 724 (c62 s h eq) (add 628 (c39 s h eq) (add 490 (c14 s h eq) (add 508 (c18 s h eq) (add 513 (c21 s h eq) (add 516 (c22 s h eq) (add 519 (c23 s h eq) (add 507 (c639 s h eq) (add 1419 (c126 s h eq) (add 651 (c44 s h eq) (add 531 (c24 s h eq) (add 405 (c637 s h eq) (add 534 (c27 s h eq) (add 537 (c28 s h eq) (add 540 (c640 s h eq) (add 543 (c641 s h eq) (add 678 (c45 s h eq) (add 423 (c9 s h eq) (add 552 (c29 s h eq) (add 732 (c631 s h eq) (add 1323 (c125 s h eq) (add 555 (c30 s h eq) (add 684 (c48 s h eq) (add 687 (c51 s h eq) (add 696 (c54 s h eq) (add 441 (c10 s h eq) (add 699 (c647 s h eq) (add 702 (c57 s h eq) (add 447 (c11 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 711 (c60 s h eq) (add 585 (c630 s h eq) (add 459 (c12 s h eq) (add 591 (c31 s h eq) (add 594 (c34 s h eq) (add 723 (c61 s h eq) (add 2133 (c193 s h eq) (add 597 (c35 s h eq) (add 726 (c64 s h eq) (add 729 (c65 s h eq) (add 735 (c66 s h eq) (add 612 (c36 s h eq) (add 615 (c37 s h eq) (add 489 (c13 s h eq) (add 495 (c638 s h eq) (add 498 (c16 s h eq) (add 627 (c38 s h eq) (add 2037 (c192 s h eq) (add 501 (c17 s h eq) (add 630 (c41 s h eq) (add 633 (c42 s h eq) (add 639 (c43 s h eq) (add 510 (c20 s h eq) (add 1763 (c653 s h eq) (add 1760 (c8 s h) (add 636 (c519 s h eq) (add 677 (c655 s h eq) (add 606 (c469 s h eq) (add 605 (c474 s h eq) (add 417 (c512 s h eq) (add 720 (c524 s h eq) (add 609 (c533 s h eq) (add 497 (c2 s h) (add 496 (c354 s h eq) (add 604 (c1 s h) (add 675 (c348 s h eq) (add 603 (c516 s h eq) (add 648 (c520 s h eq) (add 681 (c521 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c660 : Cut (present s) (2^892) (2^676) := propagate (add 939 (c625 s h eq) (add 1419 (c126 s h eq) (add 1035 (c115 s h eq) (add 831 (c624 s h eq) (add 807 (c67 s h eq) (add 936 (c95 s h eq) (add 1323 (c125 s h eq) (add 825 (c72 s h eq) (add 1011 (c109 s h eq) (add 846 (c77 s h eq) (add 849 (c80 s h eq) (add 852 (c83 s h eq) (add 987 (c104 s h eq) (add 891 (c87 s h eq) (add 532 (c25 s h eq) (add 700 (c635 s h eq) (add 679 (c46 s h eq) (add 685 (c49 s h eq) (add 688 (c52 s h eq) (add 697 (c55 s h eq) (add 1468 (c127 s h eq) (add 721 (c650 s h eq) (add 682 (c642 s h eq) (add 592 (c32 s h eq) (add 586 (c621 s h eq) (add 1492 (c128 s h eq) (add 724 (c62 s h eq) (add 628 (c39 s h eq) (add 490 (c14 s h eq) (add 508 (c18 s h eq) (add 533 (c26 s h eq) (add 680 (c47 s h eq) (add 2219 (c194 s h eq) (add 683 (c646 s h eq) (add 686 (c50 s h eq) (add 2225 (c195 s h eq) (add 689 (c53 s h eq) (add 698 (c56 s h eq) (add 701 (c623 s h eq) (add 587 (c622 s h eq) (add 593 (c33 s h eq) (add 725 (c63 s h eq) (add 629 (c40 s h eq) (add 491 (c15 s h eq) (add 509 (c19 s h eq) (add 722 (c485 s h eq) (add 915 (c400 s h eq) (add 677 (c655 s h eq) (add 843 (c656 s h eq) (add 855 (c658 s h eq) (add 1032 (c659 s h eq) (add 801 (c3 s h) (add 604 (c309 s h eq) (add 605 (c310 s h eq) (add 496 (c1 s h) (add 497 (c2 s h) (add 0 (c354 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c661 : Cut (present s) (2^892) 0 := propagate (add 1647 (c634 s h eq) (add 587 (c622 s h eq) (add 683 (c646 s h eq) (add 722 (c485 s h eq) (add 676 (c660 s h eq) (add 605 (c372 s h eq) (add 497 (c525 s h eq) (add 0 (c592 s h eq) (nil (present s)))))))))) (by decide +kernel)
include s h eq in
private theorem c662 : Cut (present s) (2^676 ||| 2^916) 0 := propagate (add 1647 (c634 s h eq) (add 939 (c625 s h eq) (add 1035 (c115 s h eq) (add 831 (c624 s h eq) (add 807 (c67 s h eq) (add 936 (c95 s h eq) (add 825 (c72 s h eq) (add 1011 (c109 s h eq) (add 846 (c77 s h eq) (add 849 (c80 s h eq) (add 852 (c83 s h eq) (add 987 (c104 s h eq) (add 891 (c87 s h eq) (add 587 (c622 s h eq) (add 683 (c646 s h eq) (add 1747 (c620 s h eq) (add 1664 (c157 s h eq) (add 1793 (c186 s h eq) (add 1667 (c158 s h eq) (add 1694 (c645 s h eq) (add 1670 (c159 s h eq) (add 1799 (c187 s h eq) (add 1673 (c160 s h eq) (add 1676 (c161 s h eq) (add 1679 (c162 s h eq) (add 1685 (c163 s h eq) (add 1649 (c643 s h eq) (add 1688 (c164 s h eq) (add 1691 (c165 s h eq) (add 1571 (c612 s h eq) (add 1655 (c644 s h eq) (add 1625 (c627 s h eq) (add 1700 (c166 s h eq) (add 1829 (c188 s h eq) (add 1703 (c167 s h eq) (add 1832 (c189 s h eq) (add 1577 (c131 s h eq) (add 2219 (c194 s h eq) (add 1835 (c558 s h eq) (add 1580 (c134 s h eq) (add 1838 (c190 s h eq) (add 1583 (c648 s h eq) (add 2225 (c195 s h eq) (add 1841 (c191 s h eq) (add 1595 (c137 s h eq) (add 1601 (c140 s h eq) (add 1604 (c142 s h eq) (add 1607 (c145 s h eq) (add 1739 (c170 s h eq) (add 1613 (c146 s h eq) (add 1616 (c147 s h eq) (add 1745 (c173 s h eq) (add 2387 (c198 s h eq) (add 1619 (c148 s h eq) (add 1748 (c175 s h eq) (add 1622 (c149 s h eq) (add 1751 (c178 s h eq) (add 2393 (c199 s h eq) (add 1559 (c636 s h eq) (add 1757 (c179 s h eq) (add 1790 (c629 s h eq) (add 1784 (c563 s h eq) (add 1766 (c180 s h eq) (add 1769 (c181 s h eq) (add 1643 (c152 s h eq) (add 1772 (c182 s h eq) (add 1775 (c183 s h eq) (add 1796 (c559 s h eq) (add 1652 (c155 s h eq) (add 1781 (c184 s h eq) (add 1697 (c628 s h eq) (add 1787 (c185 s h eq) (add 1661 (c156 s h eq) (add 513 (c21 s h eq) (add 516 (c22 s h eq) (add 519 (c23 s h eq) (add 507 (c639 s h eq) (add 1419 (c126 s h eq) (add 651 (c44 s h eq) (add 531 (c24 s h eq) (add 405 (c637 s h eq) (add 534 (c27 s h eq) (add 537 (c28 s h eq) (add 540 (c640 s h eq) (add 543 (c641 s h eq) (add 678 (c45 s h eq) (add 423 (c9 s h eq) (add 552 (c29 s h eq) (add 732 (c631 s h eq) (add 1323 (c125 s h eq) (add 555 (c30 s h eq) (add 684 (c48 s h eq) (add 687 (c51 s h eq) (add 696 (c54 s h eq) (add 441 (c10 s h eq) (add 699 (c647 s h eq) (add 702 (c57 s h eq) (add 447 (c11 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 711 (c60 s h eq) (add 585 (c630 s h eq) (add 459 (c12 s h eq) (add 591 (c31 s h eq) (add 594 (c34 s h eq) (add 723 (c61 s h eq) (add 2133 (c193 s h eq) (add 597 (c35 s h eq) (add 726 (c64 s h eq) (add 729 (c65 s h eq) (add 735 (c66 s h eq) (add 612 (c36 s h eq) (add 615 (c37 s h eq) (add 489 (c13 s h eq) (add 495 (c638 s h eq) (add 498 (c16 s h eq) (add 627 (c38 s h eq) (add 2037 (c192 s h eq) (add 501 (c17 s h eq) (add 630 (c41 s h eq) (add 633 (c42 s h eq) (add 639 (c43 s h eq) (add 510 (c20 s h eq) (add 915 (c401 s h eq) (add 843 (c385 s h eq) (add 675 (c349 s h eq) (add 605 (c372 s h eq) (add 855 (c526 s h eq) (add 603 (c528 s h eq) (add 681 (c530 s h eq) (add 1032 (c616 s h eq) (add 497 (c525 s h eq) (add 801 (c3 s h) (add 722 (c592 s h eq) (add 1760 (c617 s h eq) (add 636 (c504 s h eq) (add 720 (c509 s h eq) (add 648 (c529 s h eq) (add 1763 (c8 s h) (add 609 (c539 s h eq) (add 606 (c543 s h eq) (add 417 (c541 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c663 : Cut (present s) (2^916) 0 := propagate (add 532 (c25 s h eq) (add 700 (c635 s h eq) (add 679 (c46 s h eq) (add 685 (c49 s h eq) (add 688 (c52 s h eq) (add 697 (c55 s h eq) (add 1468 (c127 s h eq) (add 721 (c650 s h eq) (add 682 (c642 s h eq) (add 592 (c32 s h eq) (add 586 (c621 s h eq) (add 1492 (c128 s h eq) (add 724 (c62 s h eq) (add 628 (c39 s h eq) (add 490 (c14 s h eq) (add 508 (c18 s h eq) (add 1664 (c157 s h eq) (add 1793 (c186 s h eq) (add 1667 (c158 s h eq) (add 1694 (c645 s h eq) (add 1670 (c159 s h eq) (add 1799 (c187 s h eq) (add 1673 (c160 s h eq) (add 1676 (c161 s h eq) (add 1679 (c162 s h eq) (add 1685 (c163 s h eq) (add 1649 (c643 s h eq) (add 1688 (c164 s h eq) (add 1691 (c165 s h eq) (add 1571 (c612 s h eq) (add 1655 (c644 s h eq) (add 1625 (c627 s h eq) (add 1700 (c166 s h eq) (add 1829 (c188 s h eq) (add 1703 (c167 s h eq) (add 1832 (c189 s h eq) (add 1577 (c131 s h eq) (add 2219 (c194 s h eq) (add 1835 (c558 s h eq) (add 1580 (c134 s h eq) (add 1838 (c190 s h eq) (add 1583 (c648 s h eq) (add 2225 (c195 s h eq) (add 1841 (c191 s h eq) (add 1595 (c137 s h eq) (add 1601 (c140 s h eq) (add 1604 (c142 s h eq) (add 1607 (c145 s h eq) (add 1739 (c170 s h eq) (add 1613 (c146 s h eq) (add 1616 (c147 s h eq) (add 1745 (c173 s h eq) (add 2387 (c198 s h eq) (add 1619 (c148 s h eq) (add 1748 (c175 s h eq) (add 1622 (c149 s h eq) (add 1751 (c178 s h eq) (add 2393 (c199 s h eq) (add 1559 (c636 s h eq) (add 1757 (c179 s h eq) (add 1790 (c629 s h eq) (add 1784 (c563 s h eq) (add 1766 (c180 s h eq) (add 1769 (c181 s h eq) (add 1643 (c152 s h eq) (add 1772 (c182 s h eq) (add 1775 (c183 s h eq) (add 1796 (c559 s h eq) (add 1652 (c155 s h eq) (add 1781 (c184 s h eq) (add 1697 (c628 s h eq) (add 1787 (c185 s h eq) (add 1661 (c156 s h eq) (add 513 (c21 s h eq) (add 516 (c22 s h eq) (add 519 (c23 s h eq) (add 507 (c639 s h eq) (add 651 (c44 s h eq) (add 531 (c24 s h eq) (add 405 (c637 s h eq) (add 534 (c27 s h eq) (add 537 (c28 s h eq) (add 540 (c640 s h eq) (add 543 (c641 s h eq) (add 678 (c45 s h eq) (add 423 (c9 s h eq) (add 552 (c29 s h eq) (add 732 (c631 s h eq) (add 555 (c30 s h eq) (add 684 (c48 s h eq) (add 687 (c51 s h eq) (add 696 (c54 s h eq) (add 441 (c10 s h eq) (add 699 (c647 s h eq) (add 702 (c57 s h eq) (add 447 (c11 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 711 (c60 s h eq) (add 585 (c630 s h eq) (add 459 (c12 s h eq) (add 591 (c31 s h eq) (add 594 (c34 s h eq) (add 723 (c61 s h eq) (add 2133 (c193 s h eq) (add 597 (c35 s h eq) (add 726 (c64 s h eq) (add 729 (c65 s h eq) (add 735 (c66 s h eq) (add 612 (c36 s h eq) (add 615 (c37 s h eq) (add 489 (c13 s h eq) (add 495 (c638 s h eq) (add 498 (c16 s h eq) (add 627 (c38 s h eq) (add 2037 (c192 s h eq) (add 501 (c17 s h eq) (add 630 (c41 s h eq) (add 633 (c42 s h eq) (add 639 (c43 s h eq) (add 510 (c20 s h eq) (add 939 (c625 s h eq) (add 1419 (c126 s h eq) (add 1035 (c115 s h eq) (add 831 (c624 s h eq) (add 807 (c67 s h eq) (add 936 (c95 s h eq) (add 1323 (c125 s h eq) (add 825 (c72 s h eq) (add 1011 (c109 s h eq) (add 846 (c77 s h eq) (add 849 (c80 s h eq) (add 852 (c83 s h eq) (add 987 (c104 s h eq) (add 891 (c87 s h eq) (add 843 (c385 s h eq) (add 915 (c401 s h eq) (add 496 (c486 s h eq) (add 676 (c662 s h eq) (add 604 (c1 s h) (add 801 (c309 s h eq) (add 675 (c348 s h eq) (add 417 (c515 s h eq) (add 603 (c516 s h eq) (add 606 (c517 s h eq) (add 609 (c518 s h eq) (add 648 (c520 s h eq) (add 681 (c521 s h eq) (add 1763 (c535 s h eq) (add 1760 (c8 s h) (add 636 (c519 s h eq) (add 855 (c657 s h eq) (add 720 (c0 s h) (add 1032 (c3 s h) (add 0 (c524 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c664 : Cut (present s) (2^925) 0 := propagate (add 1664 (c157 s h eq) (add 1793 (c186 s h eq) (add 1667 (c158 s h eq) (add 1694 (c645 s h eq) (add 1670 (c159 s h eq) (add 1799 (c187 s h eq) (add 1673 (c160 s h eq) (add 1676 (c161 s h eq) (add 1679 (c162 s h eq) (add 1685 (c163 s h eq) (add 1649 (c643 s h eq) (add 1688 (c164 s h eq) (add 1691 (c165 s h eq) (add 1571 (c612 s h eq) (add 1655 (c644 s h eq) (add 1625 (c627 s h eq) (add 1700 (c166 s h eq) (add 1829 (c188 s h eq) (add 1703 (c167 s h eq) (add 1832 (c189 s h eq) (add 1577 (c131 s h eq) (add 2219 (c194 s h eq) (add 1835 (c558 s h eq) (add 1580 (c134 s h eq) (add 1838 (c190 s h eq) (add 1583 (c648 s h eq) (add 2225 (c195 s h eq) (add 1841 (c191 s h eq) (add 1595 (c137 s h eq) (add 1601 (c140 s h eq) (add 1604 (c142 s h eq) (add 1607 (c145 s h eq) (add 1739 (c170 s h eq) (add 1613 (c146 s h eq) (add 1616 (c147 s h eq) (add 1745 (c173 s h eq) (add 2387 (c198 s h eq) (add 1619 (c148 s h eq) (add 1748 (c175 s h eq) (add 1622 (c149 s h eq) (add 1751 (c178 s h eq) (add 2393 (c199 s h eq) (add 1559 (c636 s h eq) (add 1757 (c179 s h eq) (add 1790 (c629 s h eq) (add 1784 (c563 s h eq) (add 1766 (c180 s h eq) (add 1769 (c181 s h eq) (add 1643 (c152 s h eq) (add 1772 (c182 s h eq) (add 1775 (c183 s h eq) (add 1796 (c559 s h eq) (add 1652 (c155 s h eq) (add 1781 (c184 s h eq) (add 1697 (c628 s h eq) (add 1787 (c185 s h eq) (add 1661 (c156 s h eq) (add 532 (c25 s h eq) (add 700 (c635 s h eq) (add 679 (c46 s h eq) (add 685 (c49 s h eq) (add 688 (c52 s h eq) (add 697 (c55 s h eq) (add 1468 (c127 s h eq) (add 721 (c650 s h eq) (add 682 (c642 s h eq) (add 592 (c32 s h eq) (add 586 (c621 s h eq) (add 1492 (c128 s h eq) (add 724 (c62 s h eq) (add 628 (c39 s h eq) (add 490 (c14 s h eq) (add 508 (c18 s h eq) (add 1647 (c634 s h eq) (add 587 (c622 s h eq) (add 683 (c646 s h eq) (add 513 (c21 s h eq) (add 516 (c22 s h eq) (add 519 (c23 s h eq) (add 507 (c639 s h eq) (add 1419 (c126 s h eq) (add 651 (c44 s h eq) (add 531 (c24 s h eq) (add 405 (c637 s h eq) (add 534 (c27 s h eq) (add 537 (c28 s h eq) (add 540 (c640 s h eq) (add 543 (c641 s h eq) (add 678 (c45 s h eq) (add 423 (c9 s h eq) (add 552 (c29 s h eq) (add 732 (c631 s h eq) (add 1323 (c125 s h eq) (add 555 (c30 s h eq) (add 684 (c48 s h eq) (add 687 (c51 s h eq) (add 696 (c54 s h eq) (add 441 (c10 s h eq) (add 699 (c647 s h eq) (add 702 (c57 s h eq) (add 447 (c11 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 711 (c60 s h eq) (add 585 (c630 s h eq) (add 459 (c12 s h eq) (add 591 (c31 s h eq) (add 594 (c34 s h eq) (add 723 (c61 s h eq) (add 2133 (c193 s h eq) (add 597 (c35 s h eq) (add 726 (c64 s h eq) (add 729 (c65 s h eq) (add 735 (c66 s h eq) (add 612 (c36 s h eq) (add 615 (c37 s h eq) (add 489 (c13 s h eq) (add 495 (c638 s h eq) (add 498 (c16 s h eq) (add 627 (c38 s h eq) (add 2037 (c192 s h eq) (add 501 (c17 s h eq) (add 630 (c41 s h eq) (add 633 (c42 s h eq) (add 639 (c43 s h eq) (add 510 (c20 s h eq) (add 417 (c423 s h eq) (add 606 (c424 s h eq) (add 609 (c425 s h eq) (add 636 (c426 s h eq) (add 1760 (c487 s h eq) (add 496 (c540 s h eq) (add 1763 (c8 s h) (add 604 (c535 s h eq) (add 605 (c536 s h eq) (add 603 (c538 s h eq) (add 676 (c1 s h) (add 675 (c349 s h eq) (add 681 (c530 s h eq) (add 497 (c525 s h eq) (add 722 (c592 s h eq) (add 720 (c509 s h eq) (add 648 (c529 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c665 : Cut (present s) (2^940) 0 := propagate (add 1747 (c620 s h eq) (add 0 (c489 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c666 : Cut (present s) (2^994) 0 := propagate (add 1747 (c620 s h eq) (add 0 (c491 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c667 : Cut (present s) (2^1039) 0 := propagate (add 1647 (c634 s h eq) (add 0 (c493 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c668 : Cut (present s) (2^609 ||| 2^803) 0 := propagate (add 1661 (c156 s h eq) (add 1787 (c185 s h eq) (add 1697 (c628 s h eq) (add 1781 (c184 s h eq) (add 1652 (c155 s h eq) (add 1796 (c559 s h eq) (add 1775 (c183 s h eq) (add 1772 (c182 s h eq) (add 1643 (c152 s h eq) (add 1769 (c181 s h eq) (add 1766 (c180 s h eq) (add 1784 (c563 s h eq) (add 1790 (c629 s h eq) (add 1757 (c179 s h eq) (add 1559 (c636 s h eq) (add 2393 (c199 s h eq) (add 1751 (c178 s h eq) (add 1622 (c149 s h eq) (add 1748 (c175 s h eq) (add 1619 (c148 s h eq) (add 2387 (c198 s h eq) (add 1745 (c173 s h eq) (add 1616 (c147 s h eq) (add 1613 (c146 s h eq) (add 1739 (c170 s h eq) (add 1607 (c145 s h eq) (add 1604 (c142 s h eq) (add 1601 (c140 s h eq) (add 1595 (c137 s h eq) (add 1841 (c191 s h eq) (add 2225 (c195 s h eq) (add 1583 (c648 s h eq) (add 1838 (c190 s h eq) (add 1580 (c134 s h eq) (add 1835 (c558 s h eq) (add 2219 (c194 s h eq) (add 1577 (c131 s h eq) (add 1832 (c189 s h eq) (add 1703 (c167 s h eq) (add 1829 (c188 s h eq) (add 1700 (c166 s h eq) (add 1625 (c627 s h eq) (add 1655 (c644 s h eq) (add 1571 (c612 s h eq) (add 1691 (c165 s h eq) (add 1688 (c164 s h eq) (add 1649 (c643 s h eq) (add 1685 (c163 s h eq) (add 1679 (c162 s h eq) (add 1676 (c161 s h eq) (add 1673 (c160 s h eq) (add 1799 (c187 s h eq) (add 1670 (c159 s h eq) (add 1694 (c645 s h eq) (add 1667 (c158 s h eq) (add 1793 (c186 s h eq) (add 1664 (c157 s h eq) (add 1760 (c534 s h eq) (add 1763 (c539 s h eq) (add 0 (c8 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c669 : Cut (present s) (2^676 ||| 2^843 ||| 2^928) 0 := propagate (add 1647 (c634 s h eq) (add 683 (c646 s h eq) (add 587 (c622 s h eq) (add 1037 (c117 s h eq) (add 809 (c69 s h eq) (add 938 (c97 s h eq) (add 827 (c74 s h eq) (add 833 (c626 s h eq) (add 2393 (c199 s h eq) (add 848 (c79 s h eq) (add 2387 (c198 s h eq) (add 851 (c82 s h eq) (add 854 (c85 s h eq) (add 1013 (c111 s h eq) (add 989 (c106 s h eq) (add 893 (c88 s h eq) (add 513 (c21 s h eq) (add 516 (c22 s h eq) (add 519 (c23 s h eq) (add 507 (c639 s h eq) (add 1419 (c126 s h eq) (add 651 (c44 s h eq) (add 531 (c24 s h eq) (add 405 (c637 s h eq) (add 534 (c27 s h eq) (add 537 (c28 s h eq) (add 540 (c640 s h eq) (add 543 (c641 s h eq) (add 678 (c45 s h eq) (add 423 (c9 s h eq) (add 552 (c29 s h eq) (add 732 (c631 s h eq) (add 1323 (c125 s h eq) (add 555 (c30 s h eq) (add 684 (c48 s h eq) (add 687 (c51 s h eq) (add 696 (c54 s h eq) (add 441 (c10 s h eq) (add 699 (c647 s h eq) (add 702 (c57 s h eq) (add 447 (c11 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 711 (c60 s h eq) (add 585 (c630 s h eq) (add 459 (c12 s h eq) (add 591 (c31 s h eq) (add 594 (c34 s h eq) (add 723 (c61 s h eq) (add 2133 (c193 s h eq) (add 597 (c35 s h eq) (add 726 (c64 s h eq) (add 729 (c65 s h eq) (add 735 (c66 s h eq) (add 612 (c36 s h eq) (add 615 (c37 s h eq) (add 489 (c13 s h eq) (add 495 (c638 s h eq) (add 498 (c16 s h eq) (add 627 (c38 s h eq) (add 2037 (c192 s h eq) (add 501 (c17 s h eq) (add 630 (c41 s h eq) (add 633 (c42 s h eq) (add 639 (c43 s h eq) (add 510 (c20 s h eq) (add 605 (c372 s h eq) (add 497 (c525 s h eq) (add 722 (c592 s h eq) (add 648 (c529 s h eq) (add 720 (c509 s h eq) (add 636 (c504 s h eq) (add 857 (c484 s h eq) (add 1034 (c338 s h eq) (add 681 (c530 s h eq) (add 603 (c528 s h eq) (add 675 (c349 s h eq) (add 606 (c392 s h eq) (add 917 (c330 s h eq) (add 845 (c378 s h eq) (add 941 (c381 s h eq) (add 803 (c5 s h) (add 417 (c513 s h eq) (add 609 (c0 s h) (add 0 (c668 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c670 : Cut (present s) (2^676 ||| 2^928) 0 := propagate (add 1647 (c634 s h eq) (add 587 (c622 s h eq) (add 683 (c646 s h eq) (add 939 (c625 s h eq) (add 1035 (c115 s h eq) (add 831 (c624 s h eq) (add 807 (c67 s h eq) (add 936 (c95 s h eq) (add 825 (c72 s h eq) (add 1011 (c109 s h eq) (add 846 (c77 s h eq) (add 849 (c80 s h eq) (add 852 (c83 s h eq) (add 987 (c104 s h eq) (add 891 (c87 s h eq) (add 1747 (c620 s h eq) (add 1664 (c157 s h eq) (add 1793 (c186 s h eq) (add 1667 (c158 s h eq) (add 1694 (c645 s h eq) (add 1670 (c159 s h eq) (add 1799 (c187 s h eq) (add 1673 (c160 s h eq) (add 1676 (c161 s h eq) (add 1679 (c162 s h eq) (add 1685 (c163 s h eq) (add 1649 (c643 s h eq) (add 1688 (c164 s h eq) (add 1691 (c165 s h eq) (add 1571 (c612 s h eq) (add 1655 (c644 s h eq) (add 1625 (c627 s h eq) (add 1700 (c166 s h eq) (add 1829 (c188 s h eq) (add 1703 (c167 s h eq) (add 1832 (c189 s h eq) (add 1577 (c131 s h eq) (add 2219 (c194 s h eq) (add 1835 (c558 s h eq) (add 1580 (c134 s h eq) (add 1838 (c190 s h eq) (add 1583 (c648 s h eq) (add 2225 (c195 s h eq) (add 1841 (c191 s h eq) (add 1595 (c137 s h eq) (add 1601 (c140 s h eq) (add 1604 (c142 s h eq) (add 1607 (c145 s h eq) (add 1739 (c170 s h eq) (add 1613 (c146 s h eq) (add 1616 (c147 s h eq) (add 1745 (c173 s h eq) (add 2387 (c198 s h eq) (add 1619 (c148 s h eq) (add 1748 (c175 s h eq) (add 1622 (c149 s h eq) (add 1751 (c178 s h eq) (add 2393 (c199 s h eq) (add 1559 (c636 s h eq) (add 1757 (c179 s h eq) (add 1790 (c629 s h eq) (add 1784 (c563 s h eq) (add 1766 (c180 s h eq) (add 1769 (c181 s h eq) (add 1643 (c152 s h eq) (add 1772 (c182 s h eq) (add 1775 (c183 s h eq) (add 1796 (c559 s h eq) (add 1652 (c155 s h eq) (add 1781 (c184 s h eq) (add 1697 (c628 s h eq) (add 1787 (c185 s h eq) (add 1661 (c156 s h eq) (add 513 (c21 s h eq) (add 516 (c22 s h eq) (add 519 (c23 s h eq) (add 507 (c639 s h eq) (add 1419 (c126 s h eq) (add 651 (c44 s h eq) (add 531 (c24 s h eq) (add 405 (c637 s h eq) (add 534 (c27 s h eq) (add 537 (c28 s h eq) (add 540 (c640 s h eq) (add 543 (c641 s h eq) (add 678 (c45 s h eq) (add 423 (c9 s h eq) (add 552 (c29 s h eq) (add 732 (c631 s h eq) (add 1323 (c125 s h eq) (add 555 (c30 s h eq) (add 684 (c48 s h eq) (add 687 (c51 s h eq) (add 696 (c54 s h eq) (add 441 (c10 s h eq) (add 699 (c647 s h eq) (add 702 (c57 s h eq) (add 447 (c11 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 711 (c60 s h eq) (add 585 (c630 s h eq) (add 459 (c12 s h eq) (add 591 (c31 s h eq) (add 594 (c34 s h eq) (add 723 (c61 s h eq) (add 2133 (c193 s h eq) (add 597 (c35 s h eq) (add 726 (c64 s h eq) (add 729 (c65 s h eq) (add 735 (c66 s h eq) (add 612 (c36 s h eq) (add 615 (c37 s h eq) (add 489 (c13 s h eq) (add 495 (c638 s h eq) (add 498 (c16 s h eq) (add 627 (c38 s h eq) (add 2037 (c192 s h eq) (add 501 (c17 s h eq) (add 630 (c41 s h eq) (add 633 (c42 s h eq) (add 639 (c43 s h eq) (add 510 (c20 s h eq) (add 915 (c403 s h eq) (add 606 (c392 s h eq) (add 675 (c349 s h eq) (add 605 (c372 s h eq) (add 855 (c526 s h eq) (add 603 (c528 s h eq) (add 681 (c530 s h eq) (add 1032 (c616 s h eq) (add 497 (c525 s h eq) (add 722 (c592 s h eq) (add 636 (c504 s h eq) (add 720 (c509 s h eq) (add 648 (c529 s h eq) (add 843 (c669 s h eq) (add 801 (c3 s h) (add 1760 (c617 s h eq) (add 1763 (c8 s h) (add 609 (c539 s h eq) (add 417 (c541 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c671 : Cut (present s) (2^928) 0 := propagate (add 1647 (c634 s h eq) (add 532 (c25 s h eq) (add 700 (c635 s h eq) (add 679 (c46 s h eq) (add 685 (c49 s h eq) (add 688 (c52 s h eq) (add 697 (c55 s h eq) (add 1468 (c127 s h eq) (add 721 (c650 s h eq) (add 682 (c642 s h eq) (add 592 (c32 s h eq) (add 586 (c621 s h eq) (add 1492 (c128 s h eq) (add 724 (c62 s h eq) (add 628 (c39 s h eq) (add 490 (c14 s h eq) (add 508 (c18 s h eq) (add 1664 (c157 s h eq) (add 1793 (c186 s h eq) (add 1667 (c158 s h eq) (add 1694 (c645 s h eq) (add 1670 (c159 s h eq) (add 1799 (c187 s h eq) (add 1673 (c160 s h eq) (add 1676 (c161 s h eq) (add 1679 (c162 s h eq) (add 1685 (c163 s h eq) (add 1649 (c643 s h eq) (add 1688 (c164 s h eq) (add 1691 (c165 s h eq) (add 1571 (c612 s h eq) (add 1655 (c644 s h eq) (add 1625 (c627 s h eq) (add 1700 (c166 s h eq) (add 1829 (c188 s h eq) (add 1703 (c167 s h eq) (add 1832 (c189 s h eq) (add 1577 (c131 s h eq) (add 2219 (c194 s h eq) (add 1835 (c558 s h eq) (add 1580 (c134 s h eq) (add 1838 (c190 s h eq) (add 1583 (c648 s h eq) (add 2225 (c195 s h eq) (add 1841 (c191 s h eq) (add 1595 (c137 s h eq) (add 1601 (c140 s h eq) (add 1604 (c142 s h eq) (add 1607 (c145 s h eq) (add 1739 (c170 s h eq) (add 1613 (c146 s h eq) (add 1616 (c147 s h eq) (add 1745 (c173 s h eq) (add 1619 (c148 s h eq) (add 1748 (c175 s h eq) (add 1622 (c149 s h eq) (add 1751 (c178 s h eq) (add 1559 (c636 s h eq) (add 1757 (c179 s h eq) (add 1790 (c629 s h eq) (add 1784 (c563 s h eq) (add 1766 (c180 s h eq) (add 1769 (c181 s h eq) (add 1643 (c152 s h eq) (add 1772 (c182 s h eq) (add 1775 (c183 s h eq) (add 1796 (c559 s h eq) (add 1652 (c155 s h eq) (add 1781 (c184 s h eq) (add 1697 (c628 s h eq) (add 1787 (c185 s h eq) (add 1661 (c156 s h eq) (add 513 (c21 s h eq) (add 516 (c22 s h eq) (add 519 (c23 s h eq) (add 507 (c639 s h eq) (add 651 (c44 s h eq) (add 531 (c24 s h eq) (add 405 (c637 s h eq) (add 534 (c27 s h eq) (add 537 (c28 s h eq) (add 540 (c640 s h eq) (add 543 (c641 s h eq) (add 678 (c45 s h eq) (add 423 (c9 s h eq) (add 552 (c29 s h eq) (add 732 (c631 s h eq) (add 555 (c30 s h eq) (add 684 (c48 s h eq) (add 687 (c51 s h eq) (add 696 (c54 s h eq) (add 441 (c10 s h eq) (add 699 (c647 s h eq) (add 702 (c57 s h eq) (add 447 (c11 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 711 (c60 s h eq) (add 585 (c630 s h eq) (add 459 (c12 s h eq) (add 591 (c31 s h eq) (add 594 (c34 s h eq) (add 723 (c61 s h eq) (add 2133 (c193 s h eq) (add 597 (c35 s h eq) (add 726 (c64 s h eq) (add 729 (c65 s h eq) (add 735 (c66 s h eq) (add 612 (c36 s h eq) (add 615 (c37 s h eq) (add 489 (c13 s h eq) (add 495 (c638 s h eq) (add 498 (c16 s h eq) (add 627 (c38 s h eq) (add 2037 (c192 s h eq) (add 501 (c17 s h eq) (add 630 (c41 s h eq) (add 633 (c42 s h eq) (add 639 (c43 s h eq) (add 510 (c20 s h eq) (add 939 (c625 s h eq) (add 1419 (c126 s h eq) (add 1035 (c115 s h eq) (add 831 (c624 s h eq) (add 807 (c67 s h eq) (add 936 (c95 s h eq) (add 1323 (c125 s h eq) (add 825 (c72 s h eq) (add 1011 (c109 s h eq) (add 846 (c77 s h eq) (add 849 (c80 s h eq) (add 852 (c83 s h eq) (add 987 (c104 s h eq) (add 891 (c87 s h eq) (add 1037 (c117 s h eq) (add 809 (c69 s h eq) (add 938 (c97 s h eq) (add 827 (c74 s h eq) (add 833 (c626 s h eq) (add 2393 (c199 s h eq) (add 848 (c79 s h eq) (add 2387 (c198 s h eq) (add 851 (c82 s h eq) (add 854 (c85 s h eq) (add 1013 (c111 s h eq) (add 989 (c106 s h eq) (add 893 (c88 s h eq) (add 496 (c488 s h eq) (add 917 (c330 s h eq) (add 606 (c392 s h eq) (add 915 (c403 s h eq) (add 676 (c670 s h eq) (add 604 (c1 s h) (add 801 (c309 s h eq) (add 675 (c348 s h eq) (add 803 (c514 s h eq) (add 417 (c515 s h eq) (add 603 (c516 s h eq) (add 609 (c518 s h eq) (add 648 (c520 s h eq) (add 681 (c521 s h eq) (add 1763 (c535 s h eq) (add 1760 (c8 s h) (add 636 (c519 s h eq) (add 855 (c657 s h eq) (add 720 (c0 s h) (add 1032 (c524 s h eq) (add 843 (c3 s h) (add 845 (c378 s h eq) (add 857 (c379 s h eq) (add 941 (c381 s h eq) (add 1034 (c384 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c672 : Cut (present s) (2^844 ||| 2^1032) (2^676) := propagate (add 1037 (c117 s h eq) (add 809 (c69 s h eq) (add 938 (c97 s h eq) (add 827 (c74 s h eq) (add 833 (c626 s h eq) (add 2393 (c199 s h eq) (add 848 (c79 s h eq) (add 2387 (c198 s h eq) (add 851 (c82 s h eq) (add 854 (c85 s h eq) (add 1013 (c111 s h eq) (add 989 (c106 s h eq) (add 893 (c88 s h eq) (add 941 (c498 s h eq) (add 857 (c497 s h eq) (add 845 (c496 s h eq) (add 917 (c328 s h eq) (add 803 (c499 s h eq) (add 722 (c659 s h eq) (add 1034 (c5 s h) (add 0 (c338 s h eq) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c673 : Cut (present s) (2^801 ||| 2^844) 0 := propagate (add 1037 (c117 s h eq) (add 809 (c69 s h eq) (add 938 (c97 s h eq) (add 827 (c74 s h eq) (add 833 (c626 s h eq) (add 2393 (c199 s h eq) (add 848 (c79 s h eq) (add 2387 (c198 s h eq) (add 851 (c82 s h eq) (add 854 (c85 s h eq) (add 1013 (c111 s h eq) (add 989 (c106 s h eq) (add 893 (c88 s h eq) (add 941 (c498 s h eq) (add 857 (c497 s h eq) (add 845 (c496 s h eq) (add 917 (c328 s h eq) (add 803 (c311 s h eq) (add 1034 (c345 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c674 : Cut (present s) (2^844) 0 := propagate (add 939 (c625 s h eq) (add 1419 (c126 s h eq) (add 1035 (c115 s h eq) (add 831 (c624 s h eq) (add 807 (c67 s h eq) (add 936 (c95 s h eq) (add 1323 (c125 s h eq) (add 825 (c72 s h eq) (add 1011 (c109 s h eq) (add 846 (c77 s h eq) (add 849 (c80 s h eq) (add 852 (c83 s h eq) (add 987 (c104 s h eq) (add 891 (c87 s h eq) (add 1747 (c620 s h eq) (add 843 (c382 s h eq) (add 915 (c398 s h eq) (add 855 (c495 s h eq) (add 801 (c673 s h eq) (add 1032 (c3 s h) (add 676 (c616 s h eq) (add 0 (c672 s h eq) (nil (present s)))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c675 : Cut (present s) (2^991) 0 := propagate (add 1747 (c620 s h eq) (add 0 (c490 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c676 : Cut (present s) (2^1015 ||| 2^1032) 0 := propagate (add 1661 (c156 s h eq) (add 1787 (c185 s h eq) (add 1697 (c628 s h eq) (add 1781 (c184 s h eq) (add 1652 (c155 s h eq) (add 1796 (c559 s h eq) (add 1775 (c183 s h eq) (add 1772 (c182 s h eq) (add 1643 (c152 s h eq) (add 1769 (c181 s h eq) (add 1766 (c180 s h eq) (add 1784 (c563 s h eq) (add 1790 (c629 s h eq) (add 1757 (c179 s h eq) (add 1559 (c636 s h eq) (add 2393 (c199 s h eq) (add 1751 (c178 s h eq) (add 1622 (c149 s h eq) (add 1748 (c175 s h eq) (add 1619 (c148 s h eq) (add 2387 (c198 s h eq) (add 1745 (c173 s h eq) (add 1616 (c147 s h eq) (add 1613 (c146 s h eq) (add 1739 (c170 s h eq) (add 1607 (c145 s h eq) (add 1604 (c142 s h eq) (add 1601 (c140 s h eq) (add 1595 (c137 s h eq) (add 1841 (c191 s h eq) (add 2225 (c195 s h eq) (add 1583 (c648 s h eq) (add 1838 (c190 s h eq) (add 1580 (c134 s h eq) (add 1835 (c558 s h eq) (add 2219 (c194 s h eq) (add 1577 (c131 s h eq) (add 1832 (c189 s h eq) (add 1703 (c167 s h eq) (add 1829 (c188 s h eq) (add 1700 (c166 s h eq) (add 1625 (c627 s h eq) (add 1655 (c644 s h eq) (add 1571 (c612 s h eq) (add 1691 (c165 s h eq) (add 1688 (c164 s h eq) (add 1649 (c643 s h eq) (add 1685 (c163 s h eq) (add 1679 (c162 s h eq) (add 1676 (c161 s h eq) (add 1673 (c160 s h eq) (add 1799 (c187 s h eq) (add 1670 (c159 s h eq) (add 1694 (c645 s h eq) (add 1667 (c158 s h eq) (add 1793 (c186 s h eq) (add 1664 (c157 s h eq) (add 1747 (c620 s h eq) (add 532 (c25 s h eq) (add 700 (c635 s h eq) (add 679 (c46 s h eq) (add 685 (c49 s h eq) (add 688 (c52 s h eq) (add 697 (c55 s h eq) (add 1468 (c127 s h eq) (add 721 (c650 s h eq) (add 682 (c642 s h eq) (add 592 (c32 s h eq) (add 586 (c621 s h eq) (add 1492 (c128 s h eq) (add 724 (c62 s h eq) (add 628 (c39 s h eq) (add 490 (c14 s h eq) (add 508 (c18 s h eq) (add 513 (c21 s h eq) (add 516 (c22 s h eq) (add 519 (c23 s h eq) (add 507 (c639 s h eq) (add 1419 (c126 s h eq) (add 651 (c44 s h eq) (add 531 (c24 s h eq) (add 405 (c637 s h eq) (add 534 (c27 s h eq) (add 537 (c28 s h eq) (add 540 (c640 s h eq) (add 543 (c641 s h eq) (add 678 (c45 s h eq) (add 423 (c9 s h eq) (add 552 (c29 s h eq) (add 732 (c631 s h eq) (add 1323 (c125 s h eq) (add 555 (c30 s h eq) (add 684 (c48 s h eq) (add 687 (c51 s h eq) (add 696 (c54 s h eq) (add 441 (c10 s h eq) (add 699 (c647 s h eq) (add 702 (c57 s h eq) (add 447 (c11 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 711 (c60 s h eq) (add 585 (c630 s h eq) (add 459 (c12 s h eq) (add 591 (c31 s h eq) (add 594 (c34 s h eq) (add 723 (c61 s h eq) (add 2133 (c193 s h eq) (add 597 (c35 s h eq) (add 726 (c64 s h eq) (add 729 (c65 s h eq) (add 735 (c66 s h eq) (add 612 (c36 s h eq) (add 615 (c37 s h eq) (add 489 (c13 s h eq) (add 495 (c638 s h eq) (add 498 (c16 s h eq) (add 627 (c38 s h eq) (add 2037 (c192 s h eq) (add 501 (c17 s h eq) (add 630 (c41 s h eq) (add 633 (c42 s h eq) (add 639 (c43 s h eq) (add 510 (c20 s h eq) (add 1760 (c492 s h eq) (add 1763 (c8 s h) (add 609 (c539 s h eq) (add 603 (c538 s h eq) (add 604 (c535 s h eq) (add 606 (c545 s h eq) (add 417 (c512 s h eq) (add 720 (c524 s h eq) (add 676 (c616 s h eq) (add 722 (c659 s h eq) (add 496 (c1 s h) (add 636 (c504 s h eq) (add 648 (c529 s h eq) (add 675 (c506 s h eq) (add 681 (c507 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c677 : Cut (present s) (2^1015) (2^676) := propagate (add 1661 (c156 s h eq) (add 1787 (c185 s h eq) (add 1697 (c628 s h eq) (add 1781 (c184 s h eq) (add 1652 (c155 s h eq) (add 1796 (c559 s h eq) (add 1775 (c183 s h eq) (add 1772 (c182 s h eq) (add 1643 (c152 s h eq) (add 1769 (c181 s h eq) (add 1766 (c180 s h eq) (add 1784 (c563 s h eq) (add 1790 (c629 s h eq) (add 1757 (c179 s h eq) (add 1559 (c636 s h eq) (add 1751 (c178 s h eq) (add 1622 (c149 s h eq) (add 1748 (c175 s h eq) (add 1619 (c148 s h eq) (add 1745 (c173 s h eq) (add 1616 (c147 s h eq) (add 1613 (c146 s h eq) (add 1739 (c170 s h eq) (add 1607 (c145 s h eq) (add 1604 (c142 s h eq) (add 1601 (c140 s h eq) (add 1595 (c137 s h eq) (add 1841 (c191 s h eq) (add 2225 (c195 s h eq) (add 1583 (c648 s h eq) (add 1838 (c190 s h eq) (add 1580 (c134 s h eq) (add 1835 (c558 s h eq) (add 2219 (c194 s h eq) (add 1577 (c131 s h eq) (add 1832 (c189 s h eq) (add 1703 (c167 s h eq) (add 1829 (c188 s h eq) (add 1700 (c166 s h eq) (add 1625 (c627 s h eq) (add 1655 (c644 s h eq) (add 1571 (c612 s h eq) (add 1691 (c165 s h eq) (add 1688 (c164 s h eq) (add 1649 (c643 s h eq) (add 1685 (c163 s h eq) (add 1679 (c162 s h eq) (add 1676 (c161 s h eq) (add 1673 (c160 s h eq) (add 1799 (c187 s h eq) (add 1670 (c159 s h eq) (add 1694 (c645 s h eq) (add 1667 (c158 s h eq) (add 1793 (c186 s h eq) (add 1664 (c157 s h eq) (add 532 (c25 s h eq) (add 700 (c635 s h eq) (add 679 (c46 s h eq) (add 685 (c49 s h eq) (add 688 (c52 s h eq) (add 697 (c55 s h eq) (add 1468 (c127 s h eq) (add 721 (c650 s h eq) (add 682 (c642 s h eq) (add 592 (c32 s h eq) (add 586 (c621 s h eq) (add 1492 (c128 s h eq) (add 724 (c62 s h eq) (add 628 (c39 s h eq) (add 490 (c14 s h eq) (add 508 (c18 s h eq) (add 513 (c21 s h eq) (add 516 (c22 s h eq) (add 519 (c23 s h eq) (add 507 (c639 s h eq) (add 651 (c44 s h eq) (add 531 (c24 s h eq) (add 405 (c637 s h eq) (add 534 (c27 s h eq) (add 537 (c28 s h eq) (add 540 (c640 s h eq) (add 543 (c641 s h eq) (add 678 (c45 s h eq) (add 423 (c9 s h eq) (add 552 (c29 s h eq) (add 732 (c631 s h eq) (add 555 (c30 s h eq) (add 684 (c48 s h eq) (add 687 (c51 s h eq) (add 696 (c54 s h eq) (add 441 (c10 s h eq) (add 699 (c647 s h eq) (add 702 (c57 s h eq) (add 447 (c11 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 711 (c60 s h eq) (add 585 (c630 s h eq) (add 459 (c12 s h eq) (add 591 (c31 s h eq) (add 594 (c34 s h eq) (add 723 (c61 s h eq) (add 2133 (c193 s h eq) (add 597 (c35 s h eq) (add 726 (c64 s h eq) (add 729 (c65 s h eq) (add 735 (c66 s h eq) (add 612 (c36 s h eq) (add 615 (c37 s h eq) (add 489 (c13 s h eq) (add 495 (c638 s h eq) (add 498 (c16 s h eq) (add 627 (c38 s h eq) (add 2037 (c192 s h eq) (add 501 (c17 s h eq) (add 630 (c41 s h eq) (add 633 (c42 s h eq) (add 639 (c43 s h eq) (add 510 (c20 s h eq) (add 939 (c625 s h eq) (add 1419 (c126 s h eq) (add 1035 (c115 s h eq) (add 831 (c624 s h eq) (add 807 (c67 s h eq) (add 936 (c95 s h eq) (add 1323 (c125 s h eq) (add 825 (c72 s h eq) (add 1011 (c109 s h eq) (add 846 (c77 s h eq) (add 849 (c80 s h eq) (add 852 (c83 s h eq) (add 987 (c104 s h eq) (add 891 (c87 s h eq) (add 1037 (c117 s h eq) (add 809 (c69 s h eq) (add 938 (c97 s h eq) (add 827 (c74 s h eq) (add 833 (c626 s h eq) (add 2393 (c199 s h eq) (add 848 (c79 s h eq) (add 2387 (c198 s h eq) (add 851 (c82 s h eq) (add 854 (c85 s h eq) (add 1013 (c111 s h eq) (add 989 (c106 s h eq) (add 893 (c88 s h eq) (add 1032 (c676 s h eq) (add 1760 (c492 s h eq) (add 1763 (c8 s h) (add 609 (c539 s h eq) (add 603 (c538 s h eq) (add 604 (c535 s h eq) (add 606 (c545 s h eq) (add 1034 (c362 s h eq) (add 801 (c331 s h eq) (add 722 (c653 s h eq) (add 496 (c1 s h) (add 917 (c324 s h eq) (add 857 (c484 s h eq) (add 636 (c504 s h eq) (add 720 (c509 s h eq) (add 648 (c529 s h eq) (add 915 (c393 s h eq) (add 675 (c506 s h eq) (add 681 (c507 s h eq) (add 417 (c0 s h) (add 855 (c511 s h eq) (add 803 (c542 s h eq) (add 843 (c3 s h) (add 845 (c378 s h eq) (add 941 (c381 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c678 : Cut (present s) (2^1015) 0 := propagate (add 1664 (c157 s h eq) (add 1793 (c186 s h eq) (add 1667 (c158 s h eq) (add 1694 (c645 s h eq) (add 1670 (c159 s h eq) (add 1799 (c187 s h eq) (add 1673 (c160 s h eq) (add 1676 (c161 s h eq) (add 1679 (c162 s h eq) (add 1685 (c163 s h eq) (add 1649 (c643 s h eq) (add 1688 (c164 s h eq) (add 1691 (c165 s h eq) (add 1571 (c612 s h eq) (add 1655 (c644 s h eq) (add 1625 (c627 s h eq) (add 1700 (c166 s h eq) (add 1829 (c188 s h eq) (add 1703 (c167 s h eq) (add 1832 (c189 s h eq) (add 1577 (c131 s h eq) (add 2219 (c194 s h eq) (add 1835 (c558 s h eq) (add 1580 (c134 s h eq) (add 1838 (c190 s h eq) (add 1583 (c648 s h eq) (add 2225 (c195 s h eq) (add 1841 (c191 s h eq) (add 1595 (c137 s h eq) (add 1601 (c140 s h eq) (add 1604 (c142 s h eq) (add 1607 (c145 s h eq) (add 1739 (c170 s h eq) (add 1613 (c146 s h eq) (add 1616 (c147 s h eq) (add 1745 (c173 s h eq) (add 1619 (c148 s h eq) (add 1748 (c175 s h eq) (add 1622 (c149 s h eq) (add 1751 (c178 s h eq) (add 1559 (c636 s h eq) (add 1757 (c179 s h eq) (add 1790 (c629 s h eq) (add 1784 (c563 s h eq) (add 1766 (c180 s h eq) (add 1769 (c181 s h eq) (add 1643 (c152 s h eq) (add 1772 (c182 s h eq) (add 1775 (c183 s h eq) (add 1796 (c559 s h eq) (add 1652 (c155 s h eq) (add 1781 (c184 s h eq) (add 1697 (c628 s h eq) (add 1787 (c185 s h eq) (add 1661 (c156 s h eq) (add 1647 (c634 s h eq) (add 587 (c622 s h eq) (add 683 (c646 s h eq) (add 939 (c625 s h eq) (add 1035 (c115 s h eq) (add 831 (c624 s h eq) (add 807 (c67 s h eq) (add 936 (c95 s h eq) (add 825 (c72 s h eq) (add 1011 (c109 s h eq) (add 846 (c77 s h eq) (add 849 (c80 s h eq) (add 852 (c83 s h eq) (add 987 (c104 s h eq) (add 891 (c87 s h eq) (add 513 (c21 s h eq) (add 516 (c22 s h eq) (add 519 (c23 s h eq) (add 507 (c639 s h eq) (add 1419 (c126 s h eq) (add 651 (c44 s h eq) (add 531 (c24 s h eq) (add 405 (c637 s h eq) (add 534 (c27 s h eq) (add 537 (c28 s h eq) (add 540 (c640 s h eq) (add 543 (c641 s h eq) (add 678 (c45 s h eq) (add 423 (c9 s h eq) (add 552 (c29 s h eq) (add 732 (c631 s h eq) (add 1323 (c125 s h eq) (add 555 (c30 s h eq) (add 684 (c48 s h eq) (add 687 (c51 s h eq) (add 696 (c54 s h eq) (add 441 (c10 s h eq) (add 699 (c647 s h eq) (add 702 (c57 s h eq) (add 447 (c11 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 711 (c60 s h eq) (add 585 (c630 s h eq) (add 459 (c12 s h eq) (add 591 (c31 s h eq) (add 594 (c34 s h eq) (add 723 (c61 s h eq) (add 2133 (c193 s h eq) (add 597 (c35 s h eq) (add 726 (c64 s h eq) (add 729 (c65 s h eq) (add 735 (c66 s h eq) (add 612 (c36 s h eq) (add 615 (c37 s h eq) (add 489 (c13 s h eq) (add 495 (c638 s h eq) (add 498 (c16 s h eq) (add 627 (c38 s h eq) (add 2037 (c192 s h eq) (add 501 (c17 s h eq) (add 630 (c41 s h eq) (add 633 (c42 s h eq) (add 639 (c43 s h eq) (add 510 (c20 s h eq) (add 1037 (c117 s h eq) (add 809 (c69 s h eq) (add 938 (c97 s h eq) (add 827 (c74 s h eq) (add 833 (c626 s h eq) (add 2393 (c199 s h eq) (add 848 (c79 s h eq) (add 2387 (c198 s h eq) (add 851 (c82 s h eq) (add 854 (c85 s h eq) (add 1013 (c111 s h eq) (add 989 (c106 s h eq) (add 893 (c88 s h eq) (add 801 (c331 s h eq) (add 1034 (c362 s h eq) (add 1760 (c492 s h eq) (add 606 (c545 s h eq) (add 1763 (c8 s h) (add 605 (c536 s h eq) (add 603 (c538 s h eq) (add 609 (c539 s h eq) (add 1032 (c676 s h eq) (add 676 (c677 s h eq) (add 675 (c349 s h eq) (add 855 (c526 s h eq) (add 681 (c530 s h eq) (add 497 (c525 s h eq) (add 722 (c592 s h eq) (add 917 (c324 s h eq) (add 915 (c412 s h eq) (add 857 (c484 s h eq) (add 636 (c504 s h eq) (add 720 (c509 s h eq) (add 648 (c529 s h eq) (add 843 (c3 s h) (add 417 (c0 s h) (add 845 (c378 s h eq) (add 941 (c381 s h eq) (add 803 (c513 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c679 : Cut (present s) (2^676) (2^722) := propagate (add 1647 (c634 s h eq) (add 587 (c622 s h eq) (add 683 (c646 s h eq) (add 605 (c372 s h eq) (add 497 (c525 s h eq) (add 0 (c592 s h eq) (nil (present s)))))))) (by decide +kernel)
include s h eq in
private theorem c680 : Cut (present s) (2^605 ||| 2^1105) 0 := propagate (add 1747 (c620 s h eq) (add 1661 (c156 s h eq) (add 1787 (c185 s h eq) (add 1697 (c628 s h eq) (add 1781 (c184 s h eq) (add 1652 (c155 s h eq) (add 1796 (c559 s h eq) (add 1775 (c183 s h eq) (add 1772 (c182 s h eq) (add 1643 (c152 s h eq) (add 1769 (c181 s h eq) (add 1766 (c180 s h eq) (add 1784 (c563 s h eq) (add 1790 (c629 s h eq) (add 1757 (c179 s h eq) (add 1559 (c636 s h eq) (add 2393 (c199 s h eq) (add 1751 (c178 s h eq) (add 1622 (c149 s h eq) (add 1748 (c175 s h eq) (add 1619 (c148 s h eq) (add 2387 (c198 s h eq) (add 1745 (c173 s h eq) (add 1616 (c147 s h eq) (add 1613 (c146 s h eq) (add 1739 (c170 s h eq) (add 1607 (c145 s h eq) (add 1604 (c142 s h eq) (add 1601 (c140 s h eq) (add 1595 (c137 s h eq) (add 1841 (c191 s h eq) (add 2225 (c195 s h eq) (add 1583 (c648 s h eq) (add 1838 (c190 s h eq) (add 1580 (c134 s h eq) (add 1835 (c558 s h eq) (add 2219 (c194 s h eq) (add 1577 (c131 s h eq) (add 1832 (c189 s h eq) (add 1703 (c167 s h eq) (add 1829 (c188 s h eq) (add 1700 (c166 s h eq) (add 1625 (c627 s h eq) (add 1655 (c644 s h eq) (add 1571 (c612 s h eq) (add 1691 (c165 s h eq) (add 1688 (c164 s h eq) (add 1649 (c643 s h eq) (add 1685 (c163 s h eq) (add 1679 (c162 s h eq) (add 1676 (c161 s h eq) (add 1673 (c160 s h eq) (add 1799 (c187 s h eq) (add 1670 (c159 s h eq) (add 1694 (c645 s h eq) (add 1667 (c158 s h eq) (add 1793 (c186 s h eq) (add 1664 (c157 s h eq) (add 513 (c21 s h eq) (add 516 (c22 s h eq) (add 519 (c23 s h eq) (add 507 (c639 s h eq) (add 1419 (c126 s h eq) (add 651 (c44 s h eq) (add 531 (c24 s h eq) (add 405 (c637 s h eq) (add 534 (c27 s h eq) (add 537 (c28 s h eq) (add 540 (c640 s h eq) (add 543 (c641 s h eq) (add 678 (c45 s h eq) (add 423 (c9 s h eq) (add 552 (c29 s h eq) (add 732 (c631 s h eq) (add 1323 (c125 s h eq) (add 555 (c30 s h eq) (add 684 (c48 s h eq) (add 687 (c51 s h eq) (add 696 (c54 s h eq) (add 441 (c10 s h eq) (add 699 (c647 s h eq) (add 702 (c57 s h eq) (add 447 (c11 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 711 (c60 s h eq) (add 585 (c630 s h eq) (add 459 (c12 s h eq) (add 591 (c31 s h eq) (add 594 (c34 s h eq) (add 723 (c61 s h eq) (add 2133 (c193 s h eq) (add 597 (c35 s h eq) (add 726 (c64 s h eq) (add 729 (c65 s h eq) (add 735 (c66 s h eq) (add 612 (c36 s h eq) (add 615 (c37 s h eq) (add 489 (c13 s h eq) (add 495 (c638 s h eq) (add 498 (c16 s h eq) (add 627 (c38 s h eq) (add 2037 (c192 s h eq) (add 501 (c17 s h eq) (add 630 (c41 s h eq) (add 633 (c42 s h eq) (add 639 (c43 s h eq) (add 510 (c20 s h eq) (add 722 (c494 s h eq) (add 676 (c679 s h eq) (add 1763 (c653 s h eq) (add 1760 (c8 s h) (add 636 (c519 s h eq) (add 606 (c469 s h eq) (add 720 (c364 s h eq) (add 675 (c351 s h eq) (add 417 (c478 s h eq) (add 603 (c479 s h eq) (add 609 (c480 s h eq) (add 648 (c481 s h eq) (add 681 (c482 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c681 : Cut (present s) (2^1105) 0 := propagate (add 1664 (c157 s h eq) (add 1793 (c186 s h eq) (add 1667 (c158 s h eq) (add 1694 (c645 s h eq) (add 1670 (c159 s h eq) (add 1799 (c187 s h eq) (add 1673 (c160 s h eq) (add 1676 (c161 s h eq) (add 1679 (c162 s h eq) (add 1685 (c163 s h eq) (add 1649 (c643 s h eq) (add 1688 (c164 s h eq) (add 1691 (c165 s h eq) (add 1571 (c612 s h eq) (add 1655 (c644 s h eq) (add 1625 (c627 s h eq) (add 1700 (c166 s h eq) (add 1829 (c188 s h eq) (add 1703 (c167 s h eq) (add 1832 (c189 s h eq) (add 1577 (c131 s h eq) (add 1835 (c558 s h eq) (add 1580 (c134 s h eq) (add 1838 (c190 s h eq) (add 1583 (c648 s h eq) (add 1841 (c191 s h eq) (add 1595 (c137 s h eq) (add 1601 (c140 s h eq) (add 1604 (c142 s h eq) (add 1607 (c145 s h eq) (add 1739 (c170 s h eq) (add 1613 (c146 s h eq) (add 1616 (c147 s h eq) (add 1745 (c173 s h eq) (add 2387 (c198 s h eq) (add 1619 (c148 s h eq) (add 1748 (c175 s h eq) (add 1622 (c149 s h eq) (add 1751 (c178 s h eq) (add 2393 (c199 s h eq) (add 1559 (c636 s h eq) (add 1757 (c179 s h eq) (add 1790 (c629 s h eq) (add 1784 (c563 s h eq) (add 1766 (c180 s h eq) (add 1769 (c181 s h eq) (add 1643 (c152 s h eq) (add 1772 (c182 s h eq) (add 1775 (c183 s h eq) (add 1796 (c559 s h eq) (add 1652 (c155 s h eq) (add 1781 (c184 s h eq) (add 1697 (c628 s h eq) (add 1787 (c185 s h eq) (add 1661 (c156 s h eq) (add 1747 (c620 s h eq) (add 533 (c26 s h eq) (add 680 (c47 s h eq) (add 2219 (c194 s h eq) (add 683 (c646 s h eq) (add 686 (c50 s h eq) (add 2225 (c195 s h eq) (add 689 (c53 s h eq) (add 698 (c56 s h eq) (add 701 (c623 s h eq) (add 587 (c622 s h eq) (add 593 (c33 s h eq) (add 725 (c63 s h eq) (add 629 (c40 s h eq) (add 491 (c15 s h eq) (add 509 (c19 s h eq) (add 532 (c25 s h eq) (add 700 (c635 s h eq) (add 679 (c46 s h eq) (add 685 (c49 s h eq) (add 688 (c52 s h eq) (add 697 (c55 s h eq) (add 1468 (c127 s h eq) (add 721 (c650 s h eq) (add 682 (c642 s h eq) (add 592 (c32 s h eq) (add 586 (c621 s h eq) (add 1492 (c128 s h eq) (add 724 (c62 s h eq) (add 628 (c39 s h eq) (add 490 (c14 s h eq) (add 508 (c18 s h eq) (add 513 (c21 s h eq) (add 516 (c22 s h eq) (add 519 (c23 s h eq) (add 507 (c639 s h eq) (add 1419 (c126 s h eq) (add 651 (c44 s h eq) (add 531 (c24 s h eq) (add 405 (c637 s h eq) (add 534 (c27 s h eq) (add 537 (c28 s h eq) (add 540 (c640 s h eq) (add 543 (c641 s h eq) (add 678 (c45 s h eq) (add 423 (c9 s h eq) (add 552 (c29 s h eq) (add 732 (c631 s h eq) (add 1323 (c125 s h eq) (add 555 (c30 s h eq) (add 684 (c48 s h eq) (add 687 (c51 s h eq) (add 696 (c54 s h eq) (add 441 (c10 s h eq) (add 699 (c647 s h eq) (add 702 (c57 s h eq) (add 447 (c11 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 711 (c60 s h eq) (add 585 (c630 s h eq) (add 459 (c12 s h eq) (add 591 (c31 s h eq) (add 594 (c34 s h eq) (add 723 (c61 s h eq) (add 2133 (c193 s h eq) (add 597 (c35 s h eq) (add 726 (c64 s h eq) (add 729 (c65 s h eq) (add 735 (c66 s h eq) (add 612 (c36 s h eq) (add 615 (c37 s h eq) (add 489 (c13 s h eq) (add 495 (c638 s h eq) (add 498 (c16 s h eq) (add 627 (c38 s h eq) (add 2037 (c192 s h eq) (add 501 (c17 s h eq) (add 630 (c41 s h eq) (add 633 (c42 s h eq) (add 639 (c43 s h eq) (add 510 (c20 s h eq) (add 720 (c364 s h eq) (add 722 (c494 s h eq) (add 676 (c679 s h eq) (add 677 (c655 s h eq) (add 1763 (c653 s h eq) (add 1760 (c8 s h) (add 606 (c469 s h eq) (add 636 (c519 s h eq) (add 605 (c680 s h eq) (add 497 (c2 s h) (add 496 (c354 s h eq) (add 604 (c1 s h) (add 675 (c348 s h eq) (add 417 (c515 s h eq) (add 603 (c516 s h eq) (add 609 (c518 s h eq) (add 648 (c520 s h eq) (add 681 (c521 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c682 : Cut (present s) 0 (2^1033) := propagate (add 1105 (c681 s h eq) (add 895 (c89 s h eq) (add 1018 (c112 s h eq) (add 1021 (c113 s h eq) (add 1012 (c110 s h eq) (add 928 (c671 s h eq) (add 874 (c86 s h eq) (add 1000 (c108 s h eq) (add 997 (c107 s h eq) (add 916 (c663 s h eq) (add 892 (c661 s h eq) (add 988 (c105 s h eq) (add 880 (c652 s h eq) (add 853 (c84 s h eq) (add 1108 (c124 s h eq) (add 1492 (c128 s h eq) (add 850 (c81 s h eq) (add 844 (c674 s h eq) (add 976 (c103 s h eq) (add 847 (c78 s h eq) (add 856 (c651 s h eq) (add 970 (c102 s h eq) (add 838 (c76 s h eq) (add 2374 (c197 s h eq) (add 835 (c75 s h eq) (add 802 (c613 s h eq) (add 1084 (c123 s h eq) (add 1468 (c127 s h eq) (add 826 (c73 s h eq) (add 1081 (c122 s h eq) (add 952 (c101 s h eq) (add 949 (c100 s h eq) (add 946 (c99 s h eq) (add 943 (c98 s h eq) (add 814 (c71 s h eq) (add 2350 (c196 s h eq) (add 832 (c614 s h eq) (add 811 (c70 s h eq) (add 937 (c96 s h eq) (add 808 (c68 s h eq) (add 1060 (c121 s h eq) (add 790 (c608 s h eq) (add 1015 (c678 s h eq) (add 991 (c675 s h eq) (add 922 (c94 s h eq) (add 1048 (c120 s h eq) (add 919 (c93 s h eq) (add 994 (c666 s h eq) (add 1045 (c119 s h eq) (add 1039 (c667 s h eq) (add 1042 (c118 s h eq) (add 925 (c664 s h eq) (add 1036 (c116 s h eq) (add 940 (c665 s h eq) (add 904 (c92 s h eq) (add 901 (c91 s h eq) (add 898 (c90 s h eq) (add 1024 (c114 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c683 : Cut (present s) (2^1034) 0 := propagate (add 1033 (c682 s h eq) (add 0 (c363 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c684 : Cut (present s) (2^604) 0 := propagate (add 1033 (c682 s h eq) (add 0 (c409 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c685 : Cut (present s) (2^855) 0 := propagate (add 1033 (c682 s h eq) (add 0 (c500 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c686 : Cut (present s) (2^1032) 0 := propagate (add 1033 (c682 s h eq) (add 0 (c501 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c687 : Cut (present s) (2^648) 0 := propagate (add 1033 (c682 s h eq) (add 0 (c505 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c688 : Cut (present s) 0 (2^722) := propagate (add 532 (c25 s h eq) (add 700 (c635 s h eq) (add 679 (c46 s h eq) (add 604 (c684 s h eq) (add 685 (c49 s h eq) (add 688 (c52 s h eq) (add 697 (c55 s h eq) (add 1468 (c127 s h eq) (add 721 (c650 s h eq) (add 682 (c642 s h eq) (add 592 (c32 s h eq) (add 586 (c621 s h eq) (add 1492 (c128 s h eq) (add 724 (c62 s h eq) (add 628 (c39 s h eq) (add 490 (c14 s h eq) (add 508 (c18 s h eq) (add 533 (c26 s h eq) (add 680 (c47 s h eq) (add 2219 (c194 s h eq) (add 683 (c646 s h eq) (add 686 (c50 s h eq) (add 2225 (c195 s h eq) (add 689 (c53 s h eq) (add 698 (c56 s h eq) (add 701 (c623 s h eq) (add 587 (c622 s h eq) (add 593 (c33 s h eq) (add 725 (c63 s h eq) (add 629 (c40 s h eq) (add 491 (c15 s h eq) (add 509 (c19 s h eq) (add 939 (c625 s h eq) (add 1419 (c126 s h eq) (add 1035 (c115 s h eq) (add 831 (c624 s h eq) (add 855 (c685 s h eq) (add 807 (c67 s h eq) (add 936 (c95 s h eq) (add 1323 (c125 s h eq) (add 1032 (c686 s h eq) (add 825 (c72 s h eq) (add 1011 (c109 s h eq) (add 846 (c77 s h eq) (add 849 (c80 s h eq) (add 852 (c83 s h eq) (add 987 (c104 s h eq) (add 891 (c87 s h eq) (add 676 (c679 s h eq) (add 677 (c655 s h eq) (add 496 (c1 s h) (add 917 (c317 s h eq) (add 497 (c354 s h eq) (add 915 (c393 s h eq) (add 605 (c2 s h) (add 801 (c310 s h eq) (add 843 (c654 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c689 : Cut (present s) (2^917) 0 := propagate (add 722 (c688 s h eq) (add 0 (c324 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c690 : Cut (present s) (2^857) 0 := propagate (add 722 (c688 s h eq) (add 0 (c484 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c691 : Cut (present s) (2^636) 0 := propagate (add 722 (c688 s h eq) (add 0 (c504 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c692 : Cut (present s) (2^720) 0 := propagate (add 722 (c688 s h eq) (add 0 (c509 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c693 : Cut (present s) (2^417 ||| 2^843) 0 := propagate (add 1034 (c683 s h eq) (add 1037 (c117 s h eq) (add 917 (c689 s h eq) (add 809 (c69 s h eq) (add 938 (c97 s h eq) (add 857 (c690 s h eq) (add 827 (c74 s h eq) (add 833 (c626 s h eq) (add 2393 (c199 s h eq) (add 848 (c79 s h eq) (add 2387 (c198 s h eq) (add 851 (c82 s h eq) (add 854 (c85 s h eq) (add 1013 (c111 s h eq) (add 989 (c106 s h eq) (add 893 (c88 s h eq) (add 845 (c378 s h eq) (add 941 (c381 s h eq) (add 803 (c513 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c694 : Cut (present s) (2^417 ||| 2^801) 0 := propagate (add 1661 (c156 s h eq) (add 1787 (c185 s h eq) (add 1697 (c628 s h eq) (add 1781 (c184 s h eq) (add 1652 (c155 s h eq) (add 1796 (c559 s h eq) (add 1775 (c183 s h eq) (add 1772 (c182 s h eq) (add 1643 (c152 s h eq) (add 1769 (c181 s h eq) (add 1766 (c180 s h eq) (add 1784 (c563 s h eq) (add 1790 (c629 s h eq) (add 1757 (c179 s h eq) (add 1559 (c636 s h eq) (add 2393 (c199 s h eq) (add 1751 (c178 s h eq) (add 1622 (c149 s h eq) (add 1748 (c175 s h eq) (add 1619 (c148 s h eq) (add 2387 (c198 s h eq) (add 1745 (c173 s h eq) (add 1616 (c147 s h eq) (add 1613 (c146 s h eq) (add 1739 (c170 s h eq) (add 1607 (c145 s h eq) (add 1604 (c142 s h eq) (add 1601 (c140 s h eq) (add 1595 (c137 s h eq) (add 1841 (c191 s h eq) (add 2225 (c195 s h eq) (add 1583 (c648 s h eq) (add 1838 (c190 s h eq) (add 1580 (c134 s h eq) (add 1835 (c558 s h eq) (add 2219 (c194 s h eq) (add 1577 (c131 s h eq) (add 1832 (c189 s h eq) (add 1703 (c167 s h eq) (add 1829 (c188 s h eq) (add 1700 (c166 s h eq) (add 1625 (c627 s h eq) (add 1655 (c644 s h eq) (add 1571 (c612 s h eq) (add 1691 (c165 s h eq) (add 1688 (c164 s h eq) (add 1649 (c643 s h eq) (add 1685 (c163 s h eq) (add 1679 (c162 s h eq) (add 1676 (c161 s h eq) (add 1673 (c160 s h eq) (add 1799 (c187 s h eq) (add 1670 (c159 s h eq) (add 1694 (c645 s h eq) (add 1667 (c158 s h eq) (add 1793 (c186 s h eq) (add 1664 (c157 s h eq) (add 1760 (c510 s h eq) (add 1763 (c541 s h eq) (add 0 (c8 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c695 : Cut (present s) (2^417) 0 := propagate (add 939 (c625 s h eq) (add 1419 (c126 s h eq) (add 1035 (c115 s h eq) (add 831 (c624 s h eq) (add 855 (c685 s h eq) (add 807 (c67 s h eq) (add 936 (c95 s h eq) (add 1323 (c125 s h eq) (add 1032 (c686 s h eq) (add 825 (c72 s h eq) (add 1011 (c109 s h eq) (add 846 (c77 s h eq) (add 849 (c80 s h eq) (add 852 (c83 s h eq) (add 987 (c104 s h eq) (add 891 (c87 s h eq) (add 915 (c397 s h eq) (add 843 (c693 s h eq) (add 801 (c3 s h) (add 0 (c694 s h eq) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c696 : Cut (present s) (2^603) 0 := propagate (add 1033 (c682 s h eq) (add 1664 (c157 s h eq) (add 1793 (c186 s h eq) (add 1667 (c158 s h eq) (add 1694 (c645 s h eq) (add 1670 (c159 s h eq) (add 1799 (c187 s h eq) (add 1673 (c160 s h eq) (add 1676 (c161 s h eq) (add 1679 (c162 s h eq) (add 1685 (c163 s h eq) (add 1649 (c643 s h eq) (add 1688 (c164 s h eq) (add 1691 (c165 s h eq) (add 1571 (c612 s h eq) (add 1655 (c644 s h eq) (add 1625 (c627 s h eq) (add 1700 (c166 s h eq) (add 1829 (c188 s h eq) (add 1703 (c167 s h eq) (add 1832 (c189 s h eq) (add 1577 (c131 s h eq) (add 2219 (c194 s h eq) (add 1835 (c558 s h eq) (add 1580 (c134 s h eq) (add 1838 (c190 s h eq) (add 1583 (c648 s h eq) (add 2225 (c195 s h eq) (add 1841 (c191 s h eq) (add 1595 (c137 s h eq) (add 1601 (c140 s h eq) (add 1604 (c142 s h eq) (add 1607 (c145 s h eq) (add 1739 (c170 s h eq) (add 1613 (c146 s h eq) (add 1616 (c147 s h eq) (add 1745 (c173 s h eq) (add 2387 (c198 s h eq) (add 1619 (c148 s h eq) (add 1748 (c175 s h eq) (add 1622 (c149 s h eq) (add 1751 (c178 s h eq) (add 2393 (c199 s h eq) (add 1559 (c636 s h eq) (add 1757 (c179 s h eq) (add 1790 (c629 s h eq) (add 1784 (c563 s h eq) (add 1766 (c180 s h eq) (add 1769 (c181 s h eq) (add 1643 (c152 s h eq) (add 1772 (c182 s h eq) (add 1775 (c183 s h eq) (add 1796 (c559 s h eq) (add 1652 (c155 s h eq) (add 1781 (c184 s h eq) (add 1697 (c628 s h eq) (add 1787 (c185 s h eq) (add 1661 (c156 s h eq) (add 1763 (c538 s h eq) (add 1760 (c502 s h eq) (add 0 (c8 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c697 : Cut (present s) (2^606) 0 := propagate (add 1747 (c620 s h eq) (add 1033 (c682 s h eq) (add 1664 (c157 s h eq) (add 1793 (c186 s h eq) (add 1667 (c158 s h eq) (add 1694 (c645 s h eq) (add 1670 (c159 s h eq) (add 1799 (c187 s h eq) (add 1673 (c160 s h eq) (add 1676 (c161 s h eq) (add 1679 (c162 s h eq) (add 1685 (c163 s h eq) (add 1649 (c643 s h eq) (add 1688 (c164 s h eq) (add 1691 (c165 s h eq) (add 1571 (c612 s h eq) (add 1655 (c644 s h eq) (add 1625 (c627 s h eq) (add 1700 (c166 s h eq) (add 1829 (c188 s h eq) (add 1703 (c167 s h eq) (add 1832 (c189 s h eq) (add 1577 (c131 s h eq) (add 2219 (c194 s h eq) (add 1835 (c558 s h eq) (add 1580 (c134 s h eq) (add 1838 (c190 s h eq) (add 1583 (c648 s h eq) (add 2225 (c195 s h eq) (add 1841 (c191 s h eq) (add 1595 (c137 s h eq) (add 1601 (c140 s h eq) (add 1604 (c142 s h eq) (add 1607 (c145 s h eq) (add 1739 (c170 s h eq) (add 1613 (c146 s h eq) (add 1616 (c147 s h eq) (add 1745 (c173 s h eq) (add 2387 (c198 s h eq) (add 1619 (c148 s h eq) (add 1748 (c175 s h eq) (add 1622 (c149 s h eq) (add 1751 (c178 s h eq) (add 2393 (c199 s h eq) (add 1559 (c636 s h eq) (add 1757 (c179 s h eq) (add 1790 (c629 s h eq) (add 1784 (c563 s h eq) (add 1766 (c180 s h eq) (add 1769 (c181 s h eq) (add 1643 (c152 s h eq) (add 1772 (c182 s h eq) (add 1775 (c183 s h eq) (add 1796 (c559 s h eq) (add 1652 (c155 s h eq) (add 1781 (c184 s h eq) (add 1697 (c628 s h eq) (add 1787 (c185 s h eq) (add 1661 (c156 s h eq) (add 1760 (c469 s h eq) (add 1763 (c546 s h eq) (add 0 (c8 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c698 : Cut (present s) (2^675) 0 := propagate (add 722 (c688 s h eq) (add 532 (c25 s h eq) (add 700 (c635 s h eq) (add 679 (c46 s h eq) (add 604 (c684 s h eq) (add 685 (c49 s h eq) (add 688 (c52 s h eq) (add 697 (c55 s h eq) (add 1468 (c127 s h eq) (add 721 (c650 s h eq) (add 682 (c642 s h eq) (add 592 (c32 s h eq) (add 586 (c621 s h eq) (add 1492 (c128 s h eq) (add 724 (c62 s h eq) (add 628 (c39 s h eq) (add 490 (c14 s h eq) (add 508 (c18 s h eq) (add 676 (c349 s h eq) (add 496 (c506 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c699 : Cut (present s) (2^681) 0 := propagate (add 722 (c688 s h eq) (add 532 (c25 s h eq) (add 700 (c635 s h eq) (add 679 (c46 s h eq) (add 604 (c684 s h eq) (add 685 (c49 s h eq) (add 688 (c52 s h eq) (add 697 (c55 s h eq) (add 1468 (c127 s h eq) (add 721 (c650 s h eq) (add 682 (c642 s h eq) (add 592 (c32 s h eq) (add 586 (c621 s h eq) (add 1492 (c128 s h eq) (add 724 (c62 s h eq) (add 628 (c39 s h eq) (add 490 (c14 s h eq) (add 508 (c18 s h eq) (add 496 (c507 s h eq) (add 676 (c530 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c700 : Cut (present s) 0 (2^609) := propagate (add 681 (c699 s h eq) (add 510 (c20 s h eq) (add 639 (c43 s h eq) (add 633 (c42 s h eq) (add 630 (c41 s h eq) (add 501 (c17 s h eq) (add 2037 (c192 s h eq) (add 627 (c38 s h eq) (add 498 (c16 s h eq) (add 495 (c638 s h eq) (add 489 (c13 s h eq) (add 615 (c37 s h eq) (add 612 (c36 s h eq) (add 675 (c698 s h eq) (add 735 (c66 s h eq) (add 603 (c696 s h eq) (add 720 (c692 s h eq) (add 648 (c687 s h eq) (add 729 (c65 s h eq) (add 726 (c64 s h eq) (add 597 (c35 s h eq) (add 2133 (c193 s h eq) (add 723 (c61 s h eq) (add 594 (c34 s h eq) (add 417 (c695 s h eq) (add 591 (c31 s h eq) (add 459 (c12 s h eq) (add 585 (c630 s h eq) (add 711 (c60 s h eq) (add 708 (c59 s h eq) (add 705 (c58 s h eq) (add 447 (c11 s h eq) (add 702 (c57 s h eq) (add 699 (c647 s h eq) (add 441 (c10 s h eq) (add 696 (c54 s h eq) (add 687 (c51 s h eq) (add 684 (c48 s h eq) (add 555 (c30 s h eq) (add 1323 (c125 s h eq) (add 732 (c631 s h eq) (add 552 (c29 s h eq) (add 423 (c9 s h eq) (add 678 (c45 s h eq) (add 636 (c691 s h eq) (add 606 (c697 s h eq) (add 543 (c641 s h eq) (add 540 (c640 s h eq) (add 537 (c28 s h eq) (add 534 (c27 s h eq) (add 405 (c637 s h eq) (add 531 (c24 s h eq) (add 651 (c44 s h eq) (add 1419 (c126 s h eq) (add 507 (c639 s h eq) (add 519 (c23 s h eq) (add 516 (c22 s h eq) (add 513 (c21 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c701 : Cut (present s) (2^1760) 0 := propagate (add 609 (c700 s h eq) (add 1033 (c682 s h eq) (add 0 (c503 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c702 : Cut (present s) (2^1763) 0 := propagate (add 609 (c700 s h eq) (add 0 (c539 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c703 : Cut (present s) 0 0 := propagate (add 1763 (c702 s h eq) (add 1760 (c701 s h eq) (add 1661 (c156 s h eq) (add 1787 (c185 s h eq) (add 1697 (c628 s h eq) (add 1781 (c184 s h eq) (add 1652 (c155 s h eq) (add 1796 (c559 s h eq) (add 1775 (c183 s h eq) (add 1772 (c182 s h eq) (add 1643 (c152 s h eq) (add 1769 (c181 s h eq) (add 1766 (c180 s h eq) (add 1784 (c563 s h eq) (add 1790 (c629 s h eq) (add 1757 (c179 s h eq) (add 1559 (c636 s h eq) (add 2393 (c199 s h eq) (add 1751 (c178 s h eq) (add 1622 (c149 s h eq) (add 1748 (c175 s h eq) (add 1619 (c148 s h eq) (add 2387 (c198 s h eq) (add 1745 (c173 s h eq) (add 1616 (c147 s h eq) (add 1613 (c146 s h eq) (add 1739 (c170 s h eq) (add 1607 (c145 s h eq) (add 1604 (c142 s h eq) (add 1601 (c140 s h eq) (add 1595 (c137 s h eq) (add 1841 (c191 s h eq) (add 2225 (c195 s h eq) (add 1583 (c648 s h eq) (add 1838 (c190 s h eq) (add 1580 (c134 s h eq) (add 1835 (c558 s h eq) (add 2219 (c194 s h eq) (add 1577 (c131 s h eq) (add 1832 (c189 s h eq) (add 1703 (c167 s h eq) (add 1829 (c188 s h eq) (add 1700 (c166 s h eq) (add 1625 (c627 s h eq) (add 1655 (c644 s h eq) (add 1571 (c612 s h eq) (add 1691 (c165 s h eq) (add 1688 (c164 s h eq) (add 1649 (c643 s h eq) (add 1685 (c163 s h eq) (add 1679 (c162 s h eq) (add 1676 (c161 s h eq) (add 1673 (c160 s h eq) (add 1799 (c187 s h eq) (add 1670 (c159 s h eq) (add 1694 (c645 s h eq) (add 1667 (c158 s h eq) (add 1793 (c186 s h eq) (add 1664 (c157 s h eq) (add 0 (c8 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
theorem close : False := c703 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch5x3
