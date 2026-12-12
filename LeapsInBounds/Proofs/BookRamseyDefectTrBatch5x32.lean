module
public import LeapsInBounds.Proofs.BookRamseyDefectTrColorCut
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch5x32
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {r d : Mat} (s : Layout r 5) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 8724817920)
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
private theorem c10 : Cut (present s) (2^441) 0 := oneCut s h eq 441 5138 (by decide +kernel)
include s h eq in
private theorem c11 : Cut (present s) (2^496) 0 := oneCut s h eq 496 5284 (by decide +kernel)
include s h eq in
private theorem c12 : Cut (present s) (2^497) 0 := oneCut s h eq 497 5284 (by decide +kernel)
include s h eq in
private theorem c13 : Cut (present s) (2^498) 0 := oneCut s h eq 498 5158 (by decide +kernel)
include s h eq in
private theorem c14 : Cut (present s) (2^501) 0 := oneCut s h eq 501 5286 (by decide +kernel)
include s h eq in
private theorem c15 : Cut (present s) (2^510) 0 := oneCut s h eq 510 9406 (by decide +kernel)
include s h eq in
private theorem c16 : Cut (present s) (2^516) 0 := oneCut s h eq 516 4268 (by decide +kernel)
include s h eq in
private theorem c17 : Cut (present s) (2^519) 0 := oneCut s h eq 519 4268 (by decide +kernel)
include s h eq in
private theorem c18 : Cut (present s) (2^532) 0 := oneCut s h eq 532 5296 (by decide +kernel)
include s h eq in
private theorem c19 : Cut (present s) (2^533) 0 := oneCut s h eq 533 5296 (by decide +kernel)
include s h eq in
private theorem c20 : Cut (present s) (2^534) 0 := oneCut s h eq 534 4274 (by decide +kernel)
include s h eq in
private theorem c21 : Cut (present s) (2^537) 0 := oneCut s h eq 537 4274 (by decide +kernel)
include s h eq in
private theorem c22 : Cut (present s) (2^540) 0 := oneCut s h eq 540 4276 (by decide +kernel)
include s h eq in
private theorem c23 : Cut (present s) (2^543) 0 := oneCut s h eq 543 4276 (by decide +kernel)
include s h eq in
private theorem c24 : Cut (present s) (2^552) 0 := oneCut s h eq 552 5172 (by decide +kernel)
include s h eq in
private theorem c25 : Cut (present s) (2^555) 0 := oneCut s h eq 555 5304 (by decide +kernel)
include s h eq in
private theorem c26 : Cut (present s) (2^586) 0 := oneCut s h eq 586 5314 (by decide +kernel)
include s h eq in
private theorem c27 : Cut (present s) (2^587) 0 := oneCut s h eq 587 5314 (by decide +kernel)
include s h eq in
private theorem c28 : Cut (present s) (2^594) 0 := oneCut s h eq 594 5190 (by decide +kernel)
include s h eq in
private theorem c29 : Cut (present s) (2^597) 0 := oneCut s h eq 597 5318 (by decide +kernel)
include s h eq in
private theorem c30 : Cut (present s) (2^604) 0 := oneCut s h eq 604 5320 (by decide +kernel)
include s h eq in
private theorem c31 : Cut (present s) (2^605) 0 := oneCut s h eq 605 5320 (by decide +kernel)
include s h eq in
private theorem c32 : Cut (present s) (2^606) 0 := oneCut s h eq 606 4298 (by decide +kernel)
include s h eq in
private theorem c33 : Cut (present s) (2^609) 0 := oneCut s h eq 609 4298 (by decide +kernel)
include s h eq in
private theorem c34 : Cut (present s) (2^612) 0 := oneCut s h eq 612 4300 (by decide +kernel)
include s h eq in
private theorem c35 : Cut (present s) (2^615) 0 := oneCut s h eq 615 4300 (by decide +kernel)
include s h eq in
private theorem c36 : Cut (present s) (2^630) 0 := oneCut s h eq 630 4306 (by decide +kernel)
include s h eq in
private theorem c37 : Cut (present s) (2^633) 0 := oneCut s h eq 633 4306 (by decide +kernel)
include s h eq in
private theorem c38 : Cut (present s) (2^636) 0 := oneCut s h eq 636 9438 (by decide +kernel)
include s h eq in
private theorem c39 : Cut (present s) (2^648) 0 := oneCut s h eq 648 5194 (by decide +kernel)
include s h eq in
private theorem c40 : Cut (present s) (2^651) 0 := oneCut s h eq 651 5336 (by decide +kernel)
include s h eq in
private theorem c41 : Cut (present s) (2^678) 0 := oneCut s h eq 678 5202 (by decide +kernel)
include s h eq in
private theorem c42 : Cut (present s) (2^679) 0 := oneCut s h eq 679 5202 (by decide +kernel)
include s h eq in
private theorem c43 : Cut (present s) (2^680) 0 := oneCut s h eq 680 5202 (by decide +kernel)
include s h eq in
private theorem c44 : Cut (present s) (2^684) 0 := oneCut s h eq 684 5164 (by decide +kernel)
include s h eq in
private theorem c45 : Cut (present s) (2^685) 0 := oneCut s h eq 685 5164 (by decide +kernel)
include s h eq in
private theorem c46 : Cut (present s) (2^686) 0 := oneCut s h eq 686 5164 (by decide +kernel)
include s h eq in
private theorem c47 : Cut (present s) (2^696) 0 := oneCut s h eq 696 5196 (by decide +kernel)
include s h eq in
private theorem c48 : Cut (present s) (2^697) 0 := oneCut s h eq 697 5196 (by decide +kernel)
include s h eq in
private theorem c49 : Cut (present s) (2^698) 0 := oneCut s h eq 698 5196 (by decide +kernel)
include s h eq in
private theorem c50 : Cut (present s) (2^702) 0 := oneCut s h eq 702 4202 (by decide +kernel)
include s h eq in
private theorem c51 : Cut (present s) (2^705) 0 := oneCut s h eq 705 4202 (by decide +kernel)
include s h eq in
private theorem c52 : Cut (present s) (2^708) 0 := oneCut s h eq 708 4204 (by decide +kernel)
include s h eq in
private theorem c53 : Cut (present s) (2^711) 0 := oneCut s h eq 711 4204 (by decide +kernel)
include s h eq in
private theorem c54 : Cut (present s) (2^720) 0 := oneCut s h eq 720 5170 (by decide +kernel)
include s h eq in
private theorem c55 : Cut (present s) (2^721) 0 := oneCut s h eq 721 5170 (by decide +kernel)
include s h eq in
private theorem c56 : Cut (present s) (2^722) 0 := oneCut s h eq 722 5170 (by decide +kernel)
include s h eq in
private theorem c57 : Cut (present s) (2^726) 0 := oneCut s h eq 726 4210 (by decide +kernel)
include s h eq in
private theorem c58 : Cut (present s) (2^729) 0 := oneCut s h eq 729 4210 (by decide +kernel)
include s h eq in
private theorem c59 : Cut (present s) (2^732) 0 := oneCut s h eq 732 4212 (by decide +kernel)
include s h eq in
private theorem c60 : Cut (present s) (2^735) 0 := oneCut s h eq 735 4212 (by decide +kernel)
include s h eq in
private theorem c61 : Cut (present s) (2^807) 0 := oneCut s h eq 807 5388 (by decide +kernel)
include s h eq in
private theorem c62 : Cut (present s) (2^809) 0 := oneCut s h eq 809 5388 (by decide +kernel)
include s h eq in
private theorem c63 : Cut (present s) (2^811) 0 := oneCut s h eq 811 5134 (by decide +kernel)
include s h eq in
private theorem c64 : Cut (present s) (2^814) 0 := oneCut s h eq 814 5390 (by decide +kernel)
include s h eq in
private theorem c65 : Cut (present s) (2^825) 0 := oneCut s h eq 825 5394 (by decide +kernel)
include s h eq in
private theorem c66 : Cut (present s) (2^827) 0 := oneCut s h eq 827 5394 (by decide +kernel)
include s h eq in
private theorem c67 : Cut (present s) (2^835) 0 := oneCut s h eq 835 5142 (by decide +kernel)
include s h eq in
private theorem c68 : Cut (present s) (2^838) 0 := oneCut s h eq 838 5398 (by decide +kernel)
include s h eq in
private theorem c69 : Cut (present s) (2^846) 0 := oneCut s h eq 846 5202 (by decide +kernel)
include s h eq in
private theorem c70 : Cut (present s) (2^847) 0 := oneCut s h eq 847 5202 (by decide +kernel)
include s h eq in
private theorem c71 : Cut (present s) (2^848) 0 := oneCut s h eq 848 5202 (by decide +kernel)
include s h eq in
private theorem c72 : Cut (present s) (2^852) 0 := oneCut s h eq 852 5164 (by decide +kernel)
include s h eq in
private theorem c73 : Cut (present s) (2^853) 0 := oneCut s h eq 853 5164 (by decide +kernel)
include s h eq in
private theorem c74 : Cut (present s) (2^854) 0 := oneCut s h eq 854 5164 (by decide +kernel)
include s h eq in
private theorem c75 : Cut (present s) (2^880) 0 := oneCut s h eq 880 5156 (by decide +kernel)
include s h eq in
private theorem c76 : Cut (present s) (2^895) 0 := oneCut s h eq 895 9582 (by decide +kernel)
include s h eq in
private theorem c77 : Cut (present s) (2^901) 0 := oneCut s h eq 901 4396 (by decide +kernel)
include s h eq in
private theorem c78 : Cut (present s) (2^904) 0 := oneCut s h eq 904 4396 (by decide +kernel)
include s h eq in
private theorem c79 : Cut (present s) (2^915) 0 := oneCut s h eq 915 5424 (by decide +kernel)
include s h eq in
private theorem c80 : Cut (present s) (2^917) 0 := oneCut s h eq 917 5424 (by decide +kernel)
include s h eq in
private theorem c81 : Cut (present s) (2^919) 0 := oneCut s h eq 919 4402 (by decide +kernel)
include s h eq in
private theorem c82 : Cut (present s) (2^922) 0 := oneCut s h eq 922 4402 (by decide +kernel)
include s h eq in
private theorem c83 : Cut (present s) (2^925) 0 := oneCut s h eq 925 4404 (by decide +kernel)
include s h eq in
private theorem c84 : Cut (present s) (2^928) 0 := oneCut s h eq 928 4404 (by decide +kernel)
include s h eq in
private theorem c85 : Cut (present s) (2^936) 0 := oneCut s h eq 936 5172 (by decide +kernel)
include s h eq in
private theorem c86 : Cut (present s) (2^937) 0 := oneCut s h eq 937 5172 (by decide +kernel)
include s h eq in
private theorem c87 : Cut (present s) (2^938) 0 := oneCut s h eq 938 5172 (by decide +kernel)
include s h eq in
private theorem c88 : Cut (present s) (2^943) 0 := oneCut s h eq 943 4154 (by decide +kernel)
include s h eq in
private theorem c89 : Cut (present s) (2^946) 0 := oneCut s h eq 946 4154 (by decide +kernel)
include s h eq in
private theorem c90 : Cut (present s) (2^949) 0 := oneCut s h eq 949 4156 (by decide +kernel)
include s h eq in
private theorem c91 : Cut (present s) (2^952) 0 := oneCut s h eq 952 4156 (by decide +kernel)
include s h eq in
private theorem c92 : Cut (present s) (2^970) 0 := oneCut s h eq 970 5186 (by decide +kernel)
include s h eq in
private theorem c93 : Cut (present s) (2^987) 0 := oneCut s h eq 987 5448 (by decide +kernel)
include s h eq in
private theorem c94 : Cut (present s) (2^989) 0 := oneCut s h eq 989 5448 (by decide +kernel)
include s h eq in
private theorem c95 : Cut (present s) (2^991) 0 := oneCut s h eq 991 4426 (by decide +kernel)
include s h eq in
private theorem c96 : Cut (present s) (2^994) 0 := oneCut s h eq 994 4426 (by decide +kernel)
include s h eq in
private theorem c97 : Cut (present s) (2^997) 0 := oneCut s h eq 997 4428 (by decide +kernel)
include s h eq in
private theorem c98 : Cut (present s) (2^1000) 0 := oneCut s h eq 1000 4428 (by decide +kernel)
include s h eq in
private theorem c99 : Cut (present s) (2^1015) 0 := oneCut s h eq 1015 4434 (by decide +kernel)
include s h eq in
private theorem c100 : Cut (present s) (2^1018) 0 := oneCut s h eq 1018 4434 (by decide +kernel)
include s h eq in
private theorem c101 : Cut (present s) (2^1021) 0 := oneCut s h eq 1021 9590 (by decide +kernel)
include s h eq in
private theorem c102 : Cut (present s) (2^1032) 0 := oneCut s h eq 1032 5194 (by decide +kernel)
include s h eq in
private theorem c103 : Cut (present s) (2^1033) 0 := oneCut s h eq 1033 5194 (by decide +kernel)
include s h eq in
private theorem c104 : Cut (present s) (2^1034) 0 := oneCut s h eq 1034 5194 (by decide +kernel)
include s h eq in
private theorem c105 : Cut (present s) (2^1039) 0 := oneCut s h eq 1039 4186 (by decide +kernel)
include s h eq in
private theorem c106 : Cut (present s) (2^1042) 0 := oneCut s h eq 1042 4186 (by decide +kernel)
include s h eq in
private theorem c107 : Cut (present s) (2^1045) 0 := oneCut s h eq 1045 4188 (by decide +kernel)
include s h eq in
private theorem c108 : Cut (present s) (2^1048) 0 := oneCut s h eq 1048 4188 (by decide +kernel)
include s h eq in
private theorem c109 : Cut (present s) (2^1081) 0 := oneCut s h eq 1081 5196 (by decide +kernel)
include s h eq in
private theorem c110 : Cut (present s) (2^1084) 0 := oneCut s h eq 1084 5480 (by decide +kernel)
include s h eq in
private theorem c111 : Cut (present s) (2^1105) 0 := oneCut s h eq 1105 5170 (by decide +kernel)
include s h eq in
private theorem c112 : Cut (present s) (2^1108) 0 := oneCut s h eq 1108 5488 (by decide +kernel)
include s h eq in
private theorem c113 : Cut (present s) (2^1323) 0 := oneCut s h eq 1323 5172 (by decide +kernel)
include s h eq in
private theorem c114 : Cut (present s) (2^1419) 0 := oneCut s h eq 1419 5194 (by decide +kernel)
include s h eq in
private theorem c115 : Cut (present s) (2^1468) 0 := oneCut s h eq 1468 5196 (by decide +kernel)
include s h eq in
private theorem c116 : Cut (present s) (2^1492) 0 := oneCut s h eq 1492 5170 (by decide +kernel)
include s h eq in
private theorem c117 : Cut (present s) (2^1575) 0 := oneCut s h eq 1575 5644 (by decide +kernel)
include s h eq in
private theorem c118 : Cut (present s) (2^1576) 0 := oneCut s h eq 1576 5644 (by decide +kernel)
include s h eq in
private theorem c119 : Cut (present s) (2^1578) 0 := oneCut s h eq 1578 5196 (by decide +kernel)
include s h eq in
private theorem c120 : Cut (present s) (2^1579) 0 := oneCut s h eq 1579 5196 (by decide +kernel)
include s h eq in
private theorem c121 : Cut (present s) (2^1580) 0 := oneCut s h eq 1580 5196 (by decide +kernel)
include s h eq in
private theorem c122 : Cut (present s) (2^1593) 0 := oneCut s h eq 1593 5650 (by decide +kernel)
include s h eq in
private theorem c123 : Cut (present s) (2^1594) 0 := oneCut s h eq 1594 5650 (by decide +kernel)
include s h eq in
private theorem c124 : Cut (present s) (2^1602) 0 := oneCut s h eq 1602 5170 (by decide +kernel)
include s h eq in
private theorem c125 : Cut (present s) (2^1603) 0 := oneCut s h eq 1603 5170 (by decide +kernel)
include s h eq in
private theorem c126 : Cut (present s) (2^1604) 0 := oneCut s h eq 1604 5170 (by decide +kernel)
include s h eq in
private theorem c127 : Cut (present s) (2^1616) 0 := oneCut s h eq 1616 5146 (by decide +kernel)
include s h eq in
private theorem c128 : Cut (present s) (2^1619) 0 := oneCut s h eq 1619 5658 (by decide +kernel)
include s h eq in
private theorem c129 : Cut (present s) (2^1622) 0 := oneCut s h eq 1622 5148 (by decide +kernel)
include s h eq in
private theorem c130 : Cut (present s) (2^1625) 0 := oneCut s h eq 1625 5660 (by decide +kernel)
include s h eq in
private theorem c131 : Cut (present s) (2^1647) 0 := oneCut s h eq 1647 5668 (by decide +kernel)
include s h eq in
private theorem c132 : Cut (present s) (2^1648) 0 := oneCut s h eq 1648 5668 (by decide +kernel)
include s h eq in
private theorem c133 : Cut (present s) (2^1650) 0 := oneCut s h eq 1650 5172 (by decide +kernel)
include s h eq in
private theorem c134 : Cut (present s) (2^1651) 0 := oneCut s h eq 1651 5172 (by decide +kernel)
include s h eq in
private theorem c135 : Cut (present s) (2^1652) 0 := oneCut s h eq 1652 5172 (by decide +kernel)
include s h eq in
private theorem c136 : Cut (present s) (2^1664) 0 := oneCut s h eq 1664 9850 (by decide +kernel)
include s h eq in
private theorem c137 : Cut (present s) (2^1670) 0 := oneCut s h eq 1670 4652 (by decide +kernel)
include s h eq in
private theorem c138 : Cut (present s) (2^1673) 0 := oneCut s h eq 1673 4652 (by decide +kernel)
include s h eq in
private theorem c139 : Cut (present s) (2^1676) 0 := oneCut s h eq 1676 4142 (by decide +kernel)
include s h eq in
private theorem c140 : Cut (present s) (2^1679) 0 := oneCut s h eq 1679 4142 (by decide +kernel)
include s h eq in
private theorem c141 : Cut (present s) (2^1685) 0 := oneCut s h eq 1685 5168 (by decide +kernel)
include s h eq in
private theorem c142 : Cut (present s) (2^1688) 0 := oneCut s h eq 1688 4658 (by decide +kernel)
include s h eq in
private theorem c143 : Cut (present s) (2^1691) 0 := oneCut s h eq 1691 4658 (by decide +kernel)
include s h eq in
private theorem c144 : Cut (present s) (2^1694) 0 := oneCut s h eq 1694 4660 (by decide +kernel)
include s h eq in
private theorem c145 : Cut (present s) (2^1697) 0 := oneCut s h eq 1697 4660 (by decide +kernel)
include s h eq in
private theorem c146 : Cut (present s) (2^1700) 0 := oneCut s h eq 1700 4150 (by decide +kernel)
include s h eq in
private theorem c147 : Cut (present s) (2^1703) 0 := oneCut s h eq 1703 4150 (by decide +kernel)
include s h eq in
private theorem c148 : Cut (present s) (2^1737) 0 := oneCut s h eq 1737 5698 (by decide +kernel)
include s h eq in
private theorem c149 : Cut (present s) (2^1738) 0 := oneCut s h eq 1738 5698 (by decide +kernel)
include s h eq in
private theorem c150 : Cut (present s) (2^1746) 0 := oneCut s h eq 1746 5194 (by decide +kernel)
include s h eq in
private theorem c151 : Cut (present s) (2^1747) 0 := oneCut s h eq 1747 5194 (by decide +kernel)
include s h eq in
private theorem c152 : Cut (present s) (2^1748) 0 := oneCut s h eq 1748 5194 (by decide +kernel)
include s h eq in
private theorem c153 : Cut (present s) (2^1757) 0 := oneCut s h eq 1757 5192 (by decide +kernel)
include s h eq in
private theorem c154 : Cut (present s) (2^1760) 0 := oneCut s h eq 1760 4682 (by decide +kernel)
include s h eq in
private theorem c155 : Cut (present s) (2^1763) 0 := oneCut s h eq 1763 4682 (by decide +kernel)
include s h eq in
private theorem c156 : Cut (present s) (2^1766) 0 := oneCut s h eq 1766 4684 (by decide +kernel)
include s h eq in
private theorem c157 : Cut (present s) (2^1769) 0 := oneCut s h eq 1769 4684 (by decide +kernel)
include s h eq in
private theorem c158 : Cut (present s) (2^1772) 0 := oneCut s h eq 1772 4174 (by decide +kernel)
include s h eq in
private theorem c159 : Cut (present s) (2^1775) 0 := oneCut s h eq 1775 4174 (by decide +kernel)
include s h eq in
private theorem c160 : Cut (present s) (2^1784) 0 := oneCut s h eq 1784 4690 (by decide +kernel)
include s h eq in
private theorem c161 : Cut (present s) (2^1787) 0 := oneCut s h eq 1787 4690 (by decide +kernel)
include s h eq in
private theorem c162 : Cut (present s) (2^1790) 0 := oneCut s h eq 1790 9852 (by decide +kernel)
include s h eq in
private theorem c163 : Cut (present s) (2^1796) 0 := oneCut s h eq 1796 4182 (by decide +kernel)
include s h eq in
private theorem c164 : Cut (present s) (2^1799) 0 := oneCut s h eq 1799 4182 (by decide +kernel)
include s h eq in
private theorem c165 : Cut (present s) (2^1832) 0 := oneCut s h eq 1832 5202 (by decide +kernel)
include s h eq in
private theorem c166 : Cut (present s) (2^1835) 0 := oneCut s h eq 1835 5730 (by decide +kernel)
include s h eq in
private theorem c167 : Cut (present s) (2^1838) 0 := oneCut s h eq 1838 5164 (by decide +kernel)
include s h eq in
private theorem c168 : Cut (present s) (2^1841) 0 := oneCut s h eq 1841 5732 (by decide +kernel)
include s h eq in
private theorem c169 : Cut (present s) (2^2037) 0 := oneCut s h eq 2037 5172 (by decide +kernel)
include s h eq in
private theorem c170 : Cut (present s) (2^2133) 0 := oneCut s h eq 2133 5194 (by decide +kernel)
include s h eq in
private theorem c171 : Cut (present s) (2^2219) 0 := oneCut s h eq 2219 5202 (by decide +kernel)
include s h eq in
private theorem c172 : Cut (present s) (2^2225) 0 := oneCut s h eq 2225 5164 (by decide +kernel)
include s h eq in
private theorem c173 : Cut (present s) (2^2350) 0 := oneCut s h eq 2350 5196 (by decide +kernel)
include s h eq in
private theorem c174 : Cut (present s) (2^2374) 0 := oneCut s h eq 2374 5170 (by decide +kernel)
include s h eq in
private theorem c175 : Cut (present s) (2^2387) 0 := oneCut s h eq 2387 5202 (by decide +kernel)
include s h eq in
private theorem c176 : Cut (present s) (2^2393) 0 := oneCut s h eq 2393 5164 (by decide +kernel)
include s h eq in
private theorem c177 : Cut (present s) (2^490 ||| 2^491) 0 := pairCut s h eq 491 490 273420364 (by decide +kernel)
include s h eq in
private theorem c178 : Cut (present s) (2^490 ||| 2^701) 0 := pairCut s h eq 701 490 75502668 (by decide +kernel)
include s h eq in
private theorem c179 : Cut (present s) (2^490 ||| 2^725) 0 := pairCut s h eq 725 490 338826418 (by decide +kernel)
include s h eq in
private theorem c180 : Cut (present s) (2^490 ||| 2^857) 0 := pairCut s h eq 857 490 75502860 (by decide +kernel)
include s h eq in
private theorem c181 : Cut (present s) (2^490 ||| 2^893) 0 := pairCut s h eq 893 490 469833874 (by decide +kernel)
include s h eq in
private theorem c182 : Cut (present s) (2^490 ||| 2^1569) 0 := pairCut s h eq 1569 490 469833288 (by decide +kernel)
include s h eq in
private theorem c183 : Cut (present s) (2^490 ||| 2^1641) 0 := pairCut s h eq 1641 490 273420364 (by decide +kernel)
include s h eq in
private theorem c184 : Cut (present s) (2^490 ||| 2^1570) 0 := pairCut s h eq 1570 490 201332296 (by decide +kernel)
include s h eq in
private theorem c185 : Cut (present s) (2^490 ||| 2^1582) 0 := pairCut s h eq 1582 490 75502668 (by decide +kernel)
include s h eq in
private theorem c186 : Cut (present s) (2^490 ||| 2^1606) 0 := pairCut s h eq 1606 490 338828434 (by decide +kernel)
include s h eq in
private theorem c187 : Cut (present s) (2^490 ||| 2^1642) 0 := pairCut s h eq 1642 490 273420364 (by decide +kernel)
include s h eq in
private theorem c188 : Cut (present s) (2^490 ||| 2^1744) 0 := pairCut s h eq 1744 490 469833288 (by decide +kernel)
include s h eq in
private theorem c189 : Cut (present s) (2^490 ||| 2^1750) 0 := pairCut s h eq 1750 490 201332296 (by decide +kernel)
include s h eq in
private theorem c190 : Cut (present s) (2^405 ||| 2^490) 0 := pairCut s h eq 405 490 8519810 (by decide +kernel)
include s h eq in
private theorem c191 : Cut (present s) (2^417 ||| 2^490) 0 := pairCut s h eq 417 490 8519810 (by decide +kernel)
include s h eq in
private theorem c192 : Cut (present s) (2^489 ||| 2^490) 0 := pairCut s h eq 489 490 273420364 (by decide +kernel)
include s h eq in
private theorem c193 : Cut (present s) (2^490 ||| 2^826) 0 := pairCut s h eq 826 490 273420364 (by decide +kernel)
include s h eq in
private theorem c194 : Cut (present s) (2^490 ||| 2^801 ||| 2^1558) 0 := manyCut s h eq {490,801,1558} {2,3,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c195 : Cut (present s) (2^490 ||| 2^891) 0 := pairCut s h eq 891 490 469833874 (by decide +kernel)
include s h eq in
private theorem c196 : Cut (present s) (2^939 ||| 2^1558) 0 := pairCut s h eq 939 1558 100668720 (by decide +kernel)
include s h eq in
private theorem c197 : Cut (present s) (2^490 ||| 2^803 ||| 2^1558) 0 := manyCut s h eq {490,803,1558} {2,3,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c198 : Cut (present s) (2^1557 ||| 2^1558) 0 := pairCut s h eq 1557 1558 201333761 (by decide +kernel)
include s h eq in
private theorem c199 : Cut (present s) (2^490 ||| 2^513) 0 := pairCut s h eq 513 490 8519810 (by decide +kernel)
include s h eq in
private theorem c200 : Cut (present s) (2^490 ||| 2^531) 0 := pairCut s h eq 531 490 273420364 (by decide +kernel)
include s h eq in
private theorem c201 : Cut (present s) (2^490 ||| 2^585) 0 := pairCut s h eq 585 490 8519810 (by decide +kernel)
include s h eq in
private theorem c202 : Cut (present s) (2^790 ||| 2^1558) 0 := pairCut s h eq 790 1558 336010241 (by decide +kernel)
include s h eq in
private theorem c203 : Cut (present s) (2^1558 ||| 2^1559) 0 := pairCut s h eq 1559 1558 201333761 (by decide +kernel)
include s h eq in
private theorem c204 : Cut (present s) (2^490 ||| 2^1558 ||| 2^1571) 0 := manyCut s h eq {490,1558,1571} {2,3,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c205 : Cut (present s) (2^490 ||| 2^1583) 0 := pairCut s h eq 1583 490 75502668 (by decide +kernel)
include s h eq in
private theorem c206 : Cut (present s) (2^490 ||| 2^1595) 0 := pairCut s h eq 1595 490 273420364 (by decide +kernel)
include s h eq in
private theorem c207 : Cut (present s) (2^629 ||| 2^1558 ||| 2^1581) 0 := manyCut s h eq {629,1558,1581} {1,2,3} {2} 1 (by decide +kernel)
include s h eq in
private theorem c208 : Cut (present s) (2^677 ||| 2^1558 ||| 2^1581) 0 := manyCut s h eq {677,1558,1581} {1,2,3} {2} 1 (by decide +kernel)
include s h eq in
private theorem c209 : Cut (present s) (2^831 ||| 2^1581) 0 := pairCut s h eq 831 1581 201333320 (by decide +kernel)
include s h eq in
private theorem c210 : Cut (present s) (2^855 ||| 2^1581) 0 := pairCut s h eq 855 1581 786444 (by decide +kernel)
include s h eq in
private theorem c211 : Cut (present s) (2^939 ||| 2^1581) 0 := pairCut s h eq 939 1581 100668720 (by decide +kernel)
include s h eq in
private theorem c212 : Cut (present s) (2^1011 ||| 2^1558 ||| 2^1581) 0 := manyCut s h eq {1011,1558,1581} {1,2,3} {2} 1 (by decide +kernel)
include s h eq in
private theorem c213 : Cut (present s) (2^1035 ||| 2^1581) 0 := pairCut s h eq 1035 1581 340401736 (by decide +kernel)
include s h eq in
private theorem c214 : Cut (present s) (2^833 ||| 2^1581) 0 := pairCut s h eq 833 1581 470096456 (by decide +kernel)
include s h eq in
private theorem c215 : Cut (present s) (2^405 ||| 2^1581) 0 := pairCut s h eq 405 1581 336009800 (by decide +kernel)
include s h eq in
private theorem c216 : Cut (present s) (2^447 ||| 2^1581) 0 := pairCut s h eq 447 1581 201333320 (by decide +kernel)
include s h eq in
private theorem c217 : Cut (present s) (2^489 ||| 2^1581) 0 := pairCut s h eq 489 1581 201332812 (by decide +kernel)
include s h eq in
private theorem c218 : Cut (present s) (2^495 ||| 2^1581) 0 := pairCut s h eq 495 1581 67377736 (by decide +kernel)
include s h eq in
private theorem c219 : Cut (present s) (2^790 ||| 2^1581) 0 := pairCut s h eq 790 1581 336009800 (by decide +kernel)
include s h eq in
private theorem c220 : Cut (present s) (2^808 ||| 2^1581) 0 := pairCut s h eq 808 1581 786444 (by decide +kernel)
include s h eq in
private theorem c221 : Cut (present s) (2^826 ||| 2^1581) 0 := pairCut s h eq 826 1581 67246156 (by decide +kernel)
include s h eq in
private theorem c222 : Cut (present s) (2^832 ||| 2^1581) 0 := pairCut s h eq 832 1581 470096456 (by decide +kernel)
include s h eq in
private theorem c223 : Cut (present s) (2^856 ||| 2^1581) 0 := pairCut s h eq 856 1581 786444 (by decide +kernel)
include s h eq in
private theorem c224 : Cut (present s) (2^1571 ||| 2^1581) 0 := pairCut s h eq 1571 1581 34079240 (by decide +kernel)
include s h eq in
private theorem c225 : Cut (present s) (2^1577 ||| 2^1581) 0 := pairCut s h eq 1577 1581 786444 (by decide +kernel)
include s h eq in
private theorem c226 : Cut (present s) (2^1581 ||| 2^1583) 0 := pairCut s h eq 1583 1581 786444 (by decide +kernel)
include s h eq in
private theorem c227 : Cut (present s) (2^1581 ||| 2^1595) 0 := pairCut s h eq 1595 1581 336795724 (by decide +kernel)
include s h eq in
private theorem c228 : Cut (present s) (2^1558 ||| 2^1581 ||| 2^1601) 0 := manyCut s h eq {1558,1581,1601} {2} {2} 0 (by decide +kernel)
include s h eq in
private theorem c229 : Cut (present s) (2^1581 ||| 2^1607) 0 := pairCut s h eq 1607 1581 303960606 (by decide +kernel)
include s h eq in
private theorem c230 : Cut (present s) (2^1581 ||| 2^1643) 0 := pairCut s h eq 1643 1581 167778380 (by decide +kernel)
include s h eq in
private theorem c231 : Cut (present s) (2^1581 ||| 2^1655) 0 := pairCut s h eq 1655 1581 305009198 (by decide +kernel)
include s h eq in
private theorem c232 : Cut (present s) (2^1581 ||| 2^1661) 0 := pairCut s h eq 1661 1581 34079240 (by decide +kernel)
include s h eq in
private theorem c233 : Cut (present s) (2^1581 ||| 2^1667) 0 := pairCut s h eq 1667 1581 34079240 (by decide +kernel)
include s h eq in
private theorem c234 : Cut (present s) (2^490 ||| 2^1558 ||| 2^1739) 0 := manyCut s h eq {490,1558,1739} {2,3,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c235 : Cut (present s) (2^1581 ||| 2^1745) 0 := pairCut s h eq 1745 1581 374086220 (by decide +kernel)
include s h eq in
private theorem c236 : Cut (present s) (2^1581 ||| 2^1751) 0 := pairCut s h eq 1751 1581 273551438 (by decide +kernel)
include s h eq in
private theorem c237 : Cut (present s) (2^1581 ||| 2^1793) 0 := pairCut s h eq 1793 1581 100670028 (by decide +kernel)
include s h eq in
private theorem c238 : Cut (present s) (2^490 ||| 2^1829) 0 := pairCut s h eq 1829 490 469833874 (by decide +kernel)
include s h eq in
private theorem c239 : Cut (present s) (2^509 ||| 2^1781) 0 := pairCut s h eq 509 1781 469832844 (by decide +kernel)
include s h eq in
private theorem c240 : Cut (present s) (2^593 ||| 2^1781) 0 := pairCut s h eq 593 1781 201331852 (by decide +kernel)
include s h eq in
private theorem c241 : Cut (present s) (2^701 ||| 2^1781) 0 := pairCut s h eq 701 1781 201331852 (by decide +kernel)
include s h eq in
private theorem c242 : Cut (present s) (2^593 ||| 2^1599) 0 := pairCut s h eq 593 1599 469834288 (by decide +kernel)
include s h eq in
private theorem c243 : Cut (present s) (2^801 ||| 2^1599) 0 := pairCut s h eq 801 1599 469833026 (by decide +kernel)
include s h eq in
private theorem c244 : Cut (present s) (2^831 ||| 2^1599) 0 := pairCut s h eq 831 1599 273289290 (by decide +kernel)
include s h eq in
private theorem c245 : Cut (present s) (2^849 ||| 2^1599) 0 := pairCut s h eq 849 1599 201332034 (by decide +kernel)
include s h eq in
private theorem c246 : Cut (present s) (2^939 ||| 2^1599) 0 := pairCut s h eq 939 1599 338959920 (by decide +kernel)
include s h eq in
private theorem c247 : Cut (present s) (2^1011 ||| 2^1599) 0 := pairCut s h eq 1011 1599 201332034 (by decide +kernel)
include s h eq in
private theorem c248 : Cut (present s) (2^1035 ||| 2^1599) 0 := pairCut s h eq 1035 1599 100668490 (by decide +kernel)
include s h eq in
private theorem c249 : Cut (present s) (2^833 ||| 2^1599) 0 := pairCut s h eq 833 1599 273289290 (by decide +kernel)
include s h eq in
private theorem c250 : Cut (present s) (2^851 ||| 2^1599) 0 := pairCut s h eq 851 1599 470881602 (by decide +kernel)
include s h eq in
private theorem c251 : Cut (present s) (2^405 ||| 2^1599) 0 := pairCut s h eq 405 1599 201333296 (by decide +kernel)
include s h eq in
private theorem c252 : Cut (present s) (2^417 ||| 2^1599) 0 := pairCut s h eq 417 1599 469832842 (by decide +kernel)
include s h eq in
private theorem c253 : Cut (present s) (2^447 ||| 2^1599) 0 := pairCut s h eq 447 1599 273289290 (by decide +kernel)
include s h eq in
private theorem c254 : Cut (present s) (2^495 ||| 2^1599) 0 := pairCut s h eq 495 1599 273289290 (by decide +kernel)
include s h eq in
private theorem c255 : Cut (present s) (2^790 ||| 2^1599) 0 := pairCut s h eq 790 1599 469834288 (by decide +kernel)
include s h eq in
private theorem c256 : Cut (present s) (2^808 ||| 2^1599) 0 := pairCut s h eq 808 1599 67377712 (by decide +kernel)
include s h eq in
private theorem c257 : Cut (present s) (2^832 ||| 2^1599) 0 := pairCut s h eq 832 1599 273289290 (by decide +kernel)
include s h eq in
private theorem c258 : Cut (present s) (2^1595 ||| 2^1599) 0 := pairCut s h eq 1595 1599 34603536 (by decide +kernel)
include s h eq in
private theorem c259 : Cut (present s) (2^1599 ||| 2^1607) 0 := pairCut s h eq 1607 1599 34603536 (by decide +kernel)
include s h eq in
private theorem c260 : Cut (present s) (2^490 ||| 2^1643) 0 := pairCut s h eq 1643 490 273420364 (by decide +kernel)
include s h eq in
private theorem c261 : Cut (present s) (2^490 ||| 2^1661) 0 := pairCut s h eq 1661 490 469833874 (by decide +kernel)
include s h eq in
private theorem c262 : Cut (present s) (2^1599 ||| 2^1793) 0 := pairCut s h eq 1793 1599 34603536 (by decide +kernel)
include s h eq in
private theorem c263 : Cut (present s) (2^629 ||| 2^843 ||| 2^1599) 0 := manyCut s h eq {629,843,1599} {1,2,3,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c264 : Cut (present s) (2^683 ||| 2^843) 0 := pairCut s h eq 683 843 83891394 (by decide +kernel)
include s h eq in
private theorem c265 : Cut (present s) (2^689 ||| 2^843) 0 := pairCut s h eq 689 843 83891364 (by decide +kernel)
include s h eq in
private theorem c266 : Cut (present s) (2^843 ||| 2^845) 0 := pairCut s h eq 845 843 201333761 (by decide +kernel)
include s h eq in
private theorem c267 : Cut (present s) (2^843 ||| 2^941 ||| 2^1558) 0 := manyCut s h eq {843,941,1558} {3,4,5} {1} 1 (by decide +kernel)
include s h eq in
private theorem c268 : Cut (present s) (2^1013 ||| 2^1599) 0 := pairCut s h eq 1013 1599 469833026 (by decide +kernel)
include s h eq in
private theorem c269 : Cut (present s) (2^490 ||| 2^1037 ||| 2^1558) 0 := manyCut s h eq {490,1037,1558} {3,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c270 : Cut (present s) (2^490 ||| 2^677 ||| 2^855) 0 := manyCut s h eq {490,677,855} {2,3,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c271 : Cut (present s) (2^725 ||| 2^855) 0 := pairCut s h eq 725 855 68163852 (by decide +kernel)
include s h eq in
private theorem c272 : Cut (present s) (2^833 ||| 2^855) 0 := pairCut s h eq 833 855 17039620 (by decide +kernel)
include s h eq in
private theorem c273 : Cut (present s) (2^490 ||| 2^845 ||| 2^855) 0 := manyCut s h eq {490,845,855} {2,3,4} {1} 1 (by decide +kernel)
include s h eq in
private theorem c274 : Cut (present s) (2^855 ||| 2^857) 0 := pairCut s h eq 857 855 786444 (by decide +kernel)
include s h eq in
private theorem c275 : Cut (present s) (2^855 ||| 2^893) 0 := pairCut s h eq 893 855 83892524 (by decide +kernel)
include s h eq in
private theorem c276 : Cut (present s) (2^855 ||| 2^941) 0 := pairCut s h eq 941 855 272371772 (by decide +kernel)
include s h eq in
private theorem c277 : Cut (present s) (2^855 ||| 2^1013) 0 := pairCut s h eq 1013 855 83892268 (by decide +kernel)
include s h eq in
private theorem c278 : Cut (present s) (2^855 ||| 2^1037) 0 := pairCut s h eq 1037 855 291246428 (by decide +kernel)
include s h eq in
private theorem c279 : Cut (present s) (2^509 ||| 2^1558 ||| 2^1605) 0 := manyCut s h eq {509,1558,1605} {1,2,4} {2} 1 (by decide +kernel)
include s h eq in
private theorem c280 : Cut (present s) (2^677 ||| 2^1558 ||| 2^1605) 0 := manyCut s h eq {677,1558,1605} {1,2,4} {2} 1 (by decide +kernel)
include s h eq in
private theorem c281 : Cut (present s) (2^801 ||| 2^1605) 0 := pairCut s h eq 801 1605 201333296 (by decide +kernel)
include s h eq in
private theorem c282 : Cut (present s) (2^831 ||| 2^1558 ||| 2^1605) 0 := manyCut s h eq {831,1558,1605} {3,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c283 : Cut (present s) (2^849 ||| 2^1605) 0 := pairCut s h eq 849 1605 1179666 (by decide +kernel)
include s h eq in
private theorem c284 : Cut (present s) (2^803 ||| 2^1605) 0 := pairCut s h eq 803 1605 469965360 (by decide +kernel)
include s h eq in
private theorem c285 : Cut (present s) (2^833 ||| 2^1558 ||| 2^1605) 0 := manyCut s h eq {833,1558,1605} {3,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c286 : Cut (present s) (2^851 ||| 2^1605) 0 := pairCut s h eq 851 1605 1179666 (by decide +kernel)
include s h eq in
private theorem c287 : Cut (present s) (2^405 ||| 2^1605) 0 := pairCut s h eq 405 1605 336009776 (by decide +kernel)
include s h eq in
private theorem c288 : Cut (present s) (2^417 ||| 2^1605) 0 := pairCut s h eq 417 1605 201333296 (by decide +kernel)
include s h eq in
private theorem c289 : Cut (present s) (2^495 ||| 2^1605) 0 := pairCut s h eq 495 1605 67377682 (by decide +kernel)
include s h eq in
private theorem c290 : Cut (present s) (2^531 ||| 2^1605) 0 := pairCut s h eq 531 1605 68164656 (by decide +kernel)
include s h eq in
private theorem c291 : Cut (present s) (2^585 ||| 2^1605) 0 := pairCut s h eq 585 1605 67246640 (by decide +kernel)
include s h eq in
private theorem c292 : Cut (present s) (2^591 ||| 2^1605) 0 := pairCut s h eq 591 1605 201332786 (by decide +kernel)
include s h eq in
private theorem c293 : Cut (present s) (2^603 ||| 2^1605) 0 := pairCut s h eq 603 1605 271978550 (by decide +kernel)
include s h eq in
private theorem c294 : Cut (present s) (2^790 ||| 2^1605) 0 := pairCut s h eq 790 1605 336009776 (by decide +kernel)
include s h eq in
private theorem c295 : Cut (present s) (2^802 ||| 2^1605) 0 := pairCut s h eq 802 1605 469965360 (by decide +kernel)
include s h eq in
private theorem c296 : Cut (present s) (2^1577 ||| 2^1605) 0 := pairCut s h eq 1577 1605 336402482 (by decide +kernel)
include s h eq in
private theorem c297 : Cut (present s) (2^1583 ||| 2^1605) 0 := pairCut s h eq 1583 1605 303960606 (by decide +kernel)
include s h eq in
private theorem c298 : Cut (present s) (2^1595 ||| 2^1605) 0 := pairCut s h eq 1595 1605 1179666 (by decide +kernel)
include s h eq in
private theorem c299 : Cut (present s) (2^1601 ||| 2^1605) 0 := pairCut s h eq 1601 1605 34603536 (by decide +kernel)
include s h eq in
private theorem c300 : Cut (present s) (2^1605 ||| 2^1607) 0 := pairCut s h eq 1607 1605 1179666 (by decide +kernel)
include s h eq in
private theorem c301 : Cut (present s) (2^1605 ||| 2^1643) 0 := pairCut s h eq 1643 1605 372382258 (by decide +kernel)
include s h eq in
private theorem c302 : Cut (present s) (2^1605 ||| 2^1655) 0 := pairCut s h eq 1655 1605 271978550 (by decide +kernel)
include s h eq in
private theorem c303 : Cut (present s) (2^1605 ||| 2^1667) 0 := pairCut s h eq 1667 1605 100670002 (by decide +kernel)
include s h eq in
private theorem c304 : Cut (present s) (2^1605 ||| 2^1745) 0 := pairCut s h eq 1745 1605 167778354 (by decide +kernel)
include s h eq in
private theorem c305 : Cut (present s) (2^1605 ||| 2^1751) 0 := pairCut s h eq 1751 1605 307630678 (by decide +kernel)
include s h eq in
private theorem c306 : Cut (present s) (2^1605 ||| 2^1781) 0 := pairCut s h eq 1781 1605 34603536 (by decide +kernel)
include s h eq in
private theorem c307 : Cut (present s) (2^1605 ||| 2^1793) 0 := pairCut s h eq 1793 1605 34603536 (by decide +kernel)
include s h eq in
private theorem c308 : Cut (present s) (2^593 ||| 2^1743) 0 := pairCut s h eq 593 1743 271716402 (by decide +kernel)
include s h eq in
private theorem c309 : Cut (present s) (2^629 ||| 2^1743) 0 := pairCut s h eq 629 1743 469832850 (by decide +kernel)
include s h eq in
private theorem c310 : Cut (present s) (2^683 ||| 2^1743) 0 := pairCut s h eq 683 1743 474027154 (by decide +kernel)
include s h eq in
private theorem c311 : Cut (present s) (2^831 ||| 2^1743) 0 := pairCut s h eq 831 1743 201333320 (by decide +kernel)
include s h eq in
private theorem c312 : Cut (present s) (2^833 ||| 2^1743) 0 := pairCut s h eq 833 1743 469834312 (by decide +kernel)
include s h eq in
private theorem c313 : Cut (present s) (2^405 ||| 2^1743) 0 := pairCut s h eq 405 1743 201333320 (by decide +kernel)
include s h eq in
private theorem c314 : Cut (present s) (2^417 ||| 2^1743) 0 := pairCut s h eq 417 1743 469832842 (by decide +kernel)
include s h eq in
private theorem c315 : Cut (present s) (2^447 ||| 2^1743) 0 := pairCut s h eq 447 1743 201333320 (by decide +kernel)
include s h eq in
private theorem c316 : Cut (present s) (2^459 ||| 2^1743) 0 := pairCut s h eq 459 1743 469832856 (by decide +kernel)
include s h eq in
private theorem c317 : Cut (present s) (2^489 ||| 2^1743) 0 := pairCut s h eq 489 1743 469834312 (by decide +kernel)
include s h eq in
private theorem c318 : Cut (present s) (2^495 ||| 2^1743) 0 := pairCut s h eq 495 1743 67377736 (by decide +kernel)
include s h eq in
private theorem c319 : Cut (present s) (2^531 ||| 2^1743) 0 := pairCut s h eq 531 1743 469832752 (by decide +kernel)
include s h eq in
private theorem c320 : Cut (present s) (2^591 ||| 2^1743) 0 := pairCut s h eq 591 1743 271716402 (by decide +kernel)
include s h eq in
private theorem c321 : Cut (present s) (2^603 ||| 2^1743) 0 := pairCut s h eq 603 1743 271716402 (by decide +kernel)
include s h eq in
private theorem c322 : Cut (present s) (2^808 ||| 2^1743) 0 := pairCut s h eq 808 1743 271716402 (by decide +kernel)
include s h eq in
private theorem c323 : Cut (present s) (2^832 ||| 2^1743) 0 := pairCut s h eq 832 1743 469834312 (by decide +kernel)
include s h eq in
private theorem c324 : Cut (present s) (2^1577 ||| 2^1743) 0 := pairCut s h eq 1577 1743 271716402 (by decide +kernel)
include s h eq in
private theorem c325 : Cut (present s) (2^1595 ||| 2^1743) 0 := pairCut s h eq 1595 1743 167777298 (by decide +kernel)
include s h eq in
private theorem c326 : Cut (present s) (2^1607 ||| 2^1743) 0 := pairCut s h eq 1607 1743 167777330 (by decide +kernel)
include s h eq in
private theorem c327 : Cut (present s) (2^1739 ||| 2^1743) 0 := pairCut s h eq 1739 1743 37749312 (by decide +kernel)
include s h eq in
private theorem c328 : Cut (present s) (2^1743 ||| 2^1745) 0 := pairCut s h eq 1745 1743 271716402 (by decide +kernel)
include s h eq in
private theorem c329 : Cut (present s) (2^1743 ||| 2^1751) 0 := pairCut s h eq 1751 1743 37749312 (by decide +kernel)
include s h eq in
private theorem c330 : Cut (present s) (2^1743 ||| 2^1781) 0 := pairCut s h eq 1781 1743 37749312 (by decide +kernel)
include s h eq in
private theorem c331 : Cut (present s) (2^1743 ||| 2^1793) 0 := pairCut s h eq 1793 1743 37749312 (by decide +kernel)
include s h eq in
private theorem c332 : Cut (present s) (2^1743 ||| 2^1829) 0 := pairCut s h eq 1829 1743 37749312 (by decide +kernel)
include s h eq in
private theorem c333 : Cut (present s) (2^677 ||| 2^1613) 0 := pairCut s h eq 677 1613 469834264 (by decide +kernel)
include s h eq in
private theorem c334 : Cut (present s) (2^801 ||| 2^1613) 0 := pairCut s h eq 801 1613 469833026 (by decide +kernel)
include s h eq in
private theorem c335 : Cut (present s) (2^803 ||| 2^1613) 0 := pairCut s h eq 803 1613 201332034 (by decide +kernel)
include s h eq in
private theorem c336 : Cut (present s) (2^833 ||| 2^1613) 0 := pairCut s h eq 833 1613 201332004 (by decide +kernel)
include s h eq in
private theorem c337 : Cut (present s) (2^845 ||| 2^1613) 0 := pairCut s h eq 845 1613 404298753 (by decide +kernel)
include s h eq in
private theorem c338 : Cut (present s) (2^941 ||| 2^1613) 0 := pairCut s h eq 941 1613 372774180 (by decide +kernel)
include s h eq in
private theorem c339 : Cut (present s) (2^939 ||| 2^1743) 0 := pairCut s h eq 939 1743 100668720 (by decide +kernel)
include s h eq in
private theorem c340 : Cut (present s) (2^683 ||| 2^845) 0 := pairCut s h eq 683 845 83891394 (by decide +kernel)
include s h eq in
private theorem c341 : Cut (present s) (2^689 ||| 2^845) 0 := pairCut s h eq 689 845 83891364 (by decide +kernel)
include s h eq in
private theorem c342 : Cut (present s) (2^845 ||| 2^849 ||| 2^1743) 0 := manyCut s h eq {845,849,1743} {1,3,4} {1} 1 (by decide +kernel)
include s h eq in
private theorem c343 : Cut (present s) (2^1035 ||| 2^1743) 0 := pairCut s h eq 1035 1743 71310920 (by decide +kernel)
include s h eq in
private theorem c344 : Cut (present s) (2^844 ||| 2^845) 0 := pairCut s h eq 844 845 201333761 (by decide +kernel)
include s h eq in
private theorem c345 : Cut (present s) (2^916 ||| 2^1558) 0 := pairCut s h eq 916 1558 469832752 (by decide +kernel)
include s h eq in
private theorem c346 : Cut (present s) (2^940 ||| 2^1558 ||| 2^1743) 0 := manyCut s h eq {940,1558,1743} {3,4,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c347 : Cut (present s) (2^976 ||| 2^1743) 0 := pairCut s h eq 976 1743 271716402 (by decide +kernel)
include s h eq in
private theorem c348 : Cut (present s) (2^988 ||| 2^1743) 0 := pairCut s h eq 988 1743 271716402 (by decide +kernel)
include s h eq in
private theorem c349 : Cut (present s) (2^490 ||| 2^509 ||| 2^1011 ||| 2^1558 ||| 2^1667) 0 := manyCut s h eq {490,509,1011,1558,1667} {4,6} {1} 1 (by decide +kernel)
include s h eq in
private theorem c350 : Cut (present s) (2^593 ||| 2^1011) 0 := pairCut s h eq 593 1011 469832844 (by decide +kernel)
include s h eq in
private theorem c351 : Cut (present s) (2^629 ||| 2^1011) 0 := pairCut s h eq 629 1011 271323180 (by decide +kernel)
include s h eq in
private theorem c352 : Cut (present s) (2^677 ||| 2^1011 ||| 2^1743) 0 := manyCut s h eq {677,1011,1743} {1,2,3,4,5} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c353 : Cut (present s) (2^701 ||| 2^1011) 0 := pairCut s h eq 701 1011 474027148 (by decide +kernel)
include s h eq in
private theorem c354 : Cut (present s) (2^509 ||| 2^1013) 0 := pairCut s h eq 509 1013 469832844 (by decide +kernel)
include s h eq in
private theorem c355 : Cut (present s) (2^593 ||| 2^1013) 0 := pairCut s h eq 593 1013 201331852 (by decide +kernel)
include s h eq in
private theorem c356 : Cut (present s) (2^629 ||| 2^1013) 0 := pairCut s h eq 629 1013 271323180 (by decide +kernel)
include s h eq in
private theorem c357 : Cut (present s) (2^677 ||| 2^1013 ||| 2^1743) 0 := manyCut s h eq {677,1013,1743} {1,2,3,4,5} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c358 : Cut (present s) (2^683 ||| 2^1013) 0 := pairCut s h eq 683 1013 340925762 (by decide +kernel)
include s h eq in
private theorem c359 : Cut (present s) (2^689 ||| 2^1013) 0 := pairCut s h eq 689 1013 83891244 (by decide +kernel)
include s h eq in
private theorem c360 : Cut (present s) (2^701 ||| 2^1013) 0 := pairCut s h eq 701 1013 201331852 (by decide +kernel)
include s h eq in
private theorem c361 : Cut (present s) (2^593 ||| 2^1600) 0 := pairCut s h eq 593 1600 469834288 (by decide +kernel)
include s h eq in
private theorem c362 : Cut (present s) (2^831 ||| 2^1600) 0 := pairCut s h eq 831 1600 273289290 (by decide +kernel)
include s h eq in
private theorem c363 : Cut (present s) (2^849 ||| 2^1600) 0 := pairCut s h eq 849 1600 470881602 (by decide +kernel)
include s h eq in
private theorem c364 : Cut (present s) (2^833 ||| 2^1600) 0 := pairCut s h eq 833 1600 273289290 (by decide +kernel)
include s h eq in
private theorem c365 : Cut (present s) (2^851 ||| 2^1600) 0 := pairCut s h eq 851 1600 470881602 (by decide +kernel)
include s h eq in
private theorem c366 : Cut (present s) (2^1013 ||| 2^1600) 0 := pairCut s h eq 1013 1600 469833026 (by decide +kernel)
include s h eq in
private theorem c367 : Cut (present s) (2^1599 ||| 2^1600) 0 := pairCut s h eq 1599 1600 273289290 (by decide +kernel)
include s h eq in
private theorem c368 : Cut (present s) (2^1600 ||| 2^1605) 0 := pairCut s h eq 1605 1600 34603536 (by decide +kernel)
include s h eq in
private theorem c369 : Cut (present s) (2^405 ||| 2^1600) 0 := pairCut s h eq 405 1600 469834288 (by decide +kernel)
include s h eq in
private theorem c370 : Cut (present s) (2^447 ||| 2^1600) 0 := pairCut s h eq 447 1600 273289290 (by decide +kernel)
include s h eq in
private theorem c371 : Cut (present s) (2^495 ||| 2^1600) 0 := pairCut s h eq 495 1600 273289290 (by decide +kernel)
include s h eq in
private theorem c372 : Cut (present s) (2^531 ||| 2^1600) 0 := pairCut s h eq 531 1600 273289290 (by decide +kernel)
include s h eq in
private theorem c373 : Cut (present s) (2^591 ||| 2^1600) 0 := pairCut s h eq 591 1600 469834288 (by decide +kernel)
include s h eq in
private theorem c374 : Cut (present s) (2^490 ||| 2^603) 0 := pairCut s h eq 603 490 142611528 (by decide +kernel)
include s h eq in
private theorem c375 : Cut (present s) (2^790 ||| 2^1600) 0 := pairCut s h eq 790 1600 201333296 (by decide +kernel)
include s h eq in
private theorem c376 : Cut (present s) (2^802 ||| 2^1600) 0 := pairCut s h eq 802 1600 469834288 (by decide +kernel)
include s h eq in
private theorem c377 : Cut (present s) (2^808 ||| 2^1600) 0 := pairCut s h eq 808 1600 67377712 (by decide +kernel)
include s h eq in
private theorem c378 : Cut (present s) (2^832 ||| 2^1600) 0 := pairCut s h eq 832 1600 273289290 (by decide +kernel)
include s h eq in
private theorem c379 : Cut (present s) (2^874 ||| 2^1600) 0 := pairCut s h eq 874 1600 469832994 (by decide +kernel)
include s h eq in
private theorem c380 : Cut (present s) (2^490 ||| 2^801 ||| 2^1557) 0 := manyCut s h eq {490,801,1557} {2,3,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c381 : Cut (present s) (2^939 ||| 2^1557) 0 := pairCut s h eq 939 1557 100668720 (by decide +kernel)
include s h eq in
private theorem c382 : Cut (present s) (2^1011 ||| 2^1600) 0 := pairCut s h eq 1011 1600 469833026 (by decide +kernel)
include s h eq in
private theorem c383 : Cut (present s) (2^1035 ||| 2^1557) 0 := pairCut s h eq 1035 1557 100668744 (by decide +kernel)
include s h eq in
private theorem c384 : Cut (present s) (2^490 ||| 2^803 ||| 2^1557) 0 := manyCut s h eq {490,803,1557} {2,3,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c385 : Cut (present s) (2^405 ||| 2^1557) 0 := pairCut s h eq 405 1557 336010241 (by decide +kernel)
include s h eq in
private theorem c386 : Cut (present s) (2^459 ||| 2^1557) 0 := pairCut s h eq 459 1557 469832856 (by decide +kernel)
include s h eq in
private theorem c387 : Cut (present s) (2^531 ||| 2^1557) 0 := pairCut s h eq 531 1557 469832752 (by decide +kernel)
include s h eq in
private theorem c388 : Cut (present s) (2^603 ||| 2^1557) 0 := pairCut s h eq 603 1557 469832776 (by decide +kernel)
include s h eq in
private theorem c389 : Cut (present s) (2^1557 ||| 2^1559) 0 := pairCut s h eq 1559 1557 201333761 (by decide +kernel)
include s h eq in
private theorem c390 : Cut (present s) (2^1595 ||| 2^1600) 0 := pairCut s h eq 1595 1600 34603536 (by decide +kernel)
include s h eq in
private theorem c391 : Cut (present s) (2^1600 ||| 2^1601) 0 := pairCut s h eq 1601 1600 273289290 (by decide +kernel)
include s h eq in
private theorem c392 : Cut (present s) (2^1600 ||| 2^1607) 0 := pairCut s h eq 1607 1600 34603536 (by decide +kernel)
include s h eq in
private theorem c393 : Cut (present s) (2^1600 ||| 2^1613) 0 := pairCut s h eq 1613 1600 34603536 (by decide +kernel)
include s h eq in
private theorem c394 : Cut (present s) (2^1600 ||| 2^1649) 0 := pairCut s h eq 1649 1600 273289290 (by decide +kernel)
include s h eq in
private theorem c395 : Cut (present s) (2^1600 ||| 2^1739) 0 := pairCut s h eq 1739 1600 167777346 (by decide +kernel)
include s h eq in
private theorem c396 : Cut (present s) (2^1600 ||| 2^1751) 0 := pairCut s h eq 1751 1600 167777354 (by decide +kernel)
include s h eq in
private theorem c397 : Cut (present s) (2^1600 ||| 2^1781) 0 := pairCut s h eq 1781 1600 34603536 (by decide +kernel)
include s h eq in
private theorem c398 : Cut (present s) (2^1600 ||| 2^1793) 0 := pairCut s h eq 1793 1600 34603536 (by decide +kernel)
include s h eq in
private theorem c399 : Cut (present s) (2^629 ||| 2^843 ||| 2^1600) 0 := manyCut s h eq {629,843,1600} {1,2,3,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c400 : Cut (present s) (2^843 ||| 2^941 ||| 2^1557) 0 := manyCut s h eq {843,941,1557} {3,4,5} {1} 1 (by decide +kernel)
include s h eq in
private theorem c401 : Cut (present s) (2^490 ||| 2^677 ||| 2^1581 ||| 2^1600) 0 := manyCut s h eq {490,677,1581,1600} {2,3,4} {2} 1 (by decide +kernel)
include s h eq in
private theorem c402 : Cut (present s) (2^1559 ||| 2^1581 ||| 2^1600) 0 := manyCut s h eq {1559,1581,1600} {2} {2} 0 (by decide +kernel)
include s h eq in
private theorem c403 : Cut (present s) (2^898 ||| 2^1600 ||| 2^1743) 0 := manyCut s h eq {898,1600,1743} {1,3,5} {1} 1 (by decide +kernel)
include s h eq in
private theorem c404 : Cut (present s) (2^916 ||| 2^1600) 0 := pairCut s h eq 916 1600 273289290 (by decide +kernel)
include s h eq in
private theorem c405 : Cut (present s) (2^940 ||| 2^1600) 0 := pairCut s h eq 940 1600 338959920 (by decide +kernel)
include s h eq in
private theorem c406 : Cut (present s) (2^1559 ||| 2^1600 ||| 2^1743) 0 := manyCut s h eq {1559,1600,1743} {1,3,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c407 : Cut (present s) (2^1600 ||| 2^1655 ||| 2^1743) 0 := manyCut s h eq {1600,1655,1743} {2} {2} 0 (by decide +kernel)
include s h eq in
private theorem c408 : Cut (present s) (2^801 ||| 2^1571) 0 := pairCut s h eq 801 1571 271847476 (by decide +kernel)
include s h eq in
private theorem c409 : Cut (present s) (2^855 ||| 2^1571) 0 := pairCut s h eq 855 1571 470357284 (by decide +kernel)
include s h eq in
private theorem c410 : Cut (present s) (2^891 ||| 2^1571) 0 := pairCut s h eq 891 1571 469832996 (by decide +kernel)
include s h eq in
private theorem c411 : Cut (present s) (2^803 ||| 2^1571) 0 := pairCut s h eq 803 1571 271847476 (by decide +kernel)
include s h eq in
private theorem c412 : Cut (present s) (2^833 ||| 2^1571) 0 := pairCut s h eq 833 1571 469832996 (by decide +kernel)
include s h eq in
private theorem c413 : Cut (present s) (2^490 ||| 2^843 ||| 2^1037) 0 := manyCut s h eq {490,843,1037} {3,4,6} {1} 1 (by decide +kernel)
include s h eq in
private theorem c414 : Cut (present s) (2^627 ||| 2^1600 ||| 2^1667 ||| 2^1743) 0 := manyCut s h eq {627,1600,1667,1743} {1,3,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c415 : Cut (present s) (2^639 ||| 2^1600 ||| 2^1667 ||| 2^1743) 0 := manyCut s h eq {639,1600,1667,1743} {1,3,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c416 : Cut (present s) (2^490 ||| 2^681) 0 := pairCut s h eq 681 490 8519810 (by decide +kernel)
include s h eq in
private theorem c417 : Cut (present s) (2^490 ||| 2^507 ||| 2^677) 0 := manyCut s h eq {490,507,677} {1,2,3,4,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c418 : Cut (present s) (2^627 ||| 2^677 ||| 2^1743) 0 := manyCut s h eq {627,677,1743} {1,2,3,4,5} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c419 : Cut (present s) (2^675 ||| 2^677) 0 := pairCut s h eq 675 677 201333761 (by decide +kernel)
include s h eq in
private theorem c420 : Cut (present s) (2^490 ||| 2^677 ||| 2^687) 0 := manyCut s h eq {490,677,687} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c421 : Cut (present s) (2^699 ||| 2^1743) 0 := pairCut s h eq 699 1743 340532808 (by decide +kernel)
include s h eq in
private theorem c422 : Cut (present s) (2^723 ||| 2^1743) 0 := pairCut s h eq 723 1743 100668466 (by decide +kernel)
include s h eq in
private theorem c423 : Cut (present s) (2^689 ||| 2^849) 0 := pairCut s h eq 849 689 151000338 (by decide +kernel)
include s h eq in
private theorem c424 : Cut (present s) (2^689 ||| 2^803) 0 := pairCut s h eq 803 689 151001252 (by decide +kernel)
include s h eq in
private theorem c425 : Cut (present s) (2^689 ||| 2^833) 0 := pairCut s h eq 833 689 337976612 (by decide +kernel)
include s h eq in
private theorem c426 : Cut (present s) (2^689 ||| 2^851) 0 := pairCut s h eq 851 689 75502866 (by decide +kernel)
include s h eq in
private theorem c427 : Cut (present s) (2^689 ||| 2^857) 0 := pairCut s h eq 857 689 67378316 (by decide +kernel)
include s h eq in
private theorem c428 : Cut (present s) (2^689 ||| 2^893) 0 := pairCut s h eq 893 689 337976612 (by decide +kernel)
include s h eq in
private theorem c429 : Cut (present s) (2^689 ||| 2^941) 0 := pairCut s h eq 941 689 69213476 (by decide +kernel)
include s h eq in
private theorem c430 : Cut (present s) (2^689 ||| 2^1037) 0 := pairCut s h eq 1037 689 71309476 (by decide +kernel)
include s h eq in
private theorem c431 : Cut (present s) (2^593 ||| 2^1654) 0 := pairCut s h eq 593 1654 470096432 (by decide +kernel)
include s h eq in
private theorem c432 : Cut (present s) (2^689 ||| 2^1654) 0 := pairCut s h eq 689 1654 2359332 (by decide +kernel)
include s h eq in
private theorem c433 : Cut (present s) (2^701 ||| 2^1654) 0 := pairCut s h eq 701 1654 136320200 (by decide +kernel)
include s h eq in
private theorem c434 : Cut (present s) (2^490 ||| 2^1557 ||| 2^1654) 0 := manyCut s h eq {490,1557,1654} {3,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c435 : Cut (present s) (2^1569 ||| 2^1654) 0 := pairCut s h eq 1569 1654 100669492 (by decide +kernel)
include s h eq in
private theorem c436 : Cut (present s) (2^1581 ||| 2^1654) 0 := pairCut s h eq 1581 1654 305009198 (by decide +kernel)
include s h eq in
private theorem c437 : Cut (present s) (2^1599 ||| 2^1654) 0 := pairCut s h eq 1599 1654 100670004 (by decide +kernel)
include s h eq in
private theorem c438 : Cut (present s) (2^1605 ||| 2^1654) 0 := pairCut s h eq 1605 1654 271978550 (by decide +kernel)
include s h eq in
private theorem c439 : Cut (present s) (2^1641 ||| 2^1654) 0 := pairCut s h eq 1641 1654 35652128 (by decide +kernel)
include s h eq in
private theorem c440 : Cut (present s) (2^1654 ||| 2^1749) 0 := pairCut s h eq 1749 1654 308679270 (by decide +kernel)
include s h eq in
private theorem c441 : Cut (present s) (2^405 ||| 2^1654) 0 := pairCut s h eq 405 1654 336009776 (by decide +kernel)
include s h eq in
private theorem c442 : Cut (present s) (2^790 ||| 2^1654) 0 := pairCut s h eq 790 1654 336009776 (by decide +kernel)
include s h eq in
private theorem c443 : Cut (present s) (2^802 ||| 2^1654) 0 := pairCut s h eq 802 1654 201332788 (by decide +kernel)
include s h eq in
private theorem c444 : Cut (present s) (2^808 ||| 2^1654) 0 := pairCut s h eq 808 1654 67377712 (by decide +kernel)
include s h eq in
private theorem c445 : Cut (present s) (2^826 ||| 2^1654) 0 := pairCut s h eq 826 1654 67246628 (by decide +kernel)
include s h eq in
private theorem c446 : Cut (present s) (2^490 ||| 2^1559 ||| 2^1654) 0 := manyCut s h eq {490,1559,1654} {3,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c447 : Cut (present s) (2^1571 ||| 2^1654) 0 := pairCut s h eq 1571 1654 167778356 (by decide +kernel)
include s h eq in
private theorem c448 : Cut (present s) (2^585 ||| 2^1654) 0 := pairCut s h eq 585 1654 67246132 (by decide +kernel)
include s h eq in
private theorem c449 : Cut (present s) (2^844 ||| 2^1654) 0 := pairCut s h eq 844 1654 505682468 (by decide +kernel)
include s h eq in
private theorem c450 : Cut (present s) (2^850 ||| 2^1654) 0 := pairCut s h eq 850 1654 67246628 (by decide +kernel)
include s h eq in
private theorem c451 : Cut (present s) (2^916 ||| 2^1654) 0 := pairCut s h eq 916 1654 69213232 (by decide +kernel)
include s h eq in
private theorem c452 : Cut (present s) (2^940 ||| 2^1654) 0 := pairCut s h eq 940 1654 69213732 (by decide +kernel)
include s h eq in
private theorem c453 : Cut (present s) (2^1583 ||| 2^1654) 0 := pairCut s h eq 1583 1654 305009198 (by decide +kernel)
include s h eq in
private theorem c454 : Cut (present s) (2^1601 ||| 2^1654) 0 := pairCut s h eq 1601 1654 372513332 (by decide +kernel)
include s h eq in
private theorem c455 : Cut (present s) (2^1643 ||| 2^1654) 0 := pairCut s h eq 1643 1654 35652128 (by decide +kernel)
include s h eq in
private theorem c456 : Cut (present s) (2^1649 ||| 2^1654) 0 := pairCut s h eq 1649 1654 2359332 (by decide +kernel)
include s h eq in
private theorem c457 : Cut (present s) (2^1654 ||| 2^1655) 0 := pairCut s h eq 1655 1654 2359332 (by decide +kernel)
include s h eq in
private theorem c458 : Cut (present s) (2^1654 ||| 2^1661) 0 := pairCut s h eq 1661 1654 35652128 (by decide +kernel)
include s h eq in
private theorem c459 : Cut (present s) (2^1654 ||| 2^1667) 0 := pairCut s h eq 1667 1654 35652128 (by decide +kernel)
include s h eq in
private theorem c460 : Cut (present s) (2^508 ||| 2^509) 0 := pairCut s h eq 509 508 273813586 (by decide +kernel)
include s h eq in
private theorem c461 : Cut (present s) (2^508 ||| 2^683) 0 := pairCut s h eq 683 508 75502674 (by decide +kernel)
include s h eq in
private theorem c462 : Cut (present s) (2^508 ||| 2^689) 0 := pairCut s h eq 689 508 338433196 (by decide +kernel)
include s h eq in
private theorem c463 : Cut (present s) (2^508 ||| 2^701) 0 := pairCut s h eq 701 508 8913032 (by decide +kernel)
include s h eq in
private theorem c464 : Cut (present s) (2^508 ||| 2^801) 0 := pairCut s h eq 801 508 469833026 (by decide +kernel)
include s h eq in
private theorem c465 : Cut (present s) (2^508 ||| 2^891) 0 := pairCut s h eq 891 508 273813586 (by decide +kernel)
include s h eq in
private theorem c466 : Cut (present s) (2^508 ||| 2^803) 0 := pairCut s h eq 803 508 469833026 (by decide +kernel)
include s h eq in
private theorem c467 : Cut (present s) (2^508 ||| 2^851) 0 := pairCut s h eq 851 508 75502674 (by decide +kernel)
include s h eq in
private theorem c468 : Cut (present s) (2^508 ||| 2^893) 0 := pairCut s h eq 893 508 273813586 (by decide +kernel)
include s h eq in
private theorem c469 : Cut (present s) (2^508 ||| 2^1582) 0 := pairCut s h eq 1582 508 67640460 (by decide +kernel)
include s h eq in
private theorem c470 : Cut (present s) (2^508 ||| 2^1606) 0 := pairCut s h eq 1606 508 75503122 (by decide +kernel)
include s h eq in
private theorem c471 : Cut (present s) (2^508 ||| 2^1642) 0 := pairCut s h eq 1642 508 201332876 (by decide +kernel)
include s h eq in
private theorem c472 : Cut (present s) (2^417 ||| 2^508) 0 := pairCut s h eq 417 508 8913032 (by decide +kernel)
include s h eq in
private theorem c473 : Cut (present s) (2^495 ||| 2^508) 0 := pairCut s h eq 495 508 273813586 (by decide +kernel)
include s h eq in
private theorem c474 : Cut (present s) (2^507 ||| 2^508) 0 := pairCut s h eq 507 508 273813586 (by decide +kernel)
include s h eq in
private theorem c475 : Cut (present s) (2^508 ||| 2^513) 0 := pairCut s h eq 513 508 8913032 (by decide +kernel)
include s h eq in
private theorem c476 : Cut (present s) (2^508 ||| 2^585) 0 := pairCut s h eq 585 508 142611522 (by decide +kernel)
include s h eq in
private theorem c477 : Cut (present s) (2^508 ||| 2^790) 0 := pairCut s h eq 790 508 469832966 (by decide +kernel)
include s h eq in
private theorem c478 : Cut (present s) (2^508 ||| 2^808) 0 := pairCut s h eq 808 508 273813586 (by decide +kernel)
include s h eq in
private theorem c479 : Cut (present s) (2^508 ||| 2^826) 0 := pairCut s h eq 826 508 469832722 (by decide +kernel)
include s h eq in
private theorem c480 : Cut (present s) (2^508 ||| 2^850) 0 := pairCut s h eq 850 508 75502674 (by decide +kernel)
include s h eq in
private theorem c481 : Cut (present s) (2^508 ||| 2^856) 0 := pairCut s h eq 856 508 338435212 (by decide +kernel)
include s h eq in
private theorem c482 : Cut (present s) (2^508 ||| 2^874) 0 := pairCut s h eq 874 508 201332876 (by decide +kernel)
include s h eq in
private theorem c483 : Cut (present s) (2^508 ||| 2^892) 0 := pairCut s h eq 892 508 273813586 (by decide +kernel)
include s h eq in
private theorem c484 : Cut (present s) (2^508 ||| 2^916) 0 := pairCut s h eq 916 508 69212300 (by decide +kernel)
include s h eq in
private theorem c485 : Cut (present s) (2^491 ||| 2^891) 0 := pairCut s h eq 891 491 469833874 (by decide +kernel)
include s h eq in
private theorem c486 : Cut (present s) (2^508 ||| 2^1035) 0 := pairCut s h eq 1035 508 470357314 (by decide +kernel)
include s h eq in
private theorem c487 : Cut (present s) (2^491 ||| 2^851) 0 := pairCut s h eq 851 491 67247250 (by decide +kernel)
include s h eq in
private theorem c488 : Cut (present s) (2^491 ||| 2^857) 0 := pairCut s h eq 857 491 75502860 (by decide +kernel)
include s h eq in
private theorem c489 : Cut (present s) (2^491 ||| 2^893) 0 := pairCut s h eq 893 491 201332882 (by decide +kernel)
include s h eq in
private theorem c490 : Cut (present s) (2^508 ||| 2^1037) 0 := pairCut s h eq 1037 508 470357314 (by decide +kernel)
include s h eq in
private theorem c491 : Cut (present s) (2^491 ||| 2^1569) 0 := pairCut s h eq 1569 491 469833288 (by decide +kernel)
include s h eq in
private theorem c492 : Cut (present s) (2^491 ||| 2^1570) 0 := pairCut s h eq 1570 491 469833288 (by decide +kernel)
include s h eq in
private theorem c493 : Cut (present s) (2^491 ||| 2^1582) 0 := pairCut s h eq 1582 491 75502668 (by decide +kernel)
include s h eq in
private theorem c494 : Cut (present s) (2^491 ||| 2^1642) 0 := pairCut s h eq 1642 491 273420364 (by decide +kernel)
include s h eq in
private theorem c495 : Cut (present s) (2^405 ||| 2^491) 0 := pairCut s h eq 405 491 8519810 (by decide +kernel)
include s h eq in
private theorem c496 : Cut (present s) (2^417 ||| 2^491) 0 := pairCut s h eq 417 491 8519810 (by decide +kernel)
include s h eq in
private theorem c497 : Cut (present s) (2^489 ||| 2^491) 0 := pairCut s h eq 489 491 273420364 (by decide +kernel)
include s h eq in
private theorem c498 : Cut (present s) (2^491 ||| 2^513) 0 := pairCut s h eq 513 491 8519810 (by decide +kernel)
include s h eq in
private theorem c499 : Cut (present s) (2^491 ||| 2^531) 0 := pairCut s h eq 531 491 273420364 (by decide +kernel)
include s h eq in
private theorem c500 : Cut (present s) (2^491 ||| 2^585) 0 := pairCut s h eq 585 491 8519810 (by decide +kernel)
include s h eq in
private theorem c501 : Cut (present s) (2^491 ||| 2^603) 0 := pairCut s h eq 603 491 142611528 (by decide +kernel)
include s h eq in
private theorem c502 : Cut (present s) (2^491 ||| 2^826) 0 := pairCut s h eq 826 491 273420364 (by decide +kernel)
include s h eq in
private theorem c503 : Cut (present s) (2^491 ||| 2^874) 0 := pairCut s h eq 874 491 273420364 (by decide +kernel)
include s h eq in
private theorem c504 : Cut (present s) (2^491 ||| 2^892) 0 := pairCut s h eq 892 491 469833874 (by decide +kernel)
include s h eq in
private theorem c505 : Cut (present s) (2^491 ||| 2^1583) 0 := pairCut s h eq 1583 491 75502668 (by decide +kernel)
include s h eq in
private theorem c506 : Cut (present s) (2^491 ||| 2^1607) 0 := pairCut s h eq 1607 491 338828434 (by decide +kernel)
include s h eq in
private theorem c507 : Cut (present s) (2^491 ||| 2^1643) 0 := pairCut s h eq 1643 491 273420364 (by decide +kernel)
include s h eq in
private theorem c508 : Cut (present s) (2^831 ||| 2^833) 0 := pairCut s h eq 831 833 273289290 (by decide +kernel)
include s h eq in
private theorem c509 : Cut (present s) (2^833 ||| 2^939) 0 := pairCut s h eq 939 833 338957620 (by decide +kernel)
include s h eq in
private theorem c510 : Cut (present s) (2^833 ||| 2^1035) 0 := pairCut s h eq 1035 833 83891274 (by decide +kernel)
include s h eq in
private theorem c511 : Cut (present s) (2^491 ||| 2^1641) 0 := pairCut s h eq 1641 491 273420364 (by decide +kernel)
include s h eq in
private theorem c512 : Cut (present s) (2^833 ||| 2^1744) 0 := pairCut s h eq 1744 833 469833288 (by decide +kernel)
include s h eq in
private theorem c513 : Cut (present s) (2^491 ||| 2^1750) 0 := pairCut s h eq 1750 491 469964360 (by decide +kernel)
include s h eq in
private theorem c514 : Cut (present s) (2^447 ||| 2^833) 0 := pairCut s h eq 447 833 273289290 (by decide +kernel)
include s h eq in
private theorem c515 : Cut (present s) (2^459 ||| 2^833) 0 := pairCut s h eq 459 833 469834020 (by decide +kernel)
include s h eq in
private theorem c516 : Cut (present s) (2^495 ||| 2^833) 0 := pairCut s h eq 495 833 273289290 (by decide +kernel)
include s h eq in
private theorem c517 : Cut (present s) (2^531 ||| 2^833) 0 := pairCut s h eq 531 833 273289290 (by decide +kernel)
include s h eq in
private theorem c518 : Cut (present s) (2^627 ||| 2^833) 0 := pairCut s h eq 627 833 469834020 (by decide +kernel)
include s h eq in
private theorem c519 : Cut (present s) (2^832 ||| 2^833) 0 := pairCut s h eq 832 833 273289290 (by decide +kernel)
include s h eq in
private theorem c520 : Cut (present s) (2^833 ||| 2^1595) 0 := pairCut s h eq 1595 833 68163876 (by decide +kernel)
include s h eq in
private theorem c521 : Cut (present s) (2^833 ||| 2^1601) 0 := pairCut s h eq 1601 833 273289290 (by decide +kernel)
include s h eq in
private theorem c522 : Cut (present s) (2^833 ||| 2^1649) 0 := pairCut s h eq 1649 833 273289290 (by decide +kernel)
include s h eq in
private theorem c523 : Cut (present s) (2^833 ||| 2^1655) 0 := pairCut s h eq 1655 833 338959652 (by decide +kernel)
include s h eq in
private theorem c524 : Cut (present s) (2^833 ||| 2^1661) 0 := pairCut s h eq 1661 833 469833256 (by decide +kernel)
include s h eq in
private theorem c525 : Cut (present s) (2^1035 ||| 2^1558) 0 := pairCut s h eq 1035 1558 100668744 (by decide +kernel)
include s h eq in
private theorem c526 : Cut (present s) (2^508 ||| 2^1558 ||| 2^1605) 0 := manyCut s h eq {508,1558,1605} {1,2,4} {2} 1 (by decide +kernel)
include s h eq in
private theorem c527 : Cut (present s) (2^833 ||| 2^1749) 0 := pairCut s h eq 1749 833 83891274 (by decide +kernel)
include s h eq in
private theorem c528 : Cut (present s) (2^849 ||| 2^1654) 0 := pairCut s h eq 849 1654 67246628 (by decide +kernel)
include s h eq in
private theorem c529 : Cut (present s) (2^1035 ||| 2^1654) 0 := pairCut s h eq 1035 1654 100668744 (by decide +kernel)
include s h eq in
private theorem c530 : Cut (present s) (2^491 ||| 2^1557 ||| 2^1654) 0 := manyCut s h eq {491,1557,1654} {3,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c531 : Cut (present s) (2^491 ||| 2^845 ||| 2^855) 0 := manyCut s h eq {491,845,855} {2,3,4} {1} 1 (by decide +kernel)
include s h eq in
private theorem c532 : Cut (present s) (2^508 ||| 2^845 ||| 2^939) 0 := manyCut s h eq {508,845,939} {1,2,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c533 : Cut (present s) (2^508 ||| 2^802 ||| 2^845) 0 := manyCut s h eq {508,802,845} {1,2,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c534 : Cut (present s) (2^491 ||| 2^916) 0 := pairCut s h eq 916 491 273420364 (by decide +kernel)
include s h eq in
private theorem c535 : Cut (present s) (2^508 ||| 2^845 ||| 2^940) 0 := manyCut s h eq {508,845,940} {1,2,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c536 : Cut (present s) (2^508 ||| 2^976) 0 := pairCut s h eq 976 508 469833028 (by decide +kernel)
include s h eq in
private theorem c537 : Cut (present s) (2^508 ||| 2^845 ||| 2^988) 0 := manyCut s h eq {508,845,988} {1,2,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c538 : Cut (present s) (2^508 ||| 2^1012) 0 := pairCut s h eq 1012 508 469833868 (by decide +kernel)
include s h eq in
private theorem c539 : Cut (present s) (2^491 ||| 2^508 ||| 2^1024) 0 := manyCut s h eq {491,508,1024} {2,4,6} {1} 1 (by decide +kernel)
include s h eq in
private theorem c540 : Cut (present s) (2^491 ||| 2^1060) 0 := pairCut s h eq 1060 491 469833874 (by decide +kernel)
include s h eq in
private theorem c541 : Cut (present s) (2^832 ||| 2^845 ||| 2^849) 0 := manyCut s h eq {832,845,849} {4} {1} 0 (by decide +kernel)
include s h eq in
private theorem c542 : Cut (present s) (2^832 ||| 2^855) 0 := pairCut s h eq 855 832 17039620 (by decide +kernel)
include s h eq in
private theorem c543 : Cut (present s) (2^832 ||| 2^845 ||| 2^1011) 0 := manyCut s h eq {832,845,1011} {1,2,3,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c544 : Cut (present s) (2^801 ||| 2^898) 0 := pairCut s h eq 801 898 16908546 (by decide +kernel)
include s h eq in
private theorem c545 : Cut (present s) (2^849 ||| 2^898) 0 := pairCut s h eq 849 898 16908546 (by decide +kernel)
include s h eq in
private theorem c546 : Cut (present s) (2^855 ||| 2^898) 0 := pairCut s h eq 855 898 338433324 (by decide +kernel)
include s h eq in
private theorem c547 : Cut (present s) (2^891 ||| 2^898) 0 := pairCut s h eq 891 898 18874656 (by decide +kernel)
include s h eq in
private theorem c548 : Cut (present s) (2^831 ||| 2^1569) 0 := pairCut s h eq 1569 831 469833288 (by decide +kernel)
include s h eq in
private theorem c549 : Cut (present s) (2^491 ||| 2^508 ||| 2^845 ||| 2^898 ||| 2^1605) 0 := manyCut s h eq {491,508,845,898,1605} {1,2,4,6} {2} 2 (by decide +kernel)
include s h eq in
private theorem c550 : Cut (present s) (2^831 ||| 2^1653) 0 := pairCut s h eq 1653 831 338959652 (by decide +kernel)
include s h eq in
private theorem c551 : Cut (present s) (2^831 ||| 2^1749) 0 := pairCut s h eq 1749 831 83891274 (by decide +kernel)
include s h eq in
private theorem c552 : Cut (present s) (2^417 ||| 2^831) 0 := pairCut s h eq 417 831 469832842 (by decide +kernel)
include s h eq in
private theorem c553 : Cut (present s) (2^447 ||| 2^831) 0 := pairCut s h eq 447 831 273289290 (by decide +kernel)
include s h eq in
private theorem c554 : Cut (present s) (2^459 ||| 2^831) 0 := pairCut s h eq 459 831 201333028 (by decide +kernel)
include s h eq in
private theorem c555 : Cut (present s) (2^495 ||| 2^831) 0 := pairCut s h eq 495 831 273289290 (by decide +kernel)
include s h eq in
private theorem c556 : Cut (present s) (2^531 ||| 2^831) 0 := pairCut s h eq 531 831 273289290 (by decide +kernel)
include s h eq in
private theorem c557 : Cut (present s) (2^585 ||| 2^831) 0 := pairCut s h eq 585 831 469832770 (by decide +kernel)
include s h eq in
private theorem c558 : Cut (present s) (2^831 ||| 2^1582) 0 := pairCut s h eq 1582 831 470095432 (by decide +kernel)
include s h eq in
private theorem c559 : Cut (present s) (2^831 ||| 2^1744) 0 := pairCut s h eq 1744 831 469833288 (by decide +kernel)
include s h eq in
private theorem c560 : Cut (present s) (2^898 ||| 2^1011 ||| 2^1581) 0 := manyCut s h eq {898,1011,1581} {1,2,3,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c561 : Cut (present s) (2^1011 ||| 2^1653) 0 := pairCut s h eq 1653 1011 83891748 (by decide +kernel)
include s h eq in
private theorem c562 : Cut (present s) (2^491 ||| 2^508 ||| 2^845 ||| 2^898 ||| 2^1743) 0 := manyCut s h eq {491,508,845,898,1743} {2,6} {2} 1 (by decide +kernel)
include s h eq in
private theorem c563 : Cut (present s) (2^1011 ||| 2^1749) 0 := pairCut s h eq 1749 1011 71310658 (by decide +kernel)
include s h eq in
private theorem c564 : Cut (present s) (2^405 ||| 2^1011) 0 := pairCut s h eq 405 1011 469832838 (by decide +kernel)
include s h eq in
private theorem c565 : Cut (present s) (2^417 ||| 2^1011) 0 := pairCut s h eq 417 1011 469832842 (by decide +kernel)
include s h eq in
private theorem c566 : Cut (present s) (2^447 ||| 2^1011) 0 := pairCut s h eq 447 1011 201333058 (by decide +kernel)
include s h eq in
private theorem c567 : Cut (present s) (2^459 ||| 2^1011) 0 := pairCut s h eq 459 1011 201333058 (by decide +kernel)
include s h eq in
private theorem c568 : Cut (present s) (2^495 ||| 2^1011) 0 := pairCut s h eq 495 1011 469832740 (by decide +kernel)
include s h eq in
private theorem c569 : Cut (present s) (2^507 ||| 2^1011) 0 := pairCut s h eq 507 1011 469834050 (by decide +kernel)
include s h eq in
private theorem c570 : Cut (present s) (2^531 ||| 2^1011) 0 := pairCut s h eq 531 1011 68163906 (by decide +kernel)
include s h eq in
private theorem c571 : Cut (present s) (2^585 ||| 2^1011) 0 := pairCut s h eq 585 1011 271323180 (by decide +kernel)
include s h eq in
private theorem c572 : Cut (present s) (2^491 ||| 2^508 ||| 2^845 ||| 2^898 ||| 2^1744) 0 := manyCut s h eq {491,508,845,898,1744} {2,6} {2} 1 (by decide +kernel)
include s h eq in
private theorem c573 : Cut (present s) (2^801 ||| 2^941) 0 := pairCut s h eq 801 941 83892276 (by decide +kernel)
include s h eq in
private theorem c574 : Cut (present s) (2^831 ||| 2^941) 0 := pairCut s h eq 831 941 83892532 (by decide +kernel)
include s h eq in
private theorem c575 : Cut (present s) (2^508 ||| 2^843 ||| 2^941) 0 := manyCut s h eq {508,843,941} {1,2,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c576 : Cut (present s) (2^849 ||| 2^941) 0 := pairCut s h eq 849 941 289018170 (by decide +kernel)
include s h eq in
private theorem c577 : Cut (present s) (2^891 ||| 2^941) 0 := pairCut s h eq 891 941 18874656 (by decide +kernel)
include s h eq in
private theorem c578 : Cut (present s) (2^939 ||| 2^941) 0 := pairCut s h eq 939 941 3145776 (by decide +kernel)
include s h eq in
private theorem c579 : Cut (present s) (2^941 ||| 2^1035) 0 := pairCut s h eq 1035 941 293081464 (by decide +kernel)
include s h eq in
private theorem c580 : Cut (present s) (2^802 ||| 2^941) 0 := pairCut s h eq 802 941 151001140 (by decide +kernel)
include s h eq in
private theorem c581 : Cut (present s) (2^832 ||| 2^941) 0 := pairCut s h eq 832 941 355735860 (by decide +kernel)
include s h eq in
private theorem c582 : Cut (present s) (2^508 ||| 2^844 ||| 2^941) 0 := manyCut s h eq {508,844,941} {1,2,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c583 : Cut (present s) (2^850 ||| 2^941) 0 := pairCut s h eq 850 941 289018170 (by decide +kernel)
include s h eq in
private theorem c584 : Cut (present s) (2^856 ||| 2^941) 0 := pairCut s h eq 856 941 272371772 (by decide +kernel)
include s h eq in
private theorem c585 : Cut (present s) (2^874 ||| 2^941) 0 := pairCut s h eq 874 941 18874656 (by decide +kernel)
include s h eq in
private theorem c586 : Cut (present s) (2^892 ||| 2^941) 0 := pairCut s h eq 892 941 18874656 (by decide +kernel)
include s h eq in
private theorem c587 : Cut (present s) (2^898 ||| 2^941) 0 := pairCut s h eq 898 941 18874656 (by decide +kernel)
include s h eq in
private theorem c588 : Cut (present s) (2^916 ||| 2^941) 0 := pairCut s h eq 916 941 3145776 (by decide +kernel)
include s h eq in
private theorem c589 : Cut (present s) (2^940 ||| 2^941) 0 := pairCut s h eq 940 941 3145776 (by decide +kernel)
include s h eq in
private theorem c590 : Cut (present s) (2^941 ||| 2^988) 0 := pairCut s h eq 988 941 340334644 (by decide +kernel)
include s h eq in
private theorem c591 : Cut (present s) (2^941 ||| 2^1024) 0 := pairCut s h eq 1024 941 83892532 (by decide +kernel)
include s h eq in
private theorem c592 : Cut (present s) (2^941 ||| 2^1036) 0 := pairCut s h eq 1036 941 293081464 (by decide +kernel)
include s h eq in
private theorem c593 : Cut (present s) (2^941 ||| 2^1060) 0 := pairCut s h eq 1060 941 18874656 (by decide +kernel)
include s h eq in
private theorem c594 : Cut (present s) (2^849 ||| 2^1013) 0 := pairCut s h eq 849 1013 340923730 (by decide +kernel)
include s h eq in
private theorem c595 : Cut (present s) (2^1011 ||| 2^1013) 0 := pairCut s h eq 1011 1013 271323180 (by decide +kernel)
include s h eq in
private theorem c596 : Cut (present s) (2^447 ||| 2^1013) 0 := pairCut s h eq 447 1013 469834050 (by decide +kernel)
include s h eq in
private theorem c597 : Cut (present s) (2^585 ||| 2^1013) 0 := pairCut s h eq 585 1013 271323180 (by decide +kernel)
include s h eq in
private theorem c598 : Cut (present s) (2^627 ||| 2^1013) 0 := pairCut s h eq 627 1013 271323180 (by decide +kernel)
include s h eq in
private theorem c599 : Cut (present s) (2^491 ||| 2^508 ||| 2^675) 0 := manyCut s h eq {491,508,675} {1,2,3,4,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c600 : Cut (present s) (2^491 ||| 2^681) 0 := pairCut s h eq 681 491 8519810 (by decide +kernel)
include s h eq in
private theorem c601 : Cut (present s) (2^687 ||| 2^1013) 0 := pairCut s h eq 687 1013 83891244 (by decide +kernel)
include s h eq in
private theorem c602 : Cut (present s) (2^491 ||| 2^699) 0 := pairCut s h eq 699 491 142611532 (by decide +kernel)
include s h eq in
private theorem c603 : Cut (present s) (2^491 ||| 2^508 ||| 2^723) 0 := manyCut s h eq {491,508,723} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c604 : Cut (present s) (2^808 ||| 2^1013) 0 := pairCut s h eq 808 1013 151000076 (by decide +kernel)
include s h eq in
private theorem c605 : Cut (present s) (2^591 ||| 2^1599) 0 := pairCut s h eq 1599 591 201332272 (by decide +kernel)
include s h eq in
private theorem c606 : Cut (present s) (2^591 ||| 2^1641) 0 := pairCut s h eq 1641 591 469833264 (by decide +kernel)
include s h eq in
private theorem c607 : Cut (present s) (2^591 ||| 2^1654) 0 := pairCut s h eq 1654 591 470095408 (by decide +kernel)
include s h eq in
private theorem c608 : Cut (present s) (2^591 ||| 2^1744) 0 := pairCut s h eq 1744 591 271716402 (by decide +kernel)
include s h eq in
private theorem c609 : Cut (present s) (2^1013 ||| 2^1558 ||| 2^1581) 0 := manyCut s h eq {1013,1558,1581} {1,2,3} {2} 1 (by decide +kernel)
include s h eq in
private theorem c610 : Cut (present s) (2^856 ||| 2^1013) 0 := pairCut s h eq 856 1013 151000108 (by decide +kernel)
include s h eq in
private theorem c611 : Cut (present s) (2^491 ||| 2^508 ||| 2^639 ||| 2^898) 0 := manyCut s h eq {491,508,639,898} {2,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c612 : Cut (present s) (2^843 ||| 2^1653) 0 := pairCut s h eq 1653 843 83891748 (by decide +kernel)
include s h eq in
private theorem c613 : Cut (present s) (2^843 ||| 2^1749) 0 := pairCut s h eq 1749 843 83891778 (by decide +kernel)
include s h eq in
private theorem c614 : Cut (present s) (2^843 ||| 2^1013 ||| 2^1654) 0 := manyCut s h eq {843,1013,1654} {1,2,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c615 : Cut (present s) (2^508 ||| 2^802 ||| 2^843) 0 := manyCut s h eq {508,802,843} {1,2,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c616 : Cut (present s) (2^832 ||| 2^843 ||| 2^1013) 0 := manyCut s h eq {832,843,1013} {1,2,3,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c617 : Cut (present s) (2^843 ||| 2^844) 0 := pairCut s h eq 844 843 201333761 (by decide +kernel)
include s h eq in
private theorem c618 : Cut (present s) (2^508 ||| 2^843 ||| 2^940) 0 := manyCut s h eq {508,843,940} {1,2,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c619 : Cut (present s) (2^988 ||| 2^1013) 0 := pairCut s h eq 988 1013 20971840 (by decide +kernel)
include s h eq in
private theorem c620 : Cut (present s) (2^1012 ||| 2^1013) 0 := pairCut s h eq 1012 1013 271323180 (by decide +kernel)
include s h eq in
private theorem c621 : Cut (present s) (2^1013 ||| 2^1024) 0 := pairCut s h eq 1024 1013 20971840 (by decide +kernel)
include s h eq in
private theorem c622 : Cut (present s) (2^1013 ||| 2^1036) 0 := pairCut s h eq 1036 1013 20971840 (by decide +kernel)
include s h eq in
private theorem c623 : Cut (present s) (2^939 ||| 2^1569) 0 := pairCut s h eq 1569 939 167778356 (by decide +kernel)
include s h eq in
private theorem c624 : Cut (present s) (2^939 ||| 2^1605) 0 := pairCut s h eq 1605 939 68165168 (by decide +kernel)
include s h eq in
private theorem c625 : Cut (present s) (2^939 ||| 2^1641) 0 := pairCut s h eq 1641 939 338763312 (by decide +kernel)
include s h eq in
private theorem c626 : Cut (present s) (2^939 ||| 2^1653) 0 := pairCut s h eq 1653 939 69213476 (by decide +kernel)
include s h eq in
private theorem c627 : Cut (present s) (2^939 ||| 2^1749) 0 := pairCut s h eq 1749 939 83891778 (by decide +kernel)
include s h eq in
private theorem c628 : Cut (present s) (2^593 ||| 2^851) 0 := pairCut s h eq 851 593 75502866 (by decide +kernel)
include s h eq in
private theorem c629 : Cut (present s) (2^593 ||| 2^857) 0 := pairCut s h eq 857 593 67378316 (by decide +kernel)
include s h eq in
private theorem c630 : Cut (present s) (2^593 ||| 2^1606) 0 := pairCut s h eq 1606 593 75502642 (by decide +kernel)
include s h eq in
private theorem c631 : Cut (present s) (2^593 ||| 2^1744) 0 := pairCut s h eq 1744 593 271716402 (by decide +kernel)
include s h eq in
private theorem c632 : Cut (present s) (2^405 ||| 2^593) 0 := pairCut s h eq 405 593 8650884 (by decide +kernel)
include s h eq in
private theorem c633 : Cut (present s) (2^447 ||| 2^593) 0 := pairCut s h eq 447 593 8650884 (by decide +kernel)
include s h eq in
private theorem c634 : Cut (present s) (2^495 ||| 2^593) 0 := pairCut s h eq 495 593 8650884 (by decide +kernel)
include s h eq in
private theorem c635 : Cut (present s) (2^531 ||| 2^593) 0 := pairCut s h eq 531 593 142611504 (by decide +kernel)
include s h eq in
private theorem c636 : Cut (present s) (2^591 ||| 2^593) 0 := pairCut s h eq 591 593 271716402 (by decide +kernel)
include s h eq in
private theorem c637 : Cut (present s) (2^593 ||| 2^603) 0 := pairCut s h eq 603 593 271716402 (by decide +kernel)
include s h eq in
private theorem c638 : Cut (present s) (2^593 ||| 2^639) 0 := pairCut s h eq 639 593 8650884 (by decide +kernel)
include s h eq in
private theorem c639 : Cut (present s) (2^593 ||| 2^808) 0 := pairCut s h eq 808 593 271716402 (by decide +kernel)
include s h eq in
private theorem c640 : Cut (present s) (2^593 ||| 2^1577) 0 := pairCut s h eq 1577 593 271716402 (by decide +kernel)
include s h eq in
private theorem c641 : Cut (present s) (2^593 ||| 2^1583) 0 := pairCut s h eq 1583 593 340532364 (by decide +kernel)
include s h eq in
private theorem c642 : Cut (present s) (2^593 ||| 2^1595) 0 := pairCut s h eq 1595 593 469832722 (by decide +kernel)
include s h eq in
private theorem c643 : Cut (present s) (2^593 ||| 2^833 ||| 2^1557) 0 := manyCut s h eq {593,833,1557} {1,3,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c644 : Cut (present s) (2^593 ||| 2^833 ||| 2^1558) 0 := manyCut s h eq {593,833,1558} {1,3,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c645 : Cut (present s) (2^593 ||| 2^833 ||| 2^1559) 0 := manyCut s h eq {593,833,1559} {1,3,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c646 : Cut (present s) (2^593 ||| 2^1607) 0 := pairCut s h eq 1607 593 75502642 (by decide +kernel)
include s h eq in
private theorem c647 : Cut (present s) (2^593 ||| 2^1643) 0 := pairCut s h eq 1643 593 469833868 (by decide +kernel)
include s h eq in
private theorem c648 : Cut (present s) (2^593 ||| 2^833 ||| 2^1667) 0 := manyCut s h eq {593,833,1667} {1,3,5} {2} 1 (by decide +kernel)
include s h eq in
private theorem c649 : Cut (present s) (2^833 ||| 2^1739) 0 := pairCut s h eq 1739 833 469832770 (by decide +kernel)
include s h eq in
private theorem c650 : Cut (present s) (2^593 ||| 2^1745) 0 := pairCut s h eq 1745 593 271716402 (by decide +kernel)
include s h eq in
private theorem c651 : Cut (present s) (2^833 ||| 2^1751) 0 := pairCut s h eq 1751 833 83891274 (by decide +kernel)
include s h eq in
private theorem c652 : Cut (present s) (2^833 ||| 2^1781) 0 := pairCut s h eq 1781 833 201333028 (by decide +kernel)
include s h eq in
private theorem c653 : Cut (present s) (2^833 ||| 2^1829) 0 := pairCut s h eq 1829 833 469833312 (by decide +kernel)
include s h eq in
private theorem c654 : Cut (present s) (2^508 ||| 2^1641) 0 := pairCut s h eq 1641 508 469833868 (by decide +kernel)
include s h eq in
private theorem c655 : Cut (present s) (2^801 ||| 2^1569) 0 := pairCut s h eq 801 1569 271847476 (by decide +kernel)
include s h eq in
private theorem c656 : Cut (present s) (2^508 ||| 2^843 ||| 2^1569) 0 := manyCut s h eq {508,843,1569} {1,2,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c657 : Cut (present s) (2^855 ||| 2^1569) 0 := pairCut s h eq 855 1569 201332004 (by decide +kernel)
include s h eq in
private theorem c658 : Cut (present s) (2^891 ||| 2^1569) 0 := pairCut s h eq 891 1569 201332004 (by decide +kernel)
include s h eq in
private theorem c659 : Cut (present s) (2^1035 ||| 2^1569) 0 := pairCut s h eq 1035 1569 340401736 (by decide +kernel)
include s h eq in
private theorem c660 : Cut (present s) (2^1569 ||| 2^1570) 0 := pairCut s h eq 1570 1569 271847476 (by decide +kernel)
include s h eq in
private theorem c661 : Cut (present s) (2^1569 ||| 2^1582) 0 := pairCut s h eq 1582 1569 34079240 (by decide +kernel)
include s h eq in
private theorem c662 : Cut (present s) (2^1569 ||| 2^1750) 0 := pairCut s h eq 1750 1569 340399690 (by decide +kernel)
include s h eq in
private theorem c663 : Cut (present s) (2^593 ||| 2^845 ||| 2^849) 0 := manyCut s h eq {593,845,849} {1,3,4} {1} 1 (by decide +kernel)
include s h eq in
private theorem c664 : Cut (present s) (2^508 ||| 2^845 ||| 2^1569) 0 := manyCut s h eq {508,845,1569} {1,2,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c665 : Cut (present s) (2^508 ||| 2^845 ||| 2^1570) 0 := manyCut s h eq {508,845,1570} {1,2,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c666 : Cut (present s) (2^508 ||| 2^845 ||| 2^1750) 0 := manyCut s h eq {508,845,1750} {1,2,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c667 : Cut (present s) (2^593 ||| 2^831 ||| 2^1558) 0 := manyCut s h eq {593,831,1558} {1,3,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c668 : Cut (present s) (2^593 ||| 2^832 ||| 2^1558) 0 := manyCut s h eq {593,832,1558} {1,3,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c669 : Cut (present s) (2^845 ||| 2^1649) 0 := pairCut s h eq 1649 845 469832740 (by decide +kernel)
include s h eq in
private theorem c670 : Cut (present s) (2^845 ||| 2^1558 ||| 2^1655) 0 := manyCut s h eq {845,1558,1655} {1,2,5} {2} 1 (by decide +kernel)
include s h eq in
private theorem c671 : Cut (present s) (2^855 ||| 2^1653) 0 := pairCut s h eq 1653 855 338959652 (by decide +kernel)
include s h eq in
private theorem c672 : Cut (present s) (2^855 ||| 2^1749) 0 := pairCut s h eq 1749 855 83891778 (by decide +kernel)
include s h eq in
private theorem c673 : Cut (present s) (2^629 ||| 2^831) 0 := pairCut s h eq 831 629 469832996 (by decide +kernel)
include s h eq in
private theorem c674 : Cut (present s) (2^629 ||| 2^939) 0 := pairCut s h eq 939 629 470881572 (by decide +kernel)
include s h eq in
private theorem c675 : Cut (present s) (2^629 ||| 2^833) 0 := pairCut s h eq 833 629 201332004 (by decide +kernel)
include s h eq in
private theorem c676 : Cut (present s) (2^629 ||| 2^851) 0 := pairCut s h eq 851 629 340925586 (by decide +kernel)
include s h eq in
private theorem c677 : Cut (present s) (2^629 ||| 2^857) 0 := pairCut s h eq 857 629 75502636 (by decide +kernel)
include s h eq in
private theorem c678 : Cut (present s) (2^629 ||| 2^893) 0 := pairCut s h eq 893 629 469832996 (by decide +kernel)
include s h eq in
private theorem c679 : Cut (present s) (2^629 ||| 2^941) 0 := pairCut s h eq 941 629 201332004 (by decide +kernel)
include s h eq in
private theorem c680 : Cut (present s) (2^629 ||| 2^1582) 0 := pairCut s h eq 1582 629 75503116 (by decide +kernel)
include s h eq in
private theorem c681 : Cut (present s) (2^629 ||| 2^845 ||| 2^1600) 0 := manyCut s h eq {629,845,1600} {1,2,3,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c682 : Cut (present s) (2^629 ||| 2^845 ||| 2^1654) 0 := manyCut s h eq {629,845,1654} {1,2,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c683 : Cut (present s) (2^629 ||| 2^1744) 0 := pairCut s h eq 1744 629 469833874 (by decide +kernel)
include s h eq in
private theorem c684 : Cut (present s) (2^629 ||| 2^826) 0 := pairCut s h eq 826 629 271323180 (by decide +kernel)
include s h eq in
private theorem c685 : Cut (present s) (2^629 ||| 2^856) 0 := pairCut s h eq 856 629 75502636 (by decide +kernel)
include s h eq in
private theorem c686 : Cut (present s) (2^629 ||| 2^845 ||| 2^1599) 0 := manyCut s h eq {629,845,1599} {1,2,3,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c687 : Cut (present s) (2^845 ||| 2^1653) 0 := pairCut s h eq 1653 845 83891748 (by decide +kernel)
include s h eq in
private theorem c688 : Cut (present s) (2^845 ||| 2^1749) 0 := pairCut s h eq 1749 845 83891778 (by decide +kernel)
include s h eq in
private theorem c689 : Cut (present s) (2^677 ||| 2^851) 0 := pairCut s h eq 851 677 75502866 (by decide +kernel)
include s h eq in
private theorem c690 : Cut (present s) (2^677 ||| 2^857) 0 := pairCut s h eq 857 677 75502860 (by decide +kernel)
include s h eq in
private theorem c691 : Cut (present s) (2^677 ||| 2^1582) 0 := pairCut s h eq 1582 677 75503116 (by decide +kernel)
include s h eq in
private theorem c692 : Cut (present s) (2^677 ||| 2^1606) 0 := pairCut s h eq 1606 677 75503122 (by decide +kernel)
include s h eq in
private theorem c693 : Cut (present s) (2^508 ||| 2^603) 0 := pairCut s h eq 603 508 8913032 (by decide +kernel)
include s h eq in
private theorem c694 : Cut (present s) (2^677 ||| 2^1577) 0 := pairCut s h eq 1577 677 469832716 (by decide +kernel)
include s h eq in
private theorem c695 : Cut (present s) (2^677 ||| 2^1595) 0 := pairCut s h eq 1595 677 469832722 (by decide +kernel)
include s h eq in
private theorem c696 : Cut (present s) (2^508 ||| 2^677 ||| 2^833 ||| 2^849) 0 := manyCut s h eq {508,677,833,849} {1,2,4} {1} 1 (by decide +kernel)
include s h eq in
private theorem c697 : Cut (present s) (2^508 ||| 2^677 ||| 2^1605) 0 := manyCut s h eq {508,677,1605} {1,2,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c698 : Cut (present s) (2^405 ||| 2^843) 0 := pairCut s h eq 405 843 469832838 (by decide +kernel)
include s h eq in
private theorem c699 : Cut (present s) (2^459 ||| 2^843) 0 := pairCut s h eq 459 843 337189889 (by decide +kernel)
include s h eq in
private theorem c700 : Cut (present s) (2^495 ||| 2^843) 0 := pairCut s h eq 495 843 469832740 (by decide +kernel)
include s h eq in
private theorem c701 : Cut (present s) (2^585 ||| 2^843) 0 := pairCut s h eq 585 843 469832770 (by decide +kernel)
include s h eq in
private theorem c702 : Cut (present s) (2^508 ||| 2^843 ||| 2^1570) 0 := manyCut s h eq {508,843,1570} {1,2,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c703 : Cut (present s) (2^843 ||| 2^1557 ||| 2^1654) 0 := manyCut s h eq {843,1557,1654} {1,2,5} {2} 1 (by decide +kernel)
include s h eq in
private theorem c704 : Cut (present s) (2^508 ||| 2^843 ||| 2^1750) 0 := manyCut s h eq {508,843,1750} {1,2,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c705 : Cut (present s) (2^591 ||| 2^677 ||| 2^1011) 0 := manyCut s h eq {591,677,1011} {1,2,3,4,5} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c706 : Cut (present s) (2^627 ||| 2^1011) 0 := pairCut s h eq 627 1011 271323180 (by decide +kernel)
include s h eq in
private theorem c707 : Cut (present s) (2^681 ||| 2^1011) 0 := pairCut s h eq 681 1011 340925762 (by decide +kernel)
include s h eq in
private theorem c708 : Cut (present s) (2^687 ||| 2^1011) 0 := pairCut s h eq 687 1011 83891244 (by decide +kernel)
include s h eq in
private theorem c709 : Cut (present s) (2^508 ||| 2^699) 0 := pairCut s h eq 699 508 8913032 (by decide +kernel)
include s h eq in
private theorem c710 : Cut (present s) (2^508 ||| 2^677 ||| 2^723) 0 := manyCut s h eq {508,677,723} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c711 : Cut (present s) (2^508 ||| 2^639 ||| 2^833 ||| 2^1011 ||| 2^1569) 0 := manyCut s h eq {508,639,833,1011,1569} {2,4,6} {1} 1 (by decide +kernel)
include s h eq in
private theorem c712 : Cut (present s) (2^508 ||| 2^639 ||| 2^833 ||| 2^1011 ||| 2^1570) 0 := manyCut s h eq {508,639,833,1011,1570} {2,4,6} {1} 1 (by decide +kernel)
include s h eq in
private theorem c713 : Cut (present s) (2^1011 ||| 2^1557 ||| 2^1654) 0 := manyCut s h eq {1011,1557,1654} {1,2,5} {2} 1 (by decide +kernel)
include s h eq in
private theorem c714 : Cut (present s) (2^508 ||| 2^639 ||| 2^1750) 0 := manyCut s h eq {508,639,1750} {1,2,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c715 : Cut (present s) (2^677 ||| 2^845 ||| 2^849) 0 := manyCut s h eq {677,845,849} {1,3,4} {1} 1 (by decide +kernel)
include s h eq in
private theorem c716 : Cut (present s) (2^677 ||| 2^845 ||| 2^855) 0 := manyCut s h eq {677,845,855} {2,3,4} {1} 1 (by decide +kernel)
include s h eq in
private theorem c717 : Cut (present s) (2^845 ||| 2^1557 ||| 2^1654) 0 := manyCut s h eq {845,1557,1654} {1,2,5} {2} 1 (by decide +kernel)
include s h eq in
private theorem c718 : Cut (present s) (2^677 ||| 2^1011 ||| 2^1581) 0 := manyCut s h eq {677,1011,1581} {1,2,3} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c719 : Cut (present s) (2^808 ||| 2^1011) 0 := pairCut s h eq 808 1011 151000076 (by decide +kernel)
include s h eq in
private theorem c720 : Cut (present s) (2^826 ||| 2^1011) 0 := pairCut s h eq 826 1011 271323180 (by decide +kernel)
include s h eq in
private theorem c721 : Cut (present s) (2^856 ||| 2^1011) 0 := pairCut s h eq 856 1011 151000108 (by decide +kernel)
include s h eq in
private theorem c722 : Cut (present s) (2^845 ||| 2^1011 ||| 2^1654) 0 := manyCut s h eq {845,1011,1654} {1,2,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c723 : Cut (present s) (2^677 ||| 2^1011 ||| 2^1744) 0 := manyCut s h eq {677,1011,1744} {1,2,3,4,5} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c724 : Cut (present s) (2^677 ||| 2^1013 ||| 2^1581) 0 := manyCut s h eq {677,1013,1581} {1,2,3} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c725 : Cut (present s) (2^1013 ||| 2^1653) 0 := pairCut s h eq 1653 1013 83891748 (by decide +kernel)
include s h eq in
private theorem c726 : Cut (present s) (2^591 ||| 2^677 ||| 2^1013) 0 := manyCut s h eq {591,677,1013} {1,2,3,4,5} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c727 : Cut (present s) (2^508 ||| 2^681) 0 := pairCut s h eq 681 508 142611538 (by decide +kernel)
include s h eq in
private theorem c728 : Cut (present s) (2^405 ||| 2^891) 0 := pairCut s h eq 891 405 469833862 (by decide +kernel)
include s h eq in
private theorem c729 : Cut (present s) (2^405 ||| 2^1569) 0 := pairCut s h eq 1569 405 201332296 (by decide +kernel)
include s h eq in
private theorem c730 : Cut (present s) (2^405 ||| 2^1641) 0 := pairCut s h eq 1641 405 201332272 (by decide +kernel)
include s h eq in
private theorem c731 : Cut (present s) (2^1013 ||| 2^1557 ||| 2^1654) 0 := manyCut s h eq {1013,1557,1654} {1,2,5} {2} 1 (by decide +kernel)
include s h eq in
private theorem c732 : Cut (present s) (2^677 ||| 2^1013 ||| 2^1744) 0 := manyCut s h eq {677,1013,1744} {1,2,3,4,5} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c733 : Cut (present s) (2^801 ||| 2^1570) 0 := pairCut s h eq 801 1570 271847476 (by decide +kernel)
include s h eq in
private theorem c734 : Cut (present s) (2^508 ||| 2^639 ||| 2^831 ||| 2^1013 ||| 2^1570) 0 := manyCut s h eq {508,639,831,1013,1570} {2,4,6} {1} 1 (by decide +kernel)
include s h eq in
private theorem c735 : Cut (present s) (2^855 ||| 2^1570) 0 := pairCut s h eq 855 1570 470357284 (by decide +kernel)
include s h eq in
private theorem c736 : Cut (present s) (2^891 ||| 2^1570) 0 := pairCut s h eq 891 1570 469832996 (by decide +kernel)
include s h eq in
private theorem c737 : Cut (present s) (2^939 ||| 2^1570) 0 := pairCut s h eq 939 1570 100668468 (by decide +kernel)
include s h eq in
private theorem c738 : Cut (present s) (2^725 ||| 2^891) 0 := pairCut s h eq 891 725 471931026 (by decide +kernel)
include s h eq in
private theorem c739 : Cut (present s) (2^725 ||| 2^851) 0 := pairCut s h eq 851 725 340925586 (by decide +kernel)
include s h eq in
private theorem c740 : Cut (present s) (2^725 ||| 2^857) 0 := pairCut s h eq 857 725 75502860 (by decide +kernel)
include s h eq in
private theorem c741 : Cut (present s) (2^725 ||| 2^893) 0 := pairCut s h eq 893 725 201332882 (by decide +kernel)
include s h eq in
private theorem c742 : Cut (present s) (2^725 ||| 2^941) 0 := pairCut s h eq 941 725 3145776 (by decide +kernel)
include s h eq in
private theorem c743 : Cut (present s) (2^725 ||| 2^1582) 0 := pairCut s h eq 1582 725 75503116 (by decide +kernel)
include s h eq in
private theorem c744 : Cut (present s) (2^447 ||| 2^725) 0 := pairCut s h eq 447 725 9437328 (by decide +kernel)
include s h eq in
private theorem c745 : Cut (present s) (2^459 ||| 2^725) 0 := pairCut s h eq 459 725 9437328 (by decide +kernel)
include s h eq in
private theorem c746 : Cut (present s) (2^489 ||| 2^725) 0 := pairCut s h eq 489 725 347216050 (by decide +kernel)
include s h eq in
private theorem c747 : Cut (present s) (2^513 ||| 2^725) 0 := pairCut s h eq 513 725 75503794 (by decide +kernel)
include s h eq in
private theorem c748 : Cut (present s) (2^531 ||| 2^725) 0 := pairCut s h eq 531 725 3145776 (by decide +kernel)
include s h eq in
private theorem c749 : Cut (present s) (2^591 ||| 2^725) 0 := pairCut s h eq 591 725 142612530 (by decide +kernel)
include s h eq in
private theorem c750 : Cut (present s) (2^603 ||| 2^725) 0 := pairCut s h eq 603 725 340334642 (by decide +kernel)
include s h eq in
private theorem c751 : Cut (present s) (2^627 ||| 2^725) 0 := pairCut s h eq 627 725 9437328 (by decide +kernel)
include s h eq in
private theorem c752 : Cut (present s) (2^639 ||| 2^725) 0 := pairCut s h eq 639 725 9437328 (by decide +kernel)
include s h eq in
private theorem c753 : Cut (present s) (2^508 ||| 2^675 ||| 2^725) 0 := manyCut s h eq {508,675,725} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c754 : Cut (present s) (2^681 ||| 2^725) 0 := pairCut s h eq 681 725 275910770 (by decide +kernel)
include s h eq in
private theorem c755 : Cut (present s) (2^687 ||| 2^725) 0 := pairCut s h eq 687 725 284430580 (by decide +kernel)
include s h eq in
private theorem c756 : Cut (present s) (2^699 ||| 2^725) 0 := pairCut s h eq 699 725 284692728 (by decide +kernel)
include s h eq in
private theorem c757 : Cut (present s) (2^723 ||| 2^725) 0 := pairCut s h eq 723 725 3145776 (by decide +kernel)
include s h eq in
private theorem c758 : Cut (present s) (2^725 ||| 2^1559) 0 := pairCut s h eq 1559 725 481302704 (by decide +kernel)
include s h eq in
private theorem c759 : Cut (present s) (2^592 ||| 2^593) 0 := pairCut s h eq 593 592 271716402 (by decide +kernel)
include s h eq in
private theorem c760 : Cut (present s) (2^592 ||| 2^689) 0 := pairCut s h eq 689 592 8650884 (by decide +kernel)
include s h eq in
private theorem c761 : Cut (present s) (2^592 ||| 2^701) 0 := pairCut s h eq 701 592 340530380 (by decide +kernel)
include s h eq in
private theorem c762 : Cut (present s) (2^592 ||| 2^725) 0 := pairCut s h eq 725 592 75502642 (by decide +kernel)
include s h eq in
private theorem c763 : Cut (present s) (2^592 ||| 2^851) 0 := pairCut s h eq 851 592 75502866 (by decide +kernel)
include s h eq in
private theorem c764 : Cut (present s) (2^592 ||| 2^1599) 0 := pairCut s h eq 1599 592 469833264 (by decide +kernel)
include s h eq in
private theorem c765 : Cut (present s) (2^592 ||| 2^1582) 0 := pairCut s h eq 1582 592 340532364 (by decide +kernel)
include s h eq in
private theorem c766 : Cut (present s) (2^592 ||| 2^1600) 0 := pairCut s h eq 1600 592 201332272 (by decide +kernel)
include s h eq in
private theorem c767 : Cut (present s) (2^592 ||| 2^1606) 0 := pairCut s h eq 1606 592 75502642 (by decide +kernel)
include s h eq in
private theorem c768 : Cut (present s) (2^592 ||| 2^1642) 0 := pairCut s h eq 1642 592 469833264 (by decide +kernel)
include s h eq in
private theorem c769 : Cut (present s) (2^592 ||| 2^1654) 0 := pairCut s h eq 1654 592 201332272 (by decide +kernel)
include s h eq in
private theorem c770 : Cut (present s) (2^592 ||| 2^1744) 0 := pairCut s h eq 1744 592 271716402 (by decide +kernel)
include s h eq in
private theorem c771 : Cut (present s) (2^447 ||| 2^592) 0 := pairCut s h eq 447 592 8650884 (by decide +kernel)
include s h eq in
private theorem c772 : Cut (present s) (2^592 ||| 2^1577) 0 := pairCut s h eq 1577 592 271716402 (by decide +kernel)
include s h eq in
private theorem c773 : Cut (present s) (2^592 ||| 2^831 ||| 2^1558) 0 := manyCut s h eq {592,831,1558} {1,3,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c774 : Cut (present s) (2^592 ||| 2^833 ||| 2^1558) 0 := manyCut s h eq {592,833,1558} {1,3,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c775 : Cut (present s) (2^592 ||| 2^941 ||| 2^1558) 0 := manyCut s h eq {592,941,1558} {3,4,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c776 : Cut (present s) (2^592 ||| 2^1013) 0 := pairCut s h eq 1013 592 469833868 (by decide +kernel)
include s h eq in
private theorem c777 : Cut (present s) (2^592 ||| 2^1743) 0 := pairCut s h eq 1743 592 271716402 (by decide +kernel)
include s h eq in
private theorem c778 : Cut (present s) (2^495 ||| 2^592) 0 := pairCut s h eq 495 592 8650884 (by decide +kernel)
include s h eq in
private theorem c779 : Cut (present s) (2^592 ||| 2^1558 ||| 2^1601) 0 := manyCut s h eq {592,1558,1601} {1,3,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c780 : Cut (present s) (2^592 ||| 2^1607) 0 := pairCut s h eq 1607 592 75502642 (by decide +kernel)
include s h eq in
private theorem c781 : Cut (present s) (2^592 ||| 2^1011) 0 := pairCut s h eq 1011 592 469833868 (by decide +kernel)
include s h eq in
private theorem c782 : Cut (present s) (2^803 ||| 2^1569) 0 := pairCut s h eq 803 1569 271847476 (by decide +kernel)
include s h eq in
private theorem c783 : Cut (present s) (2^857 ||| 2^1569) 0 := pairCut s h eq 857 1569 470357284 (by decide +kernel)
include s h eq in
private theorem c784 : Cut (present s) (2^893 ||| 2^1569) 0 := pairCut s h eq 893 1569 469832996 (by decide +kernel)
include s h eq in
private theorem c785 : Cut (present s) (2^417 ||| 2^1569) 0 := pairCut s h eq 417 1569 271847476 (by decide +kernel)
include s h eq in
private theorem c786 : Cut (present s) (2^447 ||| 2^1569) 0 := pairCut s h eq 447 1569 469832852 (by decide +kernel)
include s h eq in
private theorem c787 : Cut (present s) (2^489 ||| 2^1569) 0 := pairCut s h eq 489 1569 201333320 (by decide +kernel)
include s h eq in
private theorem c788 : Cut (present s) (2^495 ||| 2^1569) 0 := pairCut s h eq 495 1569 469832740 (by decide +kernel)
include s h eq in
private theorem c789 : Cut (present s) (2^790 ||| 2^1569) 0 := pairCut s h eq 790 1569 469834312 (by decide +kernel)
include s h eq in
private theorem c790 : Cut (present s) (2^802 ||| 2^1569) 0 := pairCut s h eq 802 1569 271847476 (by decide +kernel)
include s h eq in
private theorem c791 : Cut (present s) (2^826 ||| 2^1569) 0 := pairCut s h eq 826 1569 67246664 (by decide +kernel)
include s h eq in
private theorem c792 : Cut (present s) (2^1569 ||| 2^1577) 0 := pairCut s h eq 1577 1569 34079240 (by decide +kernel)
include s h eq in
private theorem c793 : Cut (present s) (2^1569 ||| 2^1583) 0 := pairCut s h eq 1583 1569 34079240 (by decide +kernel)
include s h eq in
private theorem c794 : Cut (present s) (2^1569 ||| 2^1667) 0 := pairCut s h eq 1667 1569 34079240 (by decide +kernel)
include s h eq in
private theorem c795 : Cut (present s) (2^592 ||| 2^1745) 0 := pairCut s h eq 1745 592 271716402 (by decide +kernel)
include s h eq in
private theorem c796 : Cut (present s) (2^592 ||| 2^1558 ||| 2^1751) 0 := manyCut s h eq {592,1558,1751} {3,4,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c797 : Cut (present s) (2^592 ||| 2^1781) 0 := pairCut s h eq 1781 592 469833868 (by decide +kernel)
include s h eq in
private theorem c798 : Cut (present s) (2^592 ||| 2^1829) 0 := pairCut s h eq 1829 592 469833868 (by decide +kernel)
include s h eq in
private theorem c799 : Cut (present s) (2^509 ||| 2^843 ||| 2^1569) 0 := manyCut s h eq {509,843,1569} {1,2,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c800 : Cut (present s) (2^843 ||| 2^1037 ||| 2^1558) 0 := manyCut s h eq {843,1037,1558} {3,4,6} {1} 1 (by decide +kernel)
include s h eq in
private theorem c801 : Cut (present s) (2^592 ||| 2^677 ||| 2^849) 0 := manyCut s h eq {592,677,849} {1,3,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c802 : Cut (present s) (2^701 ||| 2^849) 0 := pairCut s h eq 701 849 67639570 (by decide +kernel)
include s h eq in
private theorem c803 : Cut (present s) (2^803 ||| 2^849) 0 := pairCut s h eq 803 849 16908546 (by decide +kernel)
include s h eq in
private theorem c804 : Cut (present s) (2^592 ||| 2^845 ||| 2^849) 0 := manyCut s h eq {592,845,849} {1,3,4} {1} 1 (by decide +kernel)
include s h eq in
private theorem c805 : Cut (present s) (2^849 ||| 2^851) 0 := pairCut s h eq 851 849 1179666 (by decide +kernel)
include s h eq in
private theorem c806 : Cut (present s) (2^849 ||| 2^893) 0 := pairCut s h eq 893 849 83892306 (by decide +kernel)
include s h eq in
private theorem c807 : Cut (present s) (2^849 ||| 2^1037) 0 := pairCut s h eq 1037 849 274337882 (by decide +kernel)
include s h eq in
private theorem c808 : Cut (present s) (2^801 ||| 2^1558 ||| 2^1581) 0 := manyCut s h eq {801,1558,1581} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c809 : Cut (present s) (2^803 ||| 2^1558 ||| 2^1581) 0 := manyCut s h eq {803,1558,1581} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c810 : Cut (present s) (2^857 ||| 2^1581) 0 := pairCut s h eq 857 1581 786444 (by decide +kernel)
include s h eq in
private theorem c811 : Cut (present s) (2^417 ||| 2^1558 ||| 2^1581) 0 := manyCut s h eq {417,1558,1581} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c812 : Cut (present s) (2^592 ||| 2^1739) 0 := pairCut s h eq 1739 592 71309452 (by decide +kernel)
include s h eq in
private theorem c813 : Cut (present s) (2^891 ||| 2^1558 ||| 2^1605) 0 := manyCut s h eq {891,1558,1605} {1,2,4} {2} 1 (by decide +kernel)
include s h eq in
private theorem c814 : Cut (present s) (2^1035 ||| 2^1605) 0 := pairCut s h eq 1035 1605 100668744 (by decide +kernel)
include s h eq in
private theorem c815 : Cut (present s) (2^629 ||| 2^1661) 0 := pairCut s h eq 629 1661 469832850 (by decide +kernel)
include s h eq in
private theorem c816 : Cut (present s) (2^509 ||| 2^1641) 0 := pairCut s h eq 509 1641 469832844 (by decide +kernel)
include s h eq in
private theorem c817 : Cut (present s) (2^801 ||| 2^1641) 0 := pairCut s h eq 801 1641 201333296 (by decide +kernel)
include s h eq in
private theorem c818 : Cut (present s) (2^803 ||| 2^1641) 0 := pairCut s h eq 803 1641 469834288 (by decide +kernel)
include s h eq in
private theorem c819 : Cut (present s) (2^417 ||| 2^1641) 0 := pairCut s h eq 417 1641 201333296 (by decide +kernel)
include s h eq in
private theorem c820 : Cut (present s) (2^459 ||| 2^1641) 0 := pairCut s h eq 459 1641 469832856 (by decide +kernel)
include s h eq in
private theorem c821 : Cut (present s) (2^489 ||| 2^1641) 0 := pairCut s h eq 489 1641 273420364 (by decide +kernel)
include s h eq in
private theorem c822 : Cut (present s) (2^531 ||| 2^1641) 0 := pairCut s h eq 531 1641 273420364 (by decide +kernel)
include s h eq in
private theorem c823 : Cut (present s) (2^603 ||| 2^1641) 0 := pairCut s h eq 603 1641 469832776 (by decide +kernel)
include s h eq in
private theorem c824 : Cut (present s) (2^802 ||| 2^1641) 0 := pairCut s h eq 802 1641 469834288 (by decide +kernel)
include s h eq in
private theorem c825 : Cut (present s) (2^1583 ||| 2^1641) 0 := pairCut s h eq 1583 1641 167777356 (by decide +kernel)
include s h eq in
private theorem c826 : Cut (present s) (2^1641 ||| 2^1643) 0 := pairCut s h eq 1643 1641 273420364 (by decide +kernel)
include s h eq in
private theorem c827 : Cut (present s) (2^1641 ||| 2^1649) 0 := pairCut s h eq 1649 1641 35652128 (by decide +kernel)
include s h eq in
private theorem c828 : Cut (present s) (2^1641 ||| 2^1655) 0 := pairCut s h eq 1655 1641 35652128 (by decide +kernel)
include s h eq in
private theorem c829 : Cut (present s) (2^1641 ||| 2^1661) 0 := pairCut s h eq 1661 1641 35652128 (by decide +kernel)
include s h eq in
private theorem c830 : Cut (present s) (2^1641 ||| 2^1667) 0 := pairCut s h eq 1667 1641 35652128 (by decide +kernel)
include s h eq in
private theorem c831 : Cut (present s) (2^1641 ||| 2^1829) 0 := pairCut s h eq 1829 1641 35652128 (by decide +kernel)
include s h eq in
private theorem c832 : Cut (present s) (2^1037 ||| 2^1558 ||| 2^1641) 0 := manyCut s h eq {1037,1558,1641} {3,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c833 : Cut (present s) (2^845 ||| 2^855 ||| 2^1641) 0 := manyCut s h eq {845,855,1641} {2,3,4} {1} 1 (by decide +kernel)
include s h eq in
private theorem c834 : Cut (present s) (2^1035 ||| 2^1641) 0 := pairCut s h eq 1035 1641 100668744 (by decide +kernel)
include s h eq in
private theorem c835 : Cut (present s) (2^509 ||| 2^891) 0 := pairCut s h eq 509 891 273813586 (by decide +kernel)
include s h eq in
private theorem c836 : Cut (present s) (2^592 ||| 2^629 ||| 2^891 ||| 2^1558 ||| 2^1793) 0 := manyCut s h eq {592,629,891,1558,1793} {3,5} {1} 1 (by decide +kernel)
include s h eq in
private theorem c837 : Cut (present s) (2^677 ||| 2^891 ||| 2^1641) 0 := manyCut s h eq {677,891,1641} {1,2,3,4,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c838 : Cut (present s) (2^683 ||| 2^891) 0 := pairCut s h eq 683 891 83891282 (by decide +kernel)
include s h eq in
private theorem c839 : Cut (present s) (2^509 ||| 2^893) 0 := pairCut s h eq 509 893 273813586 (by decide +kernel)
include s h eq in
private theorem c840 : Cut (present s) (2^677 ||| 2^893 ||| 2^1641) 0 := manyCut s h eq {677,893,1641} {1,2,3,4,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c841 : Cut (present s) (2^683 ||| 2^893) 0 := pairCut s h eq 683 893 83891282 (by decide +kernel)
include s h eq in
private theorem c842 : Cut (present s) (2^803 ||| 2^1570) 0 := pairCut s h eq 803 1570 271847476 (by decide +kernel)
include s h eq in
private theorem c843 : Cut (present s) (2^857 ||| 2^1570) 0 := pairCut s h eq 857 1570 470357284 (by decide +kernel)
include s h eq in
private theorem c844 : Cut (present s) (2^893 ||| 2^1570) 0 := pairCut s h eq 893 1570 469832996 (by decide +kernel)
include s h eq in
private theorem c845 : Cut (present s) (2^1570 ||| 2^1581) 0 := pairCut s h eq 1581 1570 34079240 (by decide +kernel)
include s h eq in
private theorem c846 : Cut (present s) (2^1570 ||| 2^1749) 0 := pairCut s h eq 1749 1570 340399690 (by decide +kernel)
include s h eq in
private theorem c847 : Cut (present s) (2^405 ||| 2^1570) 0 := pairCut s h eq 405 1570 469834312 (by decide +kernel)
include s h eq in
private theorem c848 : Cut (present s) (2^417 ||| 2^1570) 0 := pairCut s h eq 417 1570 271847476 (by decide +kernel)
include s h eq in
private theorem c849 : Cut (present s) (2^489 ||| 2^1570) 0 := pairCut s h eq 489 1570 469834312 (by decide +kernel)
include s h eq in
private theorem c850 : Cut (present s) (2^790 ||| 2^1570) 0 := pairCut s h eq 790 1570 201333320 (by decide +kernel)
include s h eq in
private theorem c851 : Cut (present s) (2^802 ||| 2^1570) 0 := pairCut s h eq 802 1570 271847476 (by decide +kernel)
include s h eq in
private theorem c852 : Cut (present s) (2^826 ||| 2^1570) 0 := pairCut s h eq 826 1570 67246664 (by decide +kernel)
include s h eq in
private theorem c853 : Cut (present s) (2^832 ||| 2^1570) 0 := pairCut s h eq 832 1570 469834312 (by decide +kernel)
include s h eq in
private theorem c854 : Cut (present s) (2^874 ||| 2^1570) 0 := pairCut s h eq 874 1570 201333320 (by decide +kernel)
include s h eq in
private theorem c855 : Cut (present s) (2^1570 ||| 2^1571) 0 := pairCut s h eq 1571 1570 271847476 (by decide +kernel)
include s h eq in
private theorem c856 : Cut (present s) (2^1570 ||| 2^1577) 0 := pairCut s h eq 1577 1570 34079240 (by decide +kernel)
include s h eq in
private theorem c857 : Cut (present s) (2^1570 ||| 2^1583) 0 := pairCut s h eq 1583 1570 34079240 (by decide +kernel)
include s h eq in
private theorem c858 : Cut (present s) (2^592 ||| 2^831 ||| 2^1557) 0 := manyCut s h eq {592,831,1557} {1,3,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c859 : Cut (present s) (2^592 ||| 2^833 ||| 2^1557) 0 := manyCut s h eq {592,833,1557} {1,3,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c860 : Cut (present s) (2^592 ||| 2^941 ||| 2^1557) 0 := manyCut s h eq {592,941,1557} {3,4,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c861 : Cut (present s) (2^1570 ||| 2^1613) 0 := pairCut s h eq 1613 1570 34079240 (by decide +kernel)
include s h eq in
private theorem c862 : Cut (present s) (2^1570 ||| 2^1649) 0 := pairCut s h eq 1649 1570 167777316 (by decide +kernel)
include s h eq in
private theorem c863 : Cut (present s) (2^1570 ||| 2^1655) 0 := pairCut s h eq 1655 1570 167777332 (by decide +kernel)
include s h eq in
private theorem c864 : Cut (present s) (2^1570 ||| 2^1661) 0 := pairCut s h eq 1661 1570 34079240 (by decide +kernel)
include s h eq in
private theorem c865 : Cut (present s) (2^1570 ||| 2^1667) 0 := pairCut s h eq 1667 1570 34079240 (by decide +kernel)
include s h eq in
private theorem c866 : Cut (present s) (2^1570 ||| 2^1739) 0 := pairCut s h eq 1739 1570 271847476 (by decide +kernel)
include s h eq in
private theorem c867 : Cut (present s) (2^509 ||| 2^843 ||| 2^1570) 0 := manyCut s h eq {509,843,1570} {1,2,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c868 : Cut (present s) (2^843 ||| 2^1037 ||| 2^1557) 0 := manyCut s h eq {843,1037,1557} {3,4,6} {1} 1 (by decide +kernel)
include s h eq in
private theorem c869 : Cut (present s) (2^592 ||| 2^677 ||| 2^1570 ||| 2^1605) 0 := manyCut s h eq {592,677,1570,1605} {1,3,4} {2} 1 (by decide +kernel)
include s h eq in
private theorem c870 : Cut (present s) (2^1559 ||| 2^1570 ||| 2^1605) 0 := manyCut s h eq {1559,1570,1605} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c871 : Cut (present s) (2^1559 ||| 2^1570 ||| 2^1641) 0 := manyCut s h eq {1559,1570,1641} {2,3,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c872 : Cut (present s) (2^1570 ||| 2^1641 ||| 2^1751) 0 := manyCut s h eq {1570,1641,1751} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c873 : Cut (present s) (2^831 ||| 2^1601) 0 := pairCut s h eq 831 1601 273289290 (by decide +kernel)
include s h eq in
private theorem c874 : Cut (present s) (2^1011 ||| 2^1601) 0 := pairCut s h eq 1011 1601 469833026 (by decide +kernel)
include s h eq in
private theorem c875 : Cut (present s) (2^803 ||| 2^1601) 0 := pairCut s h eq 803 1601 469833026 (by decide +kernel)
include s h eq in
private theorem c876 : Cut (present s) (2^592 ||| 2^843 ||| 2^941) 0 := manyCut s h eq {592,843,941} {3,4,5} {1} 1 (by decide +kernel)
include s h eq in
private theorem c877 : Cut (present s) (2^1037 ||| 2^1601) 0 := pairCut s h eq 1037 1601 201331786 (by decide +kernel)
include s h eq in
private theorem c878 : Cut (present s) (2^513 ||| 2^1570 ||| 2^1641 ||| 2^1793) 0 := manyCut s h eq {513,1570,1641,1793} {2,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c879 : Cut (present s) (2^592 ||| 2^639) 0 := pairCut s h eq 639 592 8650884 (by decide +kernel)
include s h eq in
private theorem c880 : Cut (present s) (2^507 ||| 2^677 ||| 2^1641) 0 := manyCut s h eq {507,677,1641} {1,2,3,4,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c881 : Cut (present s) (2^592 ||| 2^627 ||| 2^677) 0 := manyCut s h eq {592,627,677} {1,2,3,4,5} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c882 : Cut (present s) (2^592 ||| 2^677 ||| 2^681) 0 := manyCut s h eq {592,677,681} {6} {0} 0 (by decide +kernel)
include s h eq in
private theorem c883 : Cut (present s) (2^592 ||| 2^687) 0 := pairCut s h eq 687 592 8650884 (by decide +kernel)
include s h eq in
private theorem c884 : Cut (present s) (2^699 ||| 2^1641) 0 := pairCut s h eq 699 1641 100668492 (by decide +kernel)
include s h eq in
private theorem c885 : Cut (present s) (2^723 ||| 2^1641) 0 := pairCut s h eq 723 1641 338828848 (by decide +kernel)
include s h eq in
private theorem c886 : Cut (present s) (2^683 ||| 2^831) 0 := pairCut s h eq 831 683 151001282 (by decide +kernel)
include s h eq in
private theorem c887 : Cut (present s) (2^683 ||| 2^803) 0 := pairCut s h eq 803 683 339942722 (by decide +kernel)
include s h eq in
private theorem c888 : Cut (present s) (2^683 ||| 2^833) 0 := pairCut s h eq 833 683 151001282 (by decide +kernel)
include s h eq in
private theorem c889 : Cut (present s) (2^683 ||| 2^851) 0 := pairCut s h eq 851 683 67247250 (by decide +kernel)
include s h eq in
private theorem c890 : Cut (present s) (2^683 ||| 2^857) 0 := pairCut s h eq 857 683 75502860 (by decide +kernel)
include s h eq in
private theorem c891 : Cut (present s) (2^683 ||| 2^941) 0 := pairCut s h eq 941 683 69212354 (by decide +kernel)
include s h eq in
private theorem c892 : Cut (present s) (2^683 ||| 2^1037) 0 := pairCut s h eq 1037 683 71310658 (by decide +kernel)
include s h eq in
private theorem c893 : Cut (present s) (2^683 ||| 2^1750) 0 := pairCut s h eq 683 1750 4325442 (by decide +kernel)
include s h eq in
private theorem c894 : Cut (present s) (2^725 ||| 2^1750) 0 := pairCut s h eq 725 1750 138417328 (by decide +kernel)
include s h eq in
private theorem c895 : Cut (present s) (2^592 ||| 2^1557 ||| 2^1750) 0 := manyCut s h eq {592,1557,1750} {3,4,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c896 : Cut (present s) (2^1581 ||| 2^1750) 0 := pairCut s h eq 1581 1750 273551438 (by decide +kernel)
include s h eq in
private theorem c897 : Cut (present s) (2^1599 ||| 2^1750) 0 := pairCut s h eq 1599 1750 100669514 (by decide +kernel)
include s h eq in
private theorem c898 : Cut (present s) (2^1605 ||| 2^1750) 0 := pairCut s h eq 1605 1750 307630678 (by decide +kernel)
include s h eq in
private theorem c899 : Cut (present s) (2^1743 ||| 2^1750) 0 := pairCut s h eq 1743 1750 37749312 (by decide +kernel)
include s h eq in
private theorem c900 : Cut (present s) (2^1749 ||| 2^1750) 0 := pairCut s h eq 1749 1750 4325442 (by decide +kernel)
include s h eq in
private theorem c901 : Cut (present s) (2^405 ||| 2^1750) 0 := pairCut s h eq 405 1750 336009800 (by decide +kernel)
include s h eq in
private theorem c902 : Cut (present s) (2^790 ||| 2^1750) 0 := pairCut s h eq 790 1750 336009800 (by decide +kernel)
include s h eq in
private theorem c903 : Cut (present s) (2^592 ||| 2^1559 ||| 2^1750) 0 := manyCut s h eq {592,1559,1750} {3,4,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c904 : Cut (present s) (2^1571 ||| 2^1750) 0 := pairCut s h eq 1571 1750 373955146 (by decide +kernel)
include s h eq in
private theorem c905 : Cut (present s) (2^1583 ||| 2^1750) 0 := pairCut s h eq 1583 1750 273551438 (by decide +kernel)
include s h eq in
private theorem c906 : Cut (present s) (2^495 ||| 2^1750) 0 := pairCut s h eq 495 1750 67377226 (by decide +kernel)
include s h eq in
private theorem c907 : Cut (present s) (2^808 ||| 2^1750) 0 := pairCut s h eq 808 1750 67377730 (by decide +kernel)
include s h eq in
private theorem c908 : Cut (present s) (2^832 ||| 2^1750) 0 := pairCut s h eq 832 1750 201332810 (by decide +kernel)
include s h eq in
private theorem c909 : Cut (present s) (2^844 ||| 2^1750) 0 := pairCut s h eq 844 1750 507648578 (by decide +kernel)
include s h eq in
private theorem c910 : Cut (present s) (2^856 ||| 2^1750) 0 := pairCut s h eq 856 1750 67377730 (by decide +kernel)
include s h eq in
private theorem c911 : Cut (present s) (2^1601 ||| 2^1750) 0 := pairCut s h eq 1601 1750 167778378 (by decide +kernel)
include s h eq in
private theorem c912 : Cut (present s) (2^1607 ||| 2^1750) 0 := pairCut s h eq 1607 1750 307630678 (by decide +kernel)
include s h eq in
private theorem c913 : Cut (present s) (2^1739 ||| 2^1750) 0 := pairCut s h eq 1739 1750 4325442 (by decide +kernel)
include s h eq in
private theorem c914 : Cut (present s) (2^1745 ||| 2^1750) 0 := pairCut s h eq 1745 1750 37749312 (by decide +kernel)
include s h eq in
private theorem c915 : Cut (present s) (2^1750 ||| 2^1751) 0 := pairCut s h eq 1751 1750 4325442 (by decide +kernel)
include s h eq in
private theorem c916 : Cut (present s) (2^1750 ||| 2^1781) 0 := pairCut s h eq 1781 1750 37749312 (by decide +kernel)
include s h eq in
private theorem c917 : Cut (present s) (2^1750 ||| 2^1793) 0 := pairCut s h eq 1793 1750 37749312 (by decide +kernel)
include s h eq in
private theorem c918 : Cut (present s) (2^628 ||| 2^629) 0 := pairCut s h eq 629 628 271323180 (by decide +kernel)
include s h eq in
private theorem c919 : Cut (present s) (2^628 ||| 2^683) 0 := pairCut s h eq 683 628 340923602 (by decide +kernel)
include s h eq in
private theorem c920 : Cut (present s) (2^628 ||| 2^689) 0 := pairCut s h eq 689 628 75502636 (by decide +kernel)
include s h eq in
private theorem c921 : Cut (present s) (2^628 ||| 2^725) 0 := pairCut s h eq 725 628 9437328 (by decide +kernel)
include s h eq in
private theorem c922 : Cut (present s) (2^628 ||| 2^831) 0 := pairCut s h eq 831 628 469832996 (by decide +kernel)
include s h eq in
private theorem c923 : Cut (present s) (2^628 ||| 2^833) 0 := pairCut s h eq 833 628 469832996 (by decide +kernel)
include s h eq in
private theorem c924 : Cut (present s) (2^628 ||| 2^857) 0 := pairCut s h eq 857 628 75502636 (by decide +kernel)
include s h eq in
private theorem c925 : Cut (present s) (2^628 ||| 2^941) 0 := pairCut s h eq 941 628 470881572 (by decide +kernel)
include s h eq in
private theorem c926 : Cut (present s) (2^628 ||| 2^1013) 0 := pairCut s h eq 1013 628 271323180 (by decide +kernel)
include s h eq in
private theorem c927 : Cut (present s) (2^628 ||| 2^1582) 0 := pairCut s h eq 1582 628 75503116 (by decide +kernel)
include s h eq in
private theorem c928 : Cut (present s) (2^628 ||| 2^1606) 0 := pairCut s h eq 1606 628 68164754 (by decide +kernel)
include s h eq in
private theorem c929 : Cut (present s) (2^447 ||| 2^628) 0 := pairCut s h eq 447 628 9437328 (by decide +kernel)
include s h eq in
private theorem c930 : Cut (present s) (2^459 ||| 2^628) 0 := pairCut s h eq 459 628 9437328 (by decide +kernel)
include s h eq in
private theorem c931 : Cut (present s) (2^495 ||| 2^628) 0 := pairCut s h eq 495 628 142611492 (by decide +kernel)
include s h eq in
private theorem c932 : Cut (present s) (2^628 ||| 2^790) 0 := pairCut s h eq 790 628 469832966 (by decide +kernel)
include s h eq in
private theorem c933 : Cut (present s) (2^628 ||| 2^808) 0 := pairCut s h eq 808 628 469832716 (by decide +kernel)
include s h eq in
private theorem c934 : Cut (present s) (2^628 ||| 2^826) 0 := pairCut s h eq 826 628 271323180 (by decide +kernel)
include s h eq in
private theorem c935 : Cut (present s) (2^628 ||| 2^850) 0 := pairCut s h eq 850 628 340925586 (by decide +kernel)
include s h eq in
private theorem c936 : Cut (present s) (2^628 ||| 2^856) 0 := pairCut s h eq 856 628 75502636 (by decide +kernel)
include s h eq in
private theorem c937 : Cut (present s) (2^628 ||| 2^874) 0 := pairCut s h eq 874 628 469832994 (by decide +kernel)
include s h eq in
private theorem c938 : Cut (present s) (2^628 ||| 2^892) 0 := pairCut s h eq 892 628 469833874 (by decide +kernel)
include s h eq in
private theorem c939 : Cut (present s) (2^628 ||| 2^1595) 0 := pairCut s h eq 1595 628 271323180 (by decide +kernel)
include s h eq in
private theorem c940 : Cut (present s) (2^628 ||| 2^939) 0 := pairCut s h eq 939 628 470881572 (by decide +kernel)
include s h eq in
private theorem c941 : Cut (present s) (2^628 ||| 2^1011) 0 := pairCut s h eq 1011 628 271323180 (by decide +kernel)
include s h eq in
private theorem c942 : Cut (present s) (2^627 ||| 2^628) 0 := pairCut s h eq 627 628 271323180 (by decide +kernel)
include s h eq in
private theorem c943 : Cut (present s) (2^628 ||| 2^639) 0 := pairCut s h eq 639 628 9437328 (by decide +kernel)
include s h eq in
private theorem c944 : Cut (present s) (2^801 ||| 2^803) 0 := pairCut s h eq 801 803 271847476 (by decide +kernel)
include s h eq in
private theorem c945 : Cut (present s) (2^803 ||| 2^939) 0 := pairCut s h eq 939 803 83891252 (by decide +kernel)
include s h eq in
private theorem c946 : Cut (present s) (2^803 ||| 2^1035) 0 := pairCut s h eq 1035 803 340399434 (by decide +kernel)
include s h eq in
private theorem c947 : Cut (present s) (2^491 ||| 2^803 ||| 2^1557) 0 := manyCut s h eq {491,803,1557} {2,3,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c948 : Cut (present s) (2^491 ||| 2^803 ||| 2^1558) 0 := manyCut s h eq {491,803,1558} {2,3,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c949 : Cut (present s) (2^803 ||| 2^1642) 0 := pairCut s h eq 1642 803 469833264 (by decide +kernel)
include s h eq in
private theorem c950 : Cut (present s) (2^417 ||| 2^803) 0 := pairCut s h eq 417 803 271847476 (by decide +kernel)
include s h eq in
private theorem c951 : Cut (present s) (2^459 ||| 2^803) 0 := pairCut s h eq 459 803 469834050 (by decide +kernel)
include s h eq in
private theorem c952 : Cut (present s) (2^507 ||| 2^803) 0 := pairCut s h eq 507 803 469834050 (by decide +kernel)
include s h eq in
private theorem c953 : Cut (present s) (2^585 ||| 2^803) 0 := pairCut s h eq 585 803 271847476 (by decide +kernel)
include s h eq in
private theorem c954 : Cut (present s) (2^603 ||| 2^803) 0 := pairCut s h eq 603 803 271847476 (by decide +kernel)
include s h eq in
private theorem c955 : Cut (present s) (2^491 ||| 2^803 ||| 2^1559) 0 := manyCut s h eq {491,803,1559} {2,3,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c956 : Cut (present s) (2^803 ||| 2^1577) 0 := pairCut s h eq 1577 803 67639618 (by decide +kernel)
include s h eq in
private theorem c957 : Cut (present s) (2^803 ||| 2^1649) 0 := pairCut s h eq 1649 803 469832740 (by decide +kernel)
include s h eq in
private theorem c958 : Cut (present s) (2^803 ||| 2^1655) 0 := pairCut s h eq 1655 803 83891252 (by decide +kernel)
include s h eq in
private theorem c959 : Cut (present s) (2^803 ||| 2^1661) 0 := pairCut s h eq 1661 803 201333058 (by decide +kernel)
include s h eq in
private theorem c960 : Cut (present s) (2^803 ||| 2^1739) 0 := pairCut s h eq 1739 803 271847476 (by decide +kernel)
include s h eq in
private theorem c961 : Cut (present s) (2^491 ||| 2^1745) 0 := pairCut s h eq 1745 491 469833874 (by decide +kernel)
include s h eq in
private theorem c962 : Cut (present s) (2^803 ||| 2^1751) 0 := pairCut s h eq 1751 803 340401474 (by decide +kernel)
include s h eq in
private theorem c963 : Cut (present s) (2^803 ||| 2^1781) 0 := pairCut s h eq 1781 803 469833296 (by decide +kernel)
include s h eq in
private theorem c964 : Cut (present s) (2^491 ||| 2^803 ||| 2^1793) 0 := manyCut s h eq {491,803,1793} {2,4,6} {2} 1 (by decide +kernel)
include s h eq in
private theorem c965 : Cut (present s) (2^803 ||| 2^1829) 0 := pairCut s h eq 1829 803 469833312 (by decide +kernel)
include s h eq in
private theorem c966 : Cut (present s) (2^628 ||| 2^1743) 0 := pairCut s h eq 1743 628 469833874 (by decide +kernel)
include s h eq in
private theorem c967 : Cut (present s) (2^591 ||| 2^628 ||| 2^1667) 0 := manyCut s h eq {591,628,1667} {1,3,5} {2} 1 (by decide +kernel)
include s h eq in
private theorem c968 : Cut (present s) (2^628 ||| 2^843 ||| 2^1599) 0 := manyCut s h eq {628,843,1599} {1,2,3,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c969 : Cut (present s) (2^1599 ||| 2^1606) 0 := pairCut s h eq 1606 1599 34603536 (by decide +kernel)
include s h eq in
private theorem c970 : Cut (present s) (2^628 ||| 2^1744) 0 := pairCut s h eq 1744 628 201332882 (by decide +kernel)
include s h eq in
private theorem c971 : Cut (present s) (2^491 ||| 2^845 ||| 2^1035) 0 := manyCut s h eq {491,845,1035} {3,4,6} {1} 1 (by decide +kernel)
include s h eq in
private theorem c972 : Cut (present s) (2^628 ||| 2^845 ||| 2^1600) 0 := manyCut s h eq {628,845,1600} {1,2,3,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c973 : Cut (present s) (2^628 ||| 2^845 ||| 2^1654) 0 := manyCut s h eq {628,845,1654} {1,2,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c974 : Cut (present s) (2^491 ||| 2^801 ||| 2^1558) 0 := manyCut s h eq {491,801,1558} {2,3,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c975 : Cut (present s) (2^628 ||| 2^1558 ||| 2^1581) 0 := manyCut s h eq {628,1558,1581} {1,2,3} {2} 1 (by decide +kernel)
include s h eq in
private theorem c976 : Cut (present s) (2^628 ||| 2^845 ||| 2^1599) 0 := manyCut s h eq {628,845,1599} {1,2,3,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c977 : Cut (present s) (2^491 ||| 2^802 ||| 2^1558) 0 := manyCut s h eq {491,802,1558} {2,3,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c978 : Cut (present s) (2^628 ||| 2^832 ||| 2^845) 0 := manyCut s h eq {628,832,845} {1,2,3,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c979 : Cut (present s) (2^849 ||| 2^1653) 0 := pairCut s h eq 1653 849 83891748 (by decide +kernel)
include s h eq in
private theorem c980 : Cut (present s) (2^849 ||| 2^1749) 0 := pairCut s h eq 1749 849 340401474 (by decide +kernel)
include s h eq in
private theorem c981 : Cut (present s) (2^801 ||| 2^1037) 0 := pairCut s h eq 801 1037 83892554 (by decide +kernel)
include s h eq in
private theorem c982 : Cut (present s) (2^831 ||| 2^1037) 0 := pairCut s h eq 831 1037 83892298 (by decide +kernel)
include s h eq in
private theorem c983 : Cut (present s) (2^491 ||| 2^843 ||| 2^1037) 0 := manyCut s h eq {491,843,1037} {3,4,6} {1} 1 (by decide +kernel)
include s h eq in
private theorem c984 : Cut (present s) (2^939 ||| 2^1037) 0 := pairCut s h eq 939 1037 293081464 (by decide +kernel)
include s h eq in
private theorem c985 : Cut (present s) (2^1011 ||| 2^1037) 0 := pairCut s h eq 1011 1037 20971840 (by decide +kernel)
include s h eq in
private theorem c986 : Cut (present s) (2^1035 ||| 2^1037) 0 := pairCut s h eq 1035 1037 4718664 (by decide +kernel)
include s h eq in
private theorem c987 : Cut (present s) (2^509 ||| 2^801) 0 := pairCut s h eq 801 509 469833026 (by decide +kernel)
include s h eq in
private theorem c988 : Cut (present s) (2^509 ||| 2^1035) 0 := pairCut s h eq 1035 509 470357314 (by decide +kernel)
include s h eq in
private theorem c989 : Cut (present s) (2^509 ||| 2^803) 0 := pairCut s h eq 803 509 201332034 (by decide +kernel)
include s h eq in
private theorem c990 : Cut (present s) (2^509 ||| 2^851) 0 := pairCut s h eq 851 509 75502674 (by decide +kernel)
include s h eq in
private theorem c991 : Cut (present s) (2^509 ||| 2^857) 0 := pairCut s h eq 857 509 338435212 (by decide +kernel)
include s h eq in
private theorem c992 : Cut (present s) (2^509 ||| 2^1037) 0 := pairCut s h eq 1037 509 201332034 (by decide +kernel)
include s h eq in
private theorem c993 : Cut (present s) (2^509 ||| 2^845 ||| 2^1569) 0 := manyCut s h eq {509,845,1569} {1,2,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c994 : Cut (present s) (2^509 ||| 2^845 ||| 2^1570) 0 := manyCut s h eq {509,845,1570} {1,2,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c995 : Cut (present s) (2^509 ||| 2^1606) 0 := pairCut s h eq 1606 509 75503122 (by decide +kernel)
include s h eq in
private theorem c996 : Cut (present s) (2^509 ||| 2^1642) 0 := pairCut s h eq 1642 509 469833868 (by decide +kernel)
include s h eq in
private theorem c997 : Cut (present s) (2^509 ||| 2^845 ||| 2^1750) 0 := manyCut s h eq {509,845,1750} {1,2,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c998 : Cut (present s) (2^509 ||| 2^874) 0 := pairCut s h eq 874 509 469833868 (by decide +kernel)
include s h eq in
private theorem c999 : Cut (present s) (2^593 ||| 2^628 ||| 2^898) 0 := manyCut s h eq {593,628,898} {1,3,5} {1} 1 (by decide +kernel)
include s h eq in
private theorem c1000 : Cut (present s) (2^803 ||| 2^1653) 0 := pairCut s h eq 1653 803 83891252 (by decide +kernel)
include s h eq in
private theorem c1001 : Cut (present s) (2^855 ||| 2^1750) 0 := pairCut s h eq 855 1750 67377730 (by decide +kernel)
include s h eq in
private theorem c1002 : Cut (present s) (2^939 ||| 2^1750) 0 := pairCut s h eq 939 1750 100668720 (by decide +kernel)
include s h eq in
private theorem c1003 : Cut (present s) (2^593 ||| 2^1557 ||| 2^1750) 0 := manyCut s h eq {593,1557,1750} {3,4,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1004 : Cut (present s) (2^628 ||| 2^845 ||| 2^1035) 0 := manyCut s h eq {628,845,1035} {1,2,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1005 : Cut (present s) (2^628 ||| 2^845 ||| 2^916) 0 := manyCut s h eq {628,845,916} {1,2,3,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c1006 : Cut (present s) (2^593 ||| 2^976) 0 := pairCut s h eq 976 593 271716402 (by decide +kernel)
include s h eq in
private theorem c1007 : Cut (present s) (2^593 ||| 2^988) 0 := pairCut s h eq 988 593 271716402 (by decide +kernel)
include s h eq in
private theorem c1008 : Cut (present s) (2^593 ||| 2^1012) 0 := pairCut s h eq 1012 593 469833868 (by decide +kernel)
include s h eq in
private theorem c1009 : Cut (present s) (2^628 ||| 2^845 ||| 2^1036) 0 := manyCut s h eq {628,845,1036} {1,2,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1010 : Cut (present s) (2^593 ||| 2^1060) 0 := pairCut s h eq 1060 593 469833868 (by decide +kernel)
include s h eq in
private theorem c1011 : Cut (present s) (2^801 ||| 2^802) 0 := pairCut s h eq 801 802 271847476 (by decide +kernel)
include s h eq in
private theorem c1012 : Cut (present s) (2^802 ||| 2^849) 0 := pairCut s h eq 849 802 16908546 (by decide +kernel)
include s h eq in
private theorem c1013 : Cut (present s) (2^802 ||| 2^845 ||| 2^855) 0 := manyCut s h eq {802,845,855} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c1014 : Cut (present s) (2^802 ||| 2^845 ||| 2^891) 0 := manyCut s h eq {802,845,891} {1,2,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c1015 : Cut (present s) (2^849 ||| 2^1024) 0 := pairCut s h eq 849 1024 340923730 (by decide +kernel)
include s h eq in
private theorem c1016 : Cut (present s) (2^855 ||| 2^1024) 0 := pairCut s h eq 855 1024 17039620 (by decide +kernel)
include s h eq in
private theorem c1017 : Cut (present s) (2^1011 ||| 2^1024) 0 := pairCut s h eq 1011 1024 20971840 (by decide +kernel)
include s h eq in
private theorem c1018 : Cut (present s) (2^801 ||| 2^1653) 0 := pairCut s h eq 1653 801 83891252 (by decide +kernel)
include s h eq in
private theorem c1019 : Cut (present s) (2^801 ||| 2^1749) 0 := pairCut s h eq 1749 801 340401474 (by decide +kernel)
include s h eq in
private theorem c1020 : Cut (present s) (2^417 ||| 2^801) 0 := pairCut s h eq 417 801 271847476 (by decide +kernel)
include s h eq in
private theorem c1021 : Cut (present s) (2^447 ||| 2^801) 0 := pairCut s h eq 447 801 469832852 (by decide +kernel)
include s h eq in
private theorem c1022 : Cut (present s) (2^459 ||| 2^801) 0 := pairCut s h eq 459 801 201333058 (by decide +kernel)
include s h eq in
private theorem c1023 : Cut (present s) (2^801 ||| 2^1642) 0 := pairCut s h eq 1642 801 469833264 (by decide +kernel)
include s h eq in
private theorem c1024 : Cut (present s) (2^593 ||| 2^628 ||| 2^845 ||| 2^1024 ||| 2^1641) 0 := manyCut s h eq {593,628,845,1024,1641} {1,5} {2} 1 (by decide +kernel)
include s h eq in
private theorem c1025 : Cut (present s) (2^891 ||| 2^1653) 0 := pairCut s h eq 1653 891 69213476 (by decide +kernel)
include s h eq in
private theorem c1026 : Cut (present s) (2^891 ||| 2^1749) 0 := pairCut s h eq 1749 891 83891778 (by decide +kernel)
include s h eq in
private theorem c1027 : Cut (present s) (2^417 ||| 2^891) 0 := pairCut s h eq 417 891 201333028 (by decide +kernel)
include s h eq in
private theorem c1028 : Cut (present s) (2^447 ||| 2^891) 0 := pairCut s h eq 447 891 469832852 (by decide +kernel)
include s h eq in
private theorem c1029 : Cut (present s) (2^459 ||| 2^891) 0 := pairCut s h eq 459 891 201333028 (by decide +kernel)
include s h eq in
private theorem c1030 : Cut (present s) (2^593 ||| 2^628 ||| 2^845 ||| 2^1024 ||| 2^1642) 0 := manyCut s h eq {593,628,845,1024,1642} {1,5} {2} 1 (by decide +kernel)
include s h eq in
private theorem c1031 : Cut (present s) (2^891 ||| 2^893) 0 := pairCut s h eq 891 893 273813586 (by decide +kernel)
include s h eq in
private theorem c1032 : Cut (present s) (2^417 ||| 2^893) 0 := pairCut s h eq 417 893 469834020 (by decide +kernel)
include s h eq in
private theorem c1033 : Cut (present s) (2^459 ||| 2^893) 0 := pairCut s h eq 459 893 469834020 (by decide +kernel)
include s h eq in
private theorem c1034 : Cut (present s) (2^495 ||| 2^893) 0 := pairCut s h eq 495 893 273813586 (by decide +kernel)
include s h eq in
private theorem c1035 : Cut (present s) (2^507 ||| 2^893) 0 := pairCut s h eq 507 893 273813586 (by decide +kernel)
include s h eq in
private theorem c1036 : Cut (present s) (2^585 ||| 2^628) 0 := pairCut s h eq 585 628 271323180 (by decide +kernel)
include s h eq in
private theorem c1037 : Cut (present s) (2^603 ||| 2^893) 0 := pairCut s h eq 603 893 67639588 (by decide +kernel)
include s h eq in
private theorem c1038 : Cut (present s) (2^593 ||| 2^628 ||| 2^675) 0 := manyCut s h eq {593,628,675} {1,2,3,4,5} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c1039 : Cut (present s) (2^681 ||| 2^893) 0 := pairCut s h eq 681 893 83891282 (by decide +kernel)
include s h eq in
private theorem c1040 : Cut (present s) (2^593 ||| 2^687) 0 := pairCut s h eq 687 593 8650884 (by decide +kernel)
include s h eq in
private theorem c1041 : Cut (present s) (2^593 ||| 2^628 ||| 2^699) 0 := manyCut s h eq {593,628,699} {6} {0} 0 (by decide +kernel)
include s h eq in
private theorem c1042 : Cut (present s) (2^593 ||| 2^723) 0 := pairCut s h eq 723 593 142611506 (by decide +kernel)
include s h eq in
private theorem c1043 : Cut (present s) (2^826 ||| 2^893) 0 := pairCut s h eq 826 893 151000082 (by decide +kernel)
include s h eq in
private theorem c1044 : Cut (present s) (2^593 ||| 2^1653) 0 := pairCut s h eq 1653 593 470095408 (by decide +kernel)
include s h eq in
private theorem c1045 : Cut (present s) (2^489 ||| 2^1582) 0 := pairCut s h eq 1582 489 75502668 (by decide +kernel)
include s h eq in
private theorem c1046 : Cut (present s) (2^489 ||| 2^1642) 0 := pairCut s h eq 1642 489 273420364 (by decide +kernel)
include s h eq in
private theorem c1047 : Cut (present s) (2^489 ||| 2^1750) 0 := pairCut s h eq 1750 489 469964360 (by decide +kernel)
include s h eq in
private theorem c1048 : Cut (present s) (2^893 ||| 2^1558 ||| 2^1605) 0 := manyCut s h eq {893,1558,1605} {1,2,4} {2} 1 (by decide +kernel)
include s h eq in
private theorem c1049 : Cut (present s) (2^850 ||| 2^893) 0 := pairCut s h eq 850 893 151000146 (by decide +kernel)
include s h eq in
private theorem c1050 : Cut (present s) (2^874 ||| 2^893) 0 := pairCut s h eq 874 893 18874656 (by decide +kernel)
include s h eq in
private theorem c1051 : Cut (present s) (2^892 ||| 2^893) 0 := pairCut s h eq 892 893 273813586 (by decide +kernel)
include s h eq in
private theorem c1052 : Cut (present s) (2^893 ||| 2^898) 0 := pairCut s h eq 898 893 18874656 (by decide +kernel)
include s h eq in
private theorem c1053 : Cut (present s) (2^893 ||| 2^916) 0 := pairCut s h eq 916 893 18874656 (by decide +kernel)
include s h eq in
private theorem c1054 : Cut (present s) (2^893 ||| 2^940) 0 := pairCut s h eq 940 893 18874656 (by decide +kernel)
include s h eq in
private theorem c1055 : Cut (present s) (2^513 ||| 2^593 ||| 2^628 ||| 2^1024) 0 := manyCut s h eq {513,593,628,1024} {1,3,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1056 : Cut (present s) (2^843 ||| 2^893 ||| 2^1750) 0 := manyCut s h eq {843,893,1750} {1,2,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1057 : Cut (present s) (2^802 ||| 2^843 ||| 2^893) 0 := manyCut s h eq {802,843,893} {1,2,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c1058 : Cut (present s) (2^628 ||| 2^832 ||| 2^843) 0 := manyCut s h eq {628,832,843} {1,2,3,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c1059 : Cut (present s) (2^628 ||| 2^843 ||| 2^1036) 0 := manyCut s h eq {628,843,1036} {1,2,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1060 : Cut (present s) (2^893 ||| 2^1060) 0 := pairCut s h eq 1060 893 18874656 (by decide +kernel)
include s h eq in
private theorem c1061 : Cut (present s) (2^1035 ||| 2^1653) 0 := pairCut s h eq 1653 1035 83891748 (by decide +kernel)
include s h eq in
private theorem c1062 : Cut (present s) (2^1035 ||| 2^1749) 0 := pairCut s h eq 1749 1035 71310658 (by decide +kernel)
include s h eq in
private theorem c1063 : Cut (present s) (2^802 ||| 2^1037) 0 := pairCut s h eq 802 1037 357177674 (by decide +kernel)
include s h eq in
private theorem c1064 : Cut (present s) (2^832 ||| 2^1037) 0 := pairCut s h eq 832 1037 151001162 (by decide +kernel)
include s h eq in
private theorem c1065 : Cut (present s) (2^628 ||| 2^844 ||| 2^1037) 0 := manyCut s h eq {628,844,1037} {1,2,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1066 : Cut (present s) (2^850 ||| 2^1037) 0 := pairCut s h eq 850 1037 274337882 (by decide +kernel)
include s h eq in
private theorem c1067 : Cut (present s) (2^856 ||| 2^1037) 0 := pairCut s h eq 856 1037 291246428 (by decide +kernel)
include s h eq in
private theorem c1068 : Cut (present s) (2^898 ||| 2^1037) 0 := pairCut s h eq 898 1037 83892554 (by decide +kernel)
include s h eq in
private theorem c1069 : Cut (present s) (2^916 ||| 2^1037) 0 := pairCut s h eq 916 1037 338761802 (by decide +kernel)
include s h eq in
private theorem c1070 : Cut (present s) (2^940 ||| 2^1037) 0 := pairCut s h eq 940 1037 293081464 (by decide +kernel)
include s h eq in
private theorem c1071 : Cut (present s) (2^976 ||| 2^1037) 0 := pairCut s h eq 976 1037 20971840 (by decide +kernel)
include s h eq in
private theorem c1072 : Cut (present s) (2^988 ||| 2^1037) 0 := pairCut s h eq 988 1037 4718664 (by decide +kernel)
include s h eq in
private theorem c1073 : Cut (present s) (2^1012 ||| 2^1037) 0 := pairCut s h eq 1012 1037 20971840 (by decide +kernel)
include s h eq in
private theorem c1074 : Cut (present s) (2^1024 ||| 2^1037) 0 := pairCut s h eq 1024 1037 20971840 (by decide +kernel)
include s h eq in
private theorem c1075 : Cut (present s) (2^1036 ||| 2^1037) 0 := pairCut s h eq 1036 1037 4718664 (by decide +kernel)
include s h eq in
private theorem c1076 : Cut (present s) (2^1037 ||| 2^1060) 0 := pairCut s h eq 1060 1037 20971840 (by decide +kernel)
include s h eq in
private theorem c1077 : Cut (present s) (2^628 ||| 2^677 ||| 2^1581) 0 := manyCut s h eq {628,677,1581} {1,2,3} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1078 : Cut (present s) (2^628 ||| 2^677 ||| 2^803 ||| 2^855) 0 := manyCut s h eq {628,677,803,855} {1,2,3} {1} 1 (by decide +kernel)
include s h eq in
private theorem c1079 : Cut (present s) (2^628 ||| 2^976) 0 := pairCut s h eq 976 628 201332882 (by decide +kernel)
include s h eq in
private theorem c1080 : Cut (present s) (2^628 ||| 2^1012) 0 := pairCut s h eq 1012 628 271323180 (by decide +kernel)
include s h eq in
private theorem c1081 : Cut (present s) (2^628 ||| 2^843 ||| 2^1600) 0 := manyCut s h eq {628,843,1600} {1,2,3,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c1082 : Cut (present s) (2^628 ||| 2^843 ||| 2^1654) 0 := manyCut s h eq {628,843,1654} {1,2,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1083 : Cut (present s) (2^843 ||| 2^1557 ||| 2^1750) 0 := manyCut s h eq {843,1557,1750} {1,2,6} {2} 1 (by decide +kernel)
include s h eq in
private theorem c1084 : Cut (present s) (2^489 ||| 2^677 ||| 2^891) 0 := manyCut s h eq {489,677,891} {1,2,3,4,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c1085 : Cut (present s) (2^495 ||| 2^891) 0 := pairCut s h eq 495 891 273813586 (by decide +kernel)
include s h eq in
private theorem c1086 : Cut (present s) (2^507 ||| 2^891) 0 := pairCut s h eq 507 891 273813586 (by decide +kernel)
include s h eq in
private theorem c1087 : Cut (present s) (2^531 ||| 2^628) 0 := pairCut s h eq 531 628 9437328 (by decide +kernel)
include s h eq in
private theorem c1088 : Cut (present s) (2^585 ||| 2^891) 0 := pairCut s h eq 585 891 469832770 (by decide +kernel)
include s h eq in
private theorem c1089 : Cut (present s) (2^591 ||| 2^628 ||| 2^677) 0 := manyCut s h eq {591,628,677} {1,2,3,4,5} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c1090 : Cut (present s) (2^603 ||| 2^891) 0 := pairCut s h eq 603 891 67639588 (by decide +kernel)
include s h eq in
private theorem c1091 : Cut (present s) (2^627 ||| 2^891) 0 := pairCut s h eq 627 891 469834020 (by decide +kernel)
include s h eq in
private theorem c1092 : Cut (present s) (2^681 ||| 2^891) 0 := pairCut s h eq 681 891 83891282 (by decide +kernel)
include s h eq in
private theorem c1093 : Cut (present s) (2^687 ||| 2^891) 0 := pairCut s h eq 687 891 338435364 (by decide +kernel)
include s h eq in
private theorem c1094 : Cut (present s) (2^628 ||| 2^677 ||| 2^699) 0 := manyCut s h eq {628,677,699} {6} {0} 0 (by decide +kernel)
include s h eq in
private theorem c1095 : Cut (present s) (2^628 ||| 2^723) 0 := pairCut s h eq 723 628 9437328 (by decide +kernel)
include s h eq in
private theorem c1096 : Cut (present s) (2^808 ||| 2^891) 0 := pairCut s h eq 808 891 273813586 (by decide +kernel)
include s h eq in
private theorem c1097 : Cut (present s) (2^826 ||| 2^891) 0 := pairCut s h eq 826 891 151000082 (by decide +kernel)
include s h eq in
private theorem c1098 : Cut (present s) (2^513 ||| 2^628 ||| 2^803 ||| 2^891 ||| 2^1599) 0 := manyCut s h eq {513,628,803,891,1599} {1,3,5} {1} 1 (by decide +kernel)
include s h eq in
private theorem c1099 : Cut (present s) (2^513 ||| 2^628 ||| 2^803 ||| 2^891 ||| 2^1600) 0 := manyCut s h eq {513,628,803,891,1600} {1,3,5} {1} 1 (by decide +kernel)
include s h eq in
private theorem c1100 : Cut (present s) (2^513 ||| 2^628 ||| 2^1654) 0 := manyCut s h eq {513,628,1654} {1,2,3,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1101 : Cut (present s) (2^891 ||| 2^1557 ||| 2^1750) 0 := manyCut s h eq {891,1557,1750} {1,2,6} {2} 1 (by decide +kernel)
include s h eq in
private theorem c1102 : Cut (present s) (2^801 ||| 2^988) 0 := pairCut s h eq 988 801 271847476 (by decide +kernel)
include s h eq in
private theorem c1103 : Cut (present s) (2^845 ||| 2^1557 ||| 2^1750) 0 := manyCut s h eq {845,1557,1750} {1,2,6} {2} 1 (by decide +kernel)
include s h eq in
private theorem c1104 : Cut (present s) (2^677 ||| 2^891 ||| 2^1605) 0 := manyCut s h eq {677,891,1605} {1,2,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1105 : Cut (present s) (2^850 ||| 2^891) 0 := pairCut s h eq 850 891 151000146 (by decide +kernel)
include s h eq in
private theorem c1106 : Cut (present s) (2^874 ||| 2^891) 0 := pairCut s h eq 874 891 18874656 (by decide +kernel)
include s h eq in
private theorem c1107 : Cut (present s) (2^891 ||| 2^892) 0 := pairCut s h eq 892 891 273813586 (by decide +kernel)
include s h eq in
private theorem c1108 : Cut (present s) (2^891 ||| 2^940) 0 := pairCut s h eq 940 891 18874656 (by decide +kernel)
include s h eq in
private theorem c1109 : Cut (present s) (2^628 ||| 2^988) 0 := pairCut s h eq 988 628 71309458 (by decide +kernel)
include s h eq in
private theorem c1110 : Cut (present s) (2^677 ||| 2^891 ||| 2^1642) 0 := manyCut s h eq {677,891,1642} {1,2,3,4,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c1111 : Cut (present s) (2^845 ||| 2^891 ||| 2^1750) 0 := manyCut s h eq {845,891,1750} {1,2,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1112 : Cut (present s) (2^677 ||| 2^893 ||| 2^1605) 0 := manyCut s h eq {677,893,1605} {1,2,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1113 : Cut (present s) (2^677 ||| 2^893 ||| 2^1642) 0 := manyCut s h eq {677,893,1642} {1,2,3,4,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c1114 : Cut (present s) (2^489 ||| 2^677 ||| 2^893) 0 := manyCut s h eq {489,677,893} {1,2,3,4,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c1115 : Cut (present s) (2^628 ||| 2^687) 0 := pairCut s h eq 687 628 142611500 (by decide +kernel)
include s h eq in
private theorem c1116 : Cut (present s) (2^893 ||| 2^1749) 0 := pairCut s h eq 1749 893 83891778 (by decide +kernel)
include s h eq in
private theorem c1117 : Cut (present s) (2^893 ||| 2^1557 ||| 2^1750) 0 := manyCut s h eq {893,1557,1750} {1,2,6} {2} 1 (by decide +kernel)
include s h eq in
private theorem c1118 : Cut (present s) (2^513 ||| 2^628 ||| 2^801 ||| 2^893 ||| 2^1600) 0 := manyCut s h eq {513,628,801,893,1600} {1,3,5} {1} 1 (by decide +kernel)
include s h eq in
private theorem c1119 : Cut (present s) (2^1035 ||| 2^1600) 0 := pairCut s h eq 1035 1600 100668490 (by decide +kernel)
include s h eq in
private theorem c1120 : Cut (present s) (2^701 ||| 2^1035) 0 := pairCut s h eq 1035 701 4718664 (by decide +kernel)
include s h eq in
private theorem c1121 : Cut (present s) (2^701 ||| 2^851) 0 := pairCut s h eq 851 701 75502866 (by decide +kernel)
include s h eq in
private theorem c1122 : Cut (present s) (2^701 ||| 2^857) 0 := pairCut s h eq 857 701 338435212 (by decide +kernel)
include s h eq in
private theorem c1123 : Cut (present s) (2^701 ||| 2^1037) 0 := pairCut s h eq 1037 701 4718664 (by decide +kernel)
include s h eq in
private theorem c1124 : Cut (present s) (2^417 ||| 2^701) 0 := pairCut s h eq 417 701 8913032 (by decide +kernel)
include s h eq in
private theorem c1125 : Cut (present s) (2^459 ||| 2^701) 0 := pairCut s h eq 459 701 8913032 (by decide +kernel)
include s h eq in
private theorem c1126 : Cut (present s) (2^489 ||| 2^701) 0 := pairCut s h eq 489 701 142612556 (by decide +kernel)
include s h eq in
private theorem c1127 : Cut (present s) (2^507 ||| 2^701) 0 := pairCut s h eq 507 701 8913032 (by decide +kernel)
include s h eq in
private theorem c1128 : Cut (present s) (2^513 ||| 2^701) 0 := pairCut s h eq 513 701 8913032 (by decide +kernel)
include s h eq in
private theorem c1129 : Cut (present s) (2^531 ||| 2^701) 0 := pairCut s h eq 531 701 338761804 (by decide +kernel)
include s h eq in
private theorem c1130 : Cut (present s) (2^591 ||| 2^701) 0 := pairCut s h eq 591 701 348920012 (by decide +kernel)
include s h eq in
private theorem c1131 : Cut (present s) (2^603 ||| 2^701) 0 := pairCut s h eq 603 701 4718664 (by decide +kernel)
include s h eq in
private theorem c1132 : Cut (present s) (2^639 ||| 2^701) 0 := pairCut s h eq 639 701 75503820 (by decide +kernel)
include s h eq in
private theorem c1133 : Cut (present s) (2^628 ||| 2^675 ||| 2^701) 0 := manyCut s h eq {628,675,701} {6} {0} 0 (by decide +kernel)
include s h eq in
private theorem c1134 : Cut (present s) (2^681 ||| 2^701) 0 := pairCut s h eq 681 701 283775210 (by decide +kernel)
include s h eq in
private theorem c1135 : Cut (present s) (2^687 ||| 2^701) 0 := pairCut s h eq 687 701 275517548 (by decide +kernel)
include s h eq in
private theorem c1136 : Cut (present s) (2^699 ||| 2^701) 0 := pairCut s h eq 699 701 4718664 (by decide +kernel)
include s h eq in
private theorem c1137 : Cut (present s) (2^701 ||| 2^723) 0 := pairCut s h eq 723 701 284692728 (by decide +kernel)
include s h eq in
private theorem c1138 : Cut (present s) (2^701 ||| 2^1559) 0 := pairCut s h eq 1559 701 482875592 (by decide +kernel)
include s h eq in
private theorem c1139 : Cut (present s) (2^676 ||| 2^677) 0 := pairCut s h eq 677 676 201333761 (by decide +kernel)
include s h eq in
private theorem c1140 : Cut (present s) (2^676 ||| 2^851) 0 := pairCut s h eq 851 676 75502866 (by decide +kernel)
include s h eq in
private theorem c1141 : Cut (present s) (2^676 ||| 2^857) 0 := pairCut s h eq 857 676 75502860 (by decide +kernel)
include s h eq in
private theorem c1142 : Cut (present s) (2^676 ||| 2^1582) 0 := pairCut s h eq 1582 676 75503116 (by decide +kernel)
include s h eq in
private theorem c1143 : Cut (present s) (2^676 ||| 2^1606) 0 := pairCut s h eq 1606 676 75503122 (by decide +kernel)
include s h eq in
private theorem c1144 : Cut (present s) (2^676 ||| 2^790) 0 := pairCut s h eq 790 676 469832966 (by decide +kernel)
include s h eq in
private theorem c1145 : Cut (present s) (2^676 ||| 2^808) 0 := pairCut s h eq 808 676 469832716 (by decide +kernel)
include s h eq in
private theorem c1146 : Cut (present s) (2^676 ||| 2^826) 0 := pairCut s h eq 826 676 469832722 (by decide +kernel)
include s h eq in
private theorem c1147 : Cut (present s) (2^676 ||| 2^725 ||| 2^803) 0 := manyCut s h eq {676,725,803} {4,5,6} {0} 1 (by decide +kernel)
include s h eq in
private theorem c1148 : Cut (present s) (2^491 ||| 2^676 ||| 2^855) 0 := manyCut s h eq {491,676,855} {2,3,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1149 : Cut (present s) (2^491 ||| 2^676 ||| 2^856) 0 := manyCut s h eq {491,676,856} {2,3,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1150 : Cut (present s) (2^491 ||| 2^1829) 0 := pairCut s h eq 1829 491 201332882 (by decide +kernel)
include s h eq in
private theorem c1151 : Cut (present s) (2^531 ||| 2^1599) 0 := pairCut s h eq 531 1599 273289290 (by decide +kernel)
include s h eq in
private theorem c1152 : Cut (present s) (2^585 ||| 2^1599) 0 := pairCut s h eq 585 1599 469832770 (by decide +kernel)
include s h eq in
private theorem c1153 : Cut (present s) (2^603 ||| 2^1599) 0 := pairCut s h eq 603 1599 469832776 (by decide +kernel)
include s h eq in
private theorem c1154 : Cut (present s) (2^627 ||| 2^843 ||| 2^1599) 0 := manyCut s h eq {627,843,1599} {1,2,3,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c1155 : Cut (present s) (2^639 ||| 2^803 ||| 2^1667) 0 := manyCut s h eq {639,803,1667} {2,4,6} {0} 1 (by decide +kernel)
include s h eq in
private theorem c1156 : Cut (present s) (2^675 ||| 2^676) 0 := pairCut s h eq 675 676 201333761 (by decide +kernel)
include s h eq in
private theorem c1157 : Cut (present s) (2^491 ||| 2^676 ||| 2^687) 0 := manyCut s h eq {491,676,687} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c1158 : Cut (present s) (2^723 ||| 2^1599) 0 := pairCut s h eq 723 1599 68165168 (by decide +kernel)
include s h eq in
private theorem c1159 : Cut (present s) (2^676 ||| 2^1011 ||| 2^1743) 0 := manyCut s h eq {676,1011,1743} {1,2,3,4,5} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c1160 : Cut (present s) (2^1582 ||| 2^1743) 0 := pairCut s h eq 1582 1743 340530764 (by decide +kernel)
include s h eq in
private theorem c1161 : Cut (present s) (2^627 ||| 2^676 ||| 2^1743) 0 := manyCut s h eq {627,676,1743} {1,2,3,4,5} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c1162 : Cut (present s) (2^676 ||| 2^1558 ||| 2^1581) 0 := manyCut s h eq {676,1558,1581} {1,2,3} {2} 1 (by decide +kernel)
include s h eq in
private theorem c1163 : Cut (present s) (2^629 ||| 2^676 ||| 2^803 ||| 2^855) 0 := manyCut s h eq {629,676,803,855} {1,2,3} {1} 1 (by decide +kernel)
include s h eq in
private theorem c1164 : Cut (present s) (2^629 ||| 2^676 ||| 2^1581) 0 := manyCut s h eq {629,676,1581} {1,2,3} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1165 : Cut (present s) (2^447 ||| 2^629) 0 := pairCut s h eq 447 629 9437328 (by decide +kernel)
include s h eq in
private theorem c1166 : Cut (present s) (2^629 ||| 2^1595) 0 := pairCut s h eq 1595 629 271323180 (by decide +kernel)
include s h eq in
private theorem c1167 : Cut (present s) (2^629 ||| 2^976) 0 := pairCut s h eq 976 629 469833874 (by decide +kernel)
include s h eq in
private theorem c1168 : Cut (present s) (2^629 ||| 2^988) 0 := pairCut s h eq 988 629 71309458 (by decide +kernel)
include s h eq in
private theorem c1169 : Cut (present s) (2^629 ||| 2^1012) 0 := pairCut s h eq 1012 629 271323180 (by decide +kernel)
include s h eq in
private theorem c1170 : Cut (present s) (2^629 ||| 2^843 ||| 2^1654) 0 := manyCut s h eq {629,843,1654} {1,2,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1171 : Cut (present s) (2^489 ||| 2^676 ||| 2^891) 0 := manyCut s h eq {489,676,891} {1,2,3,4,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c1172 : Cut (present s) (2^531 ||| 2^629) 0 := pairCut s h eq 531 629 9437328 (by decide +kernel)
include s h eq in
private theorem c1173 : Cut (present s) (2^591 ||| 2^629 ||| 2^676) 0 := manyCut s h eq {591,629,676} {1,2,3,4,5} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c1174 : Cut (present s) (2^629 ||| 2^639) 0 := pairCut s h eq 639 629 9437328 (by decide +kernel)
include s h eq in
private theorem c1175 : Cut (present s) (2^629 ||| 2^676 ||| 2^699) 0 := manyCut s h eq {629,676,699} {6} {0} 0 (by decide +kernel)
include s h eq in
private theorem c1176 : Cut (present s) (2^629 ||| 2^723) 0 := pairCut s h eq 723 629 9437328 (by decide +kernel)
include s h eq in
private theorem c1177 : Cut (present s) (2^513 ||| 2^629 ||| 2^803 ||| 2^891 ||| 2^1599) 0 := manyCut s h eq {513,629,803,891,1599} {1,3,5} {1} 1 (by decide +kernel)
include s h eq in
private theorem c1178 : Cut (present s) (2^513 ||| 2^629 ||| 2^803 ||| 2^891 ||| 2^1600) 0 := manyCut s h eq {513,629,803,891,1600} {1,3,5} {1} 1 (by decide +kernel)
include s h eq in
private theorem c1179 : Cut (present s) (2^513 ||| 2^629 ||| 2^1654) 0 := manyCut s h eq {513,629,1654} {1,2,3,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1180 : Cut (present s) (2^676 ||| 2^701 ||| 2^831) 0 := manyCut s h eq {676,701,831} {3,5,6} {0} 1 (by decide +kernel)
include s h eq in
private theorem c1181 : Cut (present s) (2^676 ||| 2^701 ||| 2^891) 0 := manyCut s h eq {676,701,891} {1,2,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1182 : Cut (present s) (2^676 ||| 2^701 ||| 2^1557) 0 := manyCut s h eq {676,701,1557} {3,5,6} {0} 1 (by decide +kernel)
include s h eq in
private theorem c1183 : Cut (present s) (2^676 ||| 2^701 ||| 2^1599) 0 := manyCut s h eq {676,701,1599} {3,5,6} {0} 1 (by decide +kernel)
include s h eq in
private theorem c1184 : Cut (present s) (2^701 ||| 2^1653) 0 := pairCut s h eq 1653 701 69212360 (by decide +kernel)
include s h eq in
private theorem c1185 : Cut (present s) (2^676 ||| 2^701 ||| 2^1558) 0 := manyCut s h eq {676,701,1558} {3,5,6} {0} 1 (by decide +kernel)
include s h eq in
private theorem c1186 : Cut (present s) (2^676 ||| 2^701 ||| 2^1600) 0 := manyCut s h eq {676,701,1600} {3,5,6} {0} 1 (by decide +kernel)
include s h eq in
private theorem c1187 : Cut (present s) (2^701 ||| 2^1606) 0 := pairCut s h eq 1606 701 75503122 (by decide +kernel)
include s h eq in
private theorem c1188 : Cut (present s) (2^701 ||| 2^826) 0 := pairCut s h eq 826 701 275517548 (by decide +kernel)
include s h eq in
private theorem c1189 : Cut (present s) (2^701 ||| 2^1739) 0 := pairCut s h eq 1739 701 71309452 (by decide +kernel)
include s h eq in
private theorem c1190 : Cut (present s) (2^627 ||| 2^676 ||| 2^701) 0 := manyCut s h eq {627,676,701} {6} {0} 0 (by decide +kernel)
include s h eq in
private theorem c1191 : Cut (present s) (2^701 ||| 2^916) 0 := pairCut s h eq 916 701 69212236 (by decide +kernel)
include s h eq in
private theorem c1192 : Cut (present s) (2^447 ||| 2^701 ||| 2^1557) 0 := manyCut s h eq {447,701,1557} {3,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1193 : Cut (present s) (2^855 ||| 2^1582) 0 := pairCut s h eq 1582 855 786444 (by decide +kernel)
include s h eq in
private theorem c1194 : Cut (present s) (2^855 ||| 2^940) 0 := pairCut s h eq 940 855 272371772 (by decide +kernel)
include s h eq in
private theorem c1195 : Cut (present s) (2^701 ||| 2^988) 0 := pairCut s h eq 988 701 4718664 (by decide +kernel)
include s h eq in
private theorem c1196 : Cut (present s) (2^855 ||| 2^1036) 0 := pairCut s h eq 1036 855 291246428 (by decide +kernel)
include s h eq in
private theorem c1197 : Cut (present s) (2^701 ||| 2^1060) 0 := pairCut s h eq 1060 701 341907596 (by decide +kernel)
include s h eq in
private theorem c1198 : Cut (present s) (2^676 ||| 2^701 ||| 2^833) 0 := manyCut s h eq {676,701,833} {3,5,6} {0} 1 (by decide +kernel)
include s h eq in
private theorem c1199 : Cut (present s) (2^676 ||| 2^1558 ||| 2^1605) 0 := manyCut s h eq {676,1558,1605} {1,2,4} {2} 1 (by decide +kernel)
include s h eq in
private theorem c1200 : Cut (present s) (2^509 ||| 2^676 ||| 2^833 ||| 2^849) 0 := manyCut s h eq {509,676,833,849} {1,2,4} {1} 1 (by decide +kernel)
include s h eq in
private theorem c1201 : Cut (present s) (2^417 ||| 2^509) 0 := pairCut s h eq 417 509 8913032 (by decide +kernel)
include s h eq in
private theorem c1202 : Cut (present s) (2^489 ||| 2^509 ||| 2^676) 0 := manyCut s h eq {489,509,676} {1,2,3,4,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c1203 : Cut (present s) (2^507 ||| 2^509) 0 := pairCut s h eq 507 509 273813586 (by decide +kernel)
include s h eq in
private theorem c1204 : Cut (present s) (2^509 ||| 2^513) 0 := pairCut s h eq 513 509 8913032 (by decide +kernel)
include s h eq in
private theorem c1205 : Cut (present s) (2^509 ||| 2^585) 0 := pairCut s h eq 585 509 142611522 (by decide +kernel)
include s h eq in
private theorem c1206 : Cut (present s) (2^509 ||| 2^1577) 0 := pairCut s h eq 1577 509 273813586 (by decide +kernel)
include s h eq in
private theorem c1207 : Cut (present s) (2^509 ||| 2^1595) 0 := pairCut s h eq 1595 509 469832722 (by decide +kernel)
include s h eq in
private theorem c1208 : Cut (present s) (2^509 ||| 2^1643) 0 := pairCut s h eq 1643 509 201332876 (by decide +kernel)
include s h eq in
private theorem c1209 : Cut (present s) (2^509 ||| 2^676 ||| 2^1605) 0 := manyCut s h eq {509,676,1605} {1,2,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1210 : Cut (present s) (2^591 ||| 2^676 ||| 2^1011) 0 := manyCut s h eq {591,676,1011} {1,2,3,4,5} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c1211 : Cut (present s) (2^509 ||| 2^699) 0 := pairCut s h eq 699 509 8913032 (by decide +kernel)
include s h eq in
private theorem c1212 : Cut (present s) (2^509 ||| 2^676 ||| 2^723) 0 := manyCut s h eq {509,676,723} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c1213 : Cut (present s) (2^509 ||| 2^639 ||| 2^833 ||| 2^1011 ||| 2^1569) 0 := manyCut s h eq {509,639,833,1011,1569} {2,4,6} {1} 1 (by decide +kernel)
include s h eq in
private theorem c1214 : Cut (present s) (2^509 ||| 2^639 ||| 2^833 ||| 2^1011 ||| 2^1570) 0 := manyCut s h eq {509,639,833,1011,1570} {2,4,6} {1} 1 (by decide +kernel)
include s h eq in
private theorem c1215 : Cut (present s) (2^509 ||| 2^639 ||| 2^1750) 0 := manyCut s h eq {509,639,1750} {1,2,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1216 : Cut (present s) (2^593 ||| 2^676 ||| 2^849) 0 := manyCut s h eq {593,676,849} {1,3,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1217 : Cut (present s) (2^593 ||| 2^1739) 0 := pairCut s h eq 1739 593 71309452 (by decide +kernel)
include s h eq in
private theorem c1218 : Cut (present s) (2^593 ||| 2^1829) 0 := pairCut s h eq 1829 593 201332876 (by decide +kernel)
include s h eq in
private theorem c1219 : Cut (present s) (2^507 ||| 2^843 ||| 2^1569) 0 := manyCut s h eq {507,843,1569} {1,2,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c1220 : Cut (present s) (2^513 ||| 2^833 ||| 2^1793) 0 := manyCut s h eq {513,833,1793} {1,3,5} {0} 1 (by decide +kernel)
include s h eq in
private theorem c1221 : Cut (present s) (2^531 ||| 2^1569) 0 := pairCut s h eq 531 1569 469832752 (by decide +kernel)
include s h eq in
private theorem c1222 : Cut (present s) (2^603 ||| 2^1569) 0 := pairCut s h eq 603 1569 271847476 (by decide +kernel)
include s h eq in
private theorem c1223 : Cut (present s) (2^593 ||| 2^676 ||| 2^681) 0 := manyCut s h eq {593,676,681} {6} {0} 0 (by decide +kernel)
include s h eq in
private theorem c1224 : Cut (present s) (2^699 ||| 2^1569) 0 := pairCut s h eq 699 1569 67640904 (by decide +kernel)
include s h eq in
private theorem c1225 : Cut (present s) (2^676 ||| 2^891 ||| 2^1641) 0 := manyCut s h eq {676,891,1641} {1,2,3,4,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c1226 : Cut (present s) (2^507 ||| 2^676 ||| 2^1641) 0 := manyCut s h eq {507,676,1641} {1,2,3,4,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c1227 : Cut (present s) (2^676 ||| 2^725 ||| 2^801) 0 := manyCut s h eq {676,725,801} {4,5,6} {0} 1 (by decide +kernel)
include s h eq in
private theorem c1228 : Cut (present s) (2^676 ||| 2^725 ||| 2^1011) 0 := manyCut s h eq {676,725,1011} {1,2,3} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1229 : Cut (present s) (2^676 ||| 2^725 ||| 2^1557) 0 := manyCut s h eq {676,725,1557} {4,5,6} {0} 1 (by decide +kernel)
include s h eq in
private theorem c1230 : Cut (present s) (2^676 ||| 2^725 ||| 2^1569) 0 := manyCut s h eq {676,725,1569} {4,5,6} {0} 1 (by decide +kernel)
include s h eq in
private theorem c1231 : Cut (present s) (2^676 ||| 2^725 ||| 2^1558) 0 := manyCut s h eq {676,725,1558} {4,5,6} {0} 1 (by decide +kernel)
include s h eq in
private theorem c1232 : Cut (present s) (2^676 ||| 2^725 ||| 2^1570) 0 := manyCut s h eq {676,725,1570} {4,5,6} {0} 1 (by decide +kernel)
include s h eq in
private theorem c1233 : Cut (present s) (2^507 ||| 2^676 ||| 2^725) 0 := manyCut s h eq {507,676,725} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c1234 : Cut (present s) (2^417 ||| 2^725 ||| 2^1557) 0 := manyCut s h eq {417,725,1557} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1235 : Cut (present s) (2^849 ||| 2^1606) 0 := pairCut s h eq 1606 849 1179666 (by decide +kernel)
include s h eq in
private theorem c1236 : Cut (present s) (2^676 ||| 2^844 ||| 2^849) 0 := manyCut s h eq {676,844,849} {1,3,4} {1} 1 (by decide +kernel)
include s h eq in
private theorem c1237 : Cut (present s) (2^849 ||| 2^850) 0 := pairCut s h eq 850 849 1179666 (by decide +kernel)
include s h eq in
private theorem c1238 : Cut (present s) (2^849 ||| 2^856) 0 := pairCut s h eq 856 849 287183134 (by decide +kernel)
include s h eq in
private theorem c1239 : Cut (present s) (2^849 ||| 2^874) 0 := pairCut s h eq 874 849 16908546 (by decide +kernel)
include s h eq in
private theorem c1240 : Cut (present s) (2^849 ||| 2^892) 0 := pairCut s h eq 892 849 151001170 (by decide +kernel)
include s h eq in
private theorem c1241 : Cut (present s) (2^725 ||| 2^916) 0 := pairCut s h eq 916 725 3145776 (by decide +kernel)
include s h eq in
private theorem c1242 : Cut (present s) (2^849 ||| 2^940) 0 := pairCut s h eq 940 849 289018170 (by decide +kernel)
include s h eq in
private theorem c1243 : Cut (present s) (2^833 ||| 2^976) 0 := pairCut s h eq 976 833 17039620 (by decide +kernel)
include s h eq in
private theorem c1244 : Cut (present s) (2^725 ||| 2^988) 0 := pairCut s h eq 988 725 71309362 (by decide +kernel)
include s h eq in
private theorem c1245 : Cut (present s) (2^849 ||| 2^1012) 0 := pairCut s h eq 1012 849 357701970 (by decide +kernel)
include s h eq in
private theorem c1246 : Cut (present s) (2^849 ||| 2^1036) 0 := pairCut s h eq 1036 849 274337882 (by decide +kernel)
include s h eq in
private theorem c1247 : Cut (present s) (2^725 ||| 2^1060) 0 := pairCut s h eq 1060 725 341907602 (by decide +kernel)
include s h eq in
private theorem c1248 : Cut (present s) (2^676 ||| 2^845 ||| 2^849) 0 := manyCut s h eq {676,845,849} {1,3,4} {1} 1 (by decide +kernel)
include s h eq in
private theorem c1249 : Cut (present s) (2^676 ||| 2^845 ||| 2^855) 0 := manyCut s h eq {676,845,855} {2,3,4} {1} 1 (by decide +kernel)
include s h eq in
private theorem c1250 : Cut (present s) (2^491 ||| 2^801 ||| 2^1557) 0 := manyCut s h eq {491,801,1557} {2,3,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c1251 : Cut (present s) (2^495 ||| 2^801) 0 := pairCut s h eq 495 801 469832740 (by decide +kernel)
include s h eq in
private theorem c1252 : Cut (present s) (2^507 ||| 2^801) 0 := pairCut s h eq 507 801 201333058 (by decide +kernel)
include s h eq in
private theorem c1253 : Cut (present s) (2^585 ||| 2^801) 0 := pairCut s h eq 585 801 271847476 (by decide +kernel)
include s h eq in
private theorem c1254 : Cut (present s) (2^491 ||| 2^801 ||| 2^1559) 0 := manyCut s h eq {491,801,1559} {2,3,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c1255 : Cut (present s) (2^801 ||| 2^1577) 0 := pairCut s h eq 1577 801 67639618 (by decide +kernel)
include s h eq in
private theorem c1256 : Cut (present s) (2^801 ||| 2^1655) 0 := pairCut s h eq 1655 801 83891252 (by decide +kernel)
include s h eq in
private theorem c1257 : Cut (present s) (2^801 ||| 2^1661) 0 := pairCut s h eq 1661 801 469834050 (by decide +kernel)
include s h eq in
private theorem c1258 : Cut (present s) (2^1581 ||| 2^1582) 0 := pairCut s h eq 1582 1581 786444 (by decide +kernel)
include s h eq in
private theorem c1259 : Cut (present s) (2^1581 ||| 2^1606) 0 := pairCut s h eq 1606 1581 303960606 (by decide +kernel)
include s h eq in
private theorem c1260 : Cut (present s) (2^1581 ||| 2^1642) 0 := pairCut s h eq 1642 1581 100669516 (by decide +kernel)
include s h eq in
private theorem c1261 : Cut (present s) (2^1581 ||| 2^1744) 0 := pairCut s h eq 1744 1581 100670028 (by decide +kernel)
include s h eq in
private theorem c1262 : Cut (present s) (2^1606 ||| 2^1743) 0 := pairCut s h eq 1606 1743 100668466 (by decide +kernel)
include s h eq in
private theorem c1263 : Cut (present s) (2^801 ||| 2^845 ||| 2^1654 ||| 2^1743) 0 := manyCut s h eq {801,845,1654,1743} {2,5,6} {2} 1 (by decide +kernel)
include s h eq in
private theorem c1264 : Cut (present s) (2^1743 ||| 2^1744) 0 := pairCut s h eq 1744 1743 271716402 (by decide +kernel)
include s h eq in
private theorem c1265 : Cut (present s) (2^676 ||| 2^1012 ||| 2^1743) 0 := manyCut s h eq {676,1012,1743} {1,2,3,4,5} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c1266 : Cut (present s) (2^491 ||| 2^639 ||| 2^801 ||| 2^1600 ||| 2^1743) 0 := manyCut s h eq {491,639,801,1600,1743} {2,4,6} {2} 1 (by decide +kernel)
include s h eq in
private theorem c1267 : Cut (present s) (2^681 ||| 2^801) 0 := pairCut s h eq 681 801 67247426 (by decide +kernel)
include s h eq in
private theorem c1268 : Cut (present s) (2^603 ||| 2^831) 0 := pairCut s h eq 603 831 469832776 (by decide +kernel)
include s h eq in
private theorem c1269 : Cut (present s) (2^627 ||| 2^831) 0 := pairCut s h eq 627 831 201333028 (by decide +kernel)
include s h eq in
private theorem c1270 : Cut (present s) (2^1582 ||| 2^1605) 0 := pairCut s h eq 1582 1605 303960606 (by decide +kernel)
include s h eq in
private theorem c1271 : Cut (present s) (2^1605 ||| 2^1606) 0 := pairCut s h eq 1606 1605 1179666 (by decide +kernel)
include s h eq in
private theorem c1272 : Cut (present s) (2^1605 ||| 2^1642) 0 := pairCut s h eq 1642 1605 100670002 (by decide +kernel)
include s h eq in
private theorem c1273 : Cut (present s) (2^1605 ||| 2^1744) 0 := pairCut s h eq 1744 1605 100669490 (by decide +kernel)
include s h eq in
private theorem c1274 : Cut (present s) (2^676 ||| 2^1011 ||| 2^1581) 0 := manyCut s h eq {676,1011,1581} {1,2,3} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1275 : Cut (present s) (2^676 ||| 2^1011 ||| 2^1744) 0 := manyCut s h eq {676,1011,1744} {1,2,3,4,5} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c1276 : Cut (present s) (2^593 ||| 2^845 ||| 2^939) 0 := manyCut s h eq {593,845,939} {3,4,5} {1} 1 (by decide +kernel)
include s h eq in
private theorem c1277 : Cut (present s) (2^593 ||| 2^831 ||| 2^1557) 0 := manyCut s h eq {593,831,1557} {1,3,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c1278 : Cut (present s) (2^593 ||| 2^831 ||| 2^1559) 0 := manyCut s h eq {593,831,1559} {1,3,4,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c1279 : Cut (present s) (2^831 ||| 2^1595) 0 := pairCut s h eq 1595 831 68163876 (by decide +kernel)
include s h eq in
private theorem c1280 : Cut (present s) (2^1582 ||| 2^1641) 0 := pairCut s h eq 1582 1641 100668492 (by decide +kernel)
include s h eq in
private theorem c1281 : Cut (present s) (2^1606 ||| 2^1641) 0 := pairCut s h eq 1606 1641 338826802 (by decide +kernel)
include s h eq in
private theorem c1282 : Cut (present s) (2^1641 ||| 2^1642) 0 := pairCut s h eq 1642 1641 273420364 (by decide +kernel)
include s h eq in
private theorem c1283 : Cut (present s) (2^831 ||| 2^845 ||| 2^1641 ||| 2^1750) 0 := manyCut s h eq {831,845,1641,1750} {1,5,6} {2} 1 (by decide +kernel)
include s h eq in
private theorem c1284 : Cut (present s) (2^513 ||| 2^593 ||| 2^831 ||| 2^1570 ||| 2^1641) 0 := manyCut s h eq {513,593,831,1570,1641} {1,3,5} {2} 1 (by decide +kernel)
include s h eq in
private theorem c1285 : Cut (present s) (2^585 ||| 2^1570) 0 := pairCut s h eq 585 1570 271847476 (by decide +kernel)
include s h eq in
private theorem c1286 : Cut (present s) (2^603 ||| 2^1570) 0 := pairCut s h eq 603 1570 271847476 (by decide +kernel)
include s h eq in
private theorem c1287 : Cut (present s) (2^687 ||| 2^831) 0 := pairCut s h eq 687 831 67378468 (by decide +kernel)
include s h eq in
private theorem c1288 : Cut (present s) (2^676 ||| 2^891 ||| 2^1605) 0 := manyCut s h eq {676,891,1605} {1,2,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1289 : Cut (present s) (2^676 ||| 2^891 ||| 2^1642) 0 := manyCut s h eq {676,891,1642} {1,2,3,4,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c1290 : Cut (present s) (2^676 ||| 2^725 ||| 2^1581) 0 := manyCut s h eq {676,725,1581} {1,2,3} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1291 : Cut (present s) (2^676 ||| 2^701 ||| 2^893) 0 := manyCut s h eq {676,701,893} {1,2,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1292 : Cut (present s) (2^676 ||| 2^893 ||| 2^1605) 0 := manyCut s h eq {676,893,1605} {1,2,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1293 : Cut (present s) (2^676 ||| 2^893 ||| 2^1641) 0 := manyCut s h eq {676,893,1641} {1,2,3,4,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c1294 : Cut (present s) (2^676 ||| 2^893 ||| 2^1642) 0 := manyCut s h eq {676,893,1642} {1,2,3,4,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c1295 : Cut (present s) (2^585 ||| 2^593 ||| 2^676) 0 := manyCut s h eq {585,593,676} {1,2,3,4,5} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c1296 : Cut (present s) (2^593 ||| 2^676 ||| 2^699) 0 := manyCut s h eq {593,676,699} {6} {0} 0 (by decide +kernel)
include s h eq in
private theorem c1297 : Cut (present s) (2^509 ||| 2^843 ||| 2^941) 0 := manyCut s h eq {509,843,941} {1,2,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1298 : Cut (present s) (2^941 ||| 2^1581) 0 := pairCut s h eq 1581 941 67639600 (by decide +kernel)
include s h eq in
private theorem c1299 : Cut (present s) (2^941 ||| 2^1582) 0 := pairCut s h eq 1582 941 67639600 (by decide +kernel)
include s h eq in
private theorem c1300 : Cut (present s) (2^843 ||| 2^941 ||| 2^1012) 0 := manyCut s h eq {843,941,1012} {4} {1} 0 (by decide +kernel)
include s h eq in
private theorem c1301 : Cut (present s) (2^976 ||| 2^1599) 0 := pairCut s h eq 1599 976 469833264 (by decide +kernel)
include s h eq in
private theorem c1302 : Cut (present s) (2^976 ||| 2^1570) 0 := pairCut s h eq 1570 976 469834052 (by decide +kernel)
include s h eq in
private theorem c1303 : Cut (present s) (2^976 ||| 2^1600) 0 := pairCut s h eq 1600 976 201332272 (by decide +kernel)
include s h eq in
private theorem c1304 : Cut (present s) (2^976 ||| 2^1642) 0 := pairCut s h eq 1642 976 469833264 (by decide +kernel)
include s h eq in
private theorem c1305 : Cut (present s) (2^976 ||| 2^1654) 0 := pairCut s h eq 1654 976 201332272 (by decide +kernel)
include s h eq in
private theorem c1306 : Cut (present s) (2^976 ||| 2^1744) 0 := pairCut s h eq 1744 976 271716402 (by decide +kernel)
include s h eq in
private theorem c1307 : Cut (present s) (2^843 ||| 2^941 ||| 2^1750) 0 := manyCut s h eq {843,941,1750} {1,2,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1308 : Cut (present s) (2^844 ||| 2^941 ||| 2^1011) 0 := manyCut s h eq {844,941,1011} {4} {1} 0 (by decide +kernel)
include s h eq in
private theorem c1309 : Cut (present s) (2^976 ||| 2^1011) 0 := pairCut s h eq 976 1011 20971840 (by decide +kernel)
include s h eq in
private theorem c1310 : Cut (present s) (2^988 ||| 2^1011) 0 := pairCut s h eq 988 1011 20971840 (by decide +kernel)
include s h eq in
private theorem c1311 : Cut (present s) (2^1011 ||| 2^1012) 0 := pairCut s h eq 1012 1011 271323180 (by decide +kernel)
include s h eq in
private theorem c1312 : Cut (present s) (2^1011 ||| 2^1036) 0 := pairCut s h eq 1036 1011 20971840 (by decide +kernel)
include s h eq in
private theorem c1313 : Cut (present s) (2^1011 ||| 2^1060) 0 := pairCut s h eq 1060 1011 20971840 (by decide +kernel)
include s h eq in
private theorem c1314 : Cut (present s) (2^676 ||| 2^725 ||| 2^1013) 0 := manyCut s h eq {676,725,1013} {1,2,3} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1315 : Cut (present s) (2^676 ||| 2^1013 ||| 2^1581) 0 := manyCut s h eq {676,1013,1581} {1,2,3} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1316 : Cut (present s) (2^676 ||| 2^1013 ||| 2^1743) 0 := manyCut s h eq {676,1013,1743} {1,2,3,4,5} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c1317 : Cut (present s) (2^676 ||| 2^1013 ||| 2^1744) 0 := manyCut s h eq {676,1013,1744} {1,2,3,4,5} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c1318 : Cut (present s) (2^629 ||| 2^843 ||| 2^1037) 0 := manyCut s h eq {629,843,1037} {1,2,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1319 : Cut (present s) (2^843 ||| 2^892 ||| 2^1037) 0 := manyCut s h eq {843,892,1037} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c1320 : Cut (present s) (2^874 ||| 2^1569) 0 := pairCut s h eq 1569 874 469833288 (by decide +kernel)
include s h eq in
private theorem c1321 : Cut (present s) (2^874 ||| 2^1642) 0 := pairCut s h eq 1642 874 273420364 (by decide +kernel)
include s h eq in
private theorem c1322 : Cut (present s) (2^843 ||| 2^1037 ||| 2^1654) 0 := manyCut s h eq {843,1037,1654} {1,2,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1323 : Cut (present s) (2^874 ||| 2^1744) 0 := pairCut s h eq 1744 874 469833288 (by decide +kernel)
include s h eq in
private theorem c1324 : Cut (present s) (2^874 ||| 2^1750) 0 := pairCut s h eq 1750 874 201332296 (by decide +kernel)
include s h eq in
private theorem c1325 : Cut (present s) (2^844 ||| 2^891 ||| 2^1037) 0 := manyCut s h eq {844,891,1037} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c1326 : Cut (present s) (2^891 ||| 2^1060) 0 := pairCut s h eq 1060 891 18874656 (by decide +kernel)
include s h eq in
private theorem c1327 : Cut (present s) (2^491 ||| 2^682) 0 := pairCut s h eq 491 682 8519810 (by decide +kernel)
include s h eq in
private theorem c1328 : Cut (present s) (2^509 ||| 2^682) 0 := pairCut s h eq 509 682 75503698 (by decide +kernel)
include s h eq in
private theorem c1329 : Cut (present s) (2^629 ||| 2^682) 0 := pairCut s h eq 629 682 75503826 (by decide +kernel)
include s h eq in
private theorem c1330 : Cut (present s) (2^682 ||| 2^683) 0 := pairCut s h eq 683 682 4325442 (by decide +kernel)
include s h eq in
private theorem c1331 : Cut (present s) (2^682 ||| 2^689) 0 := pairCut s h eq 689 682 283513062 (by decide +kernel)
include s h eq in
private theorem c1332 : Cut (present s) (2^682 ||| 2^701) 0 := pairCut s h eq 701 682 283775210 (by decide +kernel)
include s h eq in
private theorem c1333 : Cut (present s) (2^682 ||| 2^725) 0 := pairCut s h eq 725 682 275910770 (by decide +kernel)
include s h eq in
private theorem c1334 : Cut (present s) (2^405 ||| 2^682) 0 := pairCut s h eq 405 682 8519810 (by decide +kernel)
include s h eq in
private theorem c1335 : Cut (present s) (2^417 ||| 2^682) 0 := pairCut s h eq 417 682 8519810 (by decide +kernel)
include s h eq in
private theorem c1336 : Cut (present s) (2^682 ||| 2^939) 0 := pairCut s h eq 939 682 69212354 (by decide +kernel)
include s h eq in
private theorem c1337 : Cut (present s) (2^682 ||| 2^941) 0 := pairCut s h eq 941 682 69212354 (by decide +kernel)
include s h eq in
private theorem c1338 : Cut (present s) (2^682 ||| 2^1581) 0 := pairCut s h eq 1581 682 134354444 (by decide +kernel)
include s h eq in
private theorem c1339 : Cut (present s) (2^682 ||| 2^1749) 0 := pairCut s h eq 1749 682 4325442 (by decide +kernel)
include s h eq in
private theorem c1340 : Cut (present s) (2^682 ||| 2^1582) 0 := pairCut s h eq 1582 682 75503116 (by decide +kernel)
include s h eq in
private theorem c1341 : Cut (present s) (2^682 ||| 2^1750) 0 := pairCut s h eq 1750 682 4325442 (by decide +kernel)
include s h eq in
private theorem c1342 : Cut (present s) (2^489 ||| 2^682) 0 := pairCut s h eq 489 682 8519810 (by decide +kernel)
include s h eq in
private theorem c1343 : Cut (present s) (2^507 ||| 2^682) 0 := pairCut s h eq 507 682 142612562 (by decide +kernel)
include s h eq in
private theorem c1344 : Cut (present s) (2^513 ||| 2^682) 0 := pairCut s h eq 513 682 8519810 (by decide +kernel)
include s h eq in
private theorem c1345 : Cut (present s) (2^585 ||| 2^682) 0 := pairCut s h eq 585 682 4325442 (by decide +kernel)
include s h eq in
private theorem c1346 : Cut (present s) (2^627 ||| 2^682) 0 := pairCut s h eq 627 682 349313234 (by decide +kernel)
include s h eq in
private theorem c1347 : Cut (present s) (2^593 ||| 2^675 ||| 2^682) 0 := manyCut s h eq {593,675,682} {6} {0} 0 (by decide +kernel)
include s h eq in
private theorem c1348 : Cut (present s) (2^681 ||| 2^682) 0 := pairCut s h eq 681 682 4325442 (by decide +kernel)
include s h eq in
private theorem c1349 : Cut (present s) (2^682 ||| 2^699) 0 := pairCut s h eq 699 682 283775210 (by decide +kernel)
include s h eq in
private theorem c1350 : Cut (present s) (2^459 ||| 2^849) 0 := pairCut s h eq 849 459 345642306 (by decide +kernel)
include s h eq in
private theorem c1351 : Cut (present s) (2^459 ||| 2^855) 0 := pairCut s h eq 855 459 345773348 (by decide +kernel)
include s h eq in
private theorem c1352 : Cut (present s) (2^459 ||| 2^1035) 0 := pairCut s h eq 1035 459 404297026 (by decide +kernel)
include s h eq in
private theorem c1353 : Cut (present s) (2^677 ||| 2^682 ||| 2^831) 0 := manyCut s h eq {677,682,831} {1,5,6} {0} 1 (by decide +kernel)
include s h eq in
private theorem c1354 : Cut (present s) (2^677 ||| 2^682 ||| 2^843) 0 := manyCut s h eq {677,682,843} {1,5,6} {0} 1 (by decide +kernel)
include s h eq in
private theorem c1355 : Cut (present s) (2^677 ||| 2^682 ||| 2^855) 0 := manyCut s h eq {677,682,855} {2,3,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1356 : Cut (present s) (2^677 ||| 2^682 ||| 2^833) 0 := manyCut s h eq {677,682,833} {1,5,6} {0} 1 (by decide +kernel)
include s h eq in
private theorem c1357 : Cut (present s) (2^677 ||| 2^682 ||| 2^845) 0 := manyCut s h eq {677,682,845} {1,5,6} {0} 1 (by decide +kernel)
include s h eq in
private theorem c1358 : Cut (present s) (2^677 ||| 2^682 ||| 2^1599) 0 := manyCut s h eq {677,682,1599} {1,5,6} {0} 1 (by decide +kernel)
include s h eq in
private theorem c1359 : Cut (present s) (2^677 ||| 2^682 ||| 2^1641) 0 := manyCut s h eq {677,682,1641} {2,3,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1360 : Cut (present s) (2^677 ||| 2^682 ||| 2^1642) 0 := manyCut s h eq {677,682,1642} {2,3,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1361 : Cut (present s) (2^682 ||| 2^1744) 0 := pairCut s h eq 1744 682 201332882 (by decide +kernel)
include s h eq in
private theorem c1362 : Cut (present s) (2^495 ||| 2^682) 0 := pairCut s h eq 495 682 337975378 (by decide +kernel)
include s h eq in
private theorem c1363 : Cut (present s) (2^531 ||| 2^677 ||| 2^682) 0 := manyCut s h eq {531,677,682} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c1364 : Cut (present s) (2^591 ||| 2^677 ||| 2^682) 0 := manyCut s h eq {591,677,682} {6} {0} 0 (by decide +kernel)
include s h eq in
private theorem c1365 : Cut (present s) (2^603 ||| 2^677 ||| 2^682) 0 := manyCut s h eq {603,677,682} {6} {0} 0 (by decide +kernel)
include s h eq in
private theorem c1366 : Cut (present s) (2^639 ||| 2^682) 0 := pairCut s h eq 639 682 75503826 (by decide +kernel)
include s h eq in
private theorem c1367 : Cut (present s) (2^682 ||| 2^687) 0 := pairCut s h eq 687 682 283513062 (by decide +kernel)
include s h eq in
private theorem c1368 : Cut (present s) (2^682 ||| 2^723) 0 := pairCut s h eq 723 682 275910770 (by decide +kernel)
include s h eq in
private theorem c1369 : Cut (present s) (2^447 ||| 2^849) 0 := pairCut s h eq 849 447 201332034 (by decide +kernel)
include s h eq in
private theorem c1370 : Cut (present s) (2^447 ||| 2^682 ||| 2^855) 0 := manyCut s h eq {447,682,855} {1,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1371 : Cut (present s) (2^509 ||| 2^688) 0 := pairCut s h eq 509 688 75503788 (by decide +kernel)
include s h eq in
private theorem c1372 : Cut (present s) (2^593 ||| 2^688) 0 := pairCut s h eq 593 688 8650884 (by decide +kernel)
include s h eq in
private theorem c1373 : Cut (present s) (2^629 ||| 2^688) 0 := pairCut s h eq 629 688 75503660 (by decide +kernel)
include s h eq in
private theorem c1374 : Cut (present s) (2^683 ||| 2^688) 0 := pairCut s h eq 683 688 283513062 (by decide +kernel)
include s h eq in
private theorem c1375 : Cut (present s) (2^688 ||| 2^689) 0 := pairCut s h eq 689 688 2359332 (by decide +kernel)
include s h eq in
private theorem c1376 : Cut (present s) (2^688 ||| 2^701) 0 := pairCut s h eq 701 688 275517548 (by decide +kernel)
include s h eq in
private theorem c1377 : Cut (present s) (2^688 ||| 2^725) 0 := pairCut s h eq 725 688 284430580 (by decide +kernel)
include s h eq in
private theorem c1378 : Cut (present s) (2^405 ||| 2^688) 0 := pairCut s h eq 405 688 8650884 (by decide +kernel)
include s h eq in
private theorem c1379 : Cut (present s) (2^447 ||| 2^688) 0 := pairCut s h eq 447 688 8650884 (by decide +kernel)
include s h eq in
private theorem c1380 : Cut (present s) (2^688 ||| 2^1037) 0 := pairCut s h eq 1037 688 71309476 (by decide +kernel)
include s h eq in
private theorem c1381 : Cut (present s) (2^688 ||| 2^1605) 0 := pairCut s h eq 1605 688 134485522 (by decide +kernel)
include s h eq in
private theorem c1382 : Cut (present s) (2^688 ||| 2^1606) 0 := pairCut s h eq 1606 688 75503122 (by decide +kernel)
include s h eq in
private theorem c1383 : Cut (present s) (2^688 ||| 2^1654) 0 := pairCut s h eq 1654 688 2359332 (by decide +kernel)
include s h eq in
private theorem c1384 : Cut (present s) (2^495 ||| 2^688) 0 := pairCut s h eq 495 688 2359332 (by decide +kernel)
include s h eq in
private theorem c1385 : Cut (present s) (2^507 ||| 2^688) 0 := pairCut s h eq 507 688 346822828 (by decide +kernel)
include s h eq in
private theorem c1386 : Cut (present s) (2^591 ||| 2^688) 0 := pairCut s h eq 591 688 8650884 (by decide +kernel)
include s h eq in
private theorem c1387 : Cut (present s) (2^627 ||| 2^688) 0 := pairCut s h eq 627 688 142612524 (by decide +kernel)
include s h eq in
private theorem c1388 : Cut (present s) (2^639 ||| 2^688) 0 := pairCut s h eq 639 688 8650884 (by decide +kernel)
include s h eq in
private theorem c1389 : Cut (present s) (2^491 ||| 2^675 ||| 2^688) 0 := manyCut s h eq {491,675,688} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c1390 : Cut (present s) (2^687 ||| 2^688) 0 := pairCut s h eq 687 688 2359332 (by decide +kernel)
include s h eq in
private theorem c1391 : Cut (present s) (2^688 ||| 2^723) 0 := pairCut s h eq 723 688 284430580 (by decide +kernel)
include s h eq in
private theorem c1392 : Cut (present s) (2^677 ||| 2^688 ||| 2^801) 0 := manyCut s h eq {677,688,801} {2,5,6} {0} 1 (by decide +kernel)
include s h eq in
private theorem c1393 : Cut (present s) (2^677 ||| 2^688 ||| 2^843) 0 := manyCut s h eq {677,688,843} {2,5,6} {0} 1 (by decide +kernel)
include s h eq in
private theorem c1394 : Cut (present s) (2^677 ||| 2^688 ||| 2^849) 0 := manyCut s h eq {677,688,849} {1,3,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1395 : Cut (present s) (2^677 ||| 2^688 ||| 2^803) 0 := manyCut s h eq {677,688,803} {2,5,6} {0} 1 (by decide +kernel)
include s h eq in
private theorem c1396 : Cut (present s) (2^677 ||| 2^688 ||| 2^845) 0 := manyCut s h eq {677,688,845} {2,5,6} {0} 1 (by decide +kernel)
include s h eq in
private theorem c1397 : Cut (present s) (2^677 ||| 2^688 ||| 2^1569) 0 := manyCut s h eq {677,688,1569} {2,5,6} {0} 1 (by decide +kernel)
include s h eq in
private theorem c1398 : Cut (present s) (2^688 ||| 2^1641) 0 := pairCut s h eq 1641 688 471931020 (by decide +kernel)
include s h eq in
private theorem c1399 : Cut (present s) (2^677 ||| 2^688 ||| 2^1743) 0 := manyCut s h eq {677,688,1743} {1,3,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1400 : Cut (present s) (2^677 ||| 2^688 ||| 2^1570) 0 := manyCut s h eq {677,688,1570} {2,5,6} {0} 1 (by decide +kernel)
include s h eq in
private theorem c1401 : Cut (present s) (2^688 ||| 2^1642) 0 := pairCut s h eq 1642 688 201332876 (by decide +kernel)
include s h eq in
private theorem c1402 : Cut (present s) (2^677 ||| 2^688 ||| 2^1744) 0 := manyCut s h eq {677,688,1744} {1,3,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1403 : Cut (present s) (2^489 ||| 2^677 ||| 2^688) 0 := manyCut s h eq {489,677,688} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c1404 : Cut (present s) (2^513 ||| 2^688) 0 := pairCut s h eq 513 688 75503788 (by decide +kernel)
include s h eq in
private theorem c1405 : Cut (present s) (2^531 ||| 2^677 ||| 2^688) 0 := manyCut s h eq {531,677,688} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c1406 : Cut (present s) (2^585 ||| 2^688) 0 := pairCut s h eq 585 688 339941420 (by decide +kernel)
include s h eq in
private theorem c1407 : Cut (present s) (2^603 ||| 2^677 ||| 2^688) 0 := manyCut s h eq {603,677,688} {6} {0} 0 (by decide +kernel)
include s h eq in
private theorem c1408 : Cut (present s) (2^681 ||| 2^688) 0 := pairCut s h eq 681 688 283513062 (by decide +kernel)
include s h eq in
private theorem c1409 : Cut (present s) (2^688 ||| 2^699) 0 := pairCut s h eq 699 688 275517548 (by decide +kernel)
include s h eq in
private theorem c1410 : Cut (present s) (2^417 ||| 2^688 ||| 2^849) 0 := manyCut s h eq {417,688,849} {2,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1411 : Cut (present s) (2^417 ||| 2^855) 0 := pairCut s h eq 855 417 201332004 (by decide +kernel)
include s h eq in
private theorem c1412 : Cut (present s) (2^509 ||| 2^700) 0 := pairCut s h eq 509 700 8913032 (by decide +kernel)
include s h eq in
private theorem c1413 : Cut (present s) (2^700 ||| 2^701) 0 := pairCut s h eq 701 700 4718664 (by decide +kernel)
include s h eq in
private theorem c1414 : Cut (present s) (2^700 ||| 2^725) 0 := pairCut s h eq 725 700 284692728 (by decide +kernel)
include s h eq in
private theorem c1415 : Cut (present s) (2^700 ||| 2^1557) 0 := pairCut s h eq 1557 700 167778504 (by decide +kernel)
include s h eq in
private theorem c1416 : Cut (present s) (2^700 ||| 2^1558) 0 := pairCut s h eq 1558 700 167778504 (by decide +kernel)
include s h eq in
private theorem c1417 : Cut (present s) (2^700 ||| 2^1570) 0 := pairCut s h eq 1570 700 340336200 (by decide +kernel)
include s h eq in
private theorem c1418 : Cut (present s) (2^700 ||| 2^1582) 0 := pairCut s h eq 1582 700 67640460 (by decide +kernel)
include s h eq in
private theorem c1419 : Cut (present s) (2^700 ||| 2^1600) 0 := pairCut s h eq 1600 700 167778504 (by decide +kernel)
include s h eq in
private theorem c1420 : Cut (present s) (2^700 ||| 2^1606) 0 := pairCut s h eq 1606 700 75503122 (by decide +kernel)
include s h eq in
private theorem c1421 : Cut (present s) (2^700 ||| 2^1642) 0 := pairCut s h eq 1642 700 167778380 (by decide +kernel)
include s h eq in
private theorem c1422 : Cut (present s) (2^700 ||| 2^1654) 0 := pairCut s h eq 1654 700 69212360 (by decide +kernel)
include s h eq in
private theorem c1423 : Cut (present s) (2^700 ||| 2^1744) 0 := pairCut s h eq 1744 700 340336200 (by decide +kernel)
include s h eq in
private theorem c1424 : Cut (present s) (2^700 ||| 2^1750) 0 := pairCut s h eq 1750 700 71310920 (by decide +kernel)
include s h eq in
private theorem c1425 : Cut (present s) (2^629 ||| 2^724) 0 := pairCut s h eq 629 724 9437328 (by decide +kernel)
include s h eq in
private theorem c1426 : Cut (present s) (2^701 ||| 2^724) 0 := pairCut s h eq 701 724 284692728 (by decide +kernel)
include s h eq in
private theorem c1427 : Cut (present s) (2^724 ||| 2^1557) 0 := pairCut s h eq 1557 724 167778480 (by decide +kernel)
include s h eq in
private theorem c1428 : Cut (present s) (2^724 ||| 2^1569) 0 := pairCut s h eq 1569 724 167778480 (by decide +kernel)
include s h eq in
private theorem c1429 : Cut (present s) (2^724 ||| 2^1581) 0 := pairCut s h eq 1581 724 167777804 (by decide +kernel)
include s h eq in
private theorem c1430 : Cut (present s) (2^724 ||| 2^1558) 0 := pairCut s h eq 1558 724 167778480 (by decide +kernel)
include s h eq in
private theorem c1431 : Cut (present s) (2^724 ||| 2^1570) 0 := pairCut s h eq 1570 724 167778480 (by decide +kernel)
include s h eq in
private theorem c1432 : Cut (present s) (2^724 ||| 2^1582) 0 := pairCut s h eq 1582 724 75503116 (by decide +kernel)
include s h eq in
private theorem c1433 : Cut (present s) (2^724 ||| 2^1600) 0 := pairCut s h eq 1600 724 338763312 (by decide +kernel)
include s h eq in
private theorem c1434 : Cut (present s) (2^724 ||| 2^1606) 0 := pairCut s h eq 1606 724 68164754 (by decide +kernel)
include s h eq in
private theorem c1435 : Cut (present s) (2^724 ||| 2^1642) 0 := pairCut s h eq 1642 724 338763312 (by decide +kernel)
include s h eq in
private theorem c1436 : Cut (present s) (2^724 ||| 2^1654) 0 := pairCut s h eq 1654 724 69213744 (by decide +kernel)
include s h eq in
private theorem c1437 : Cut (present s) (2^724 ||| 2^1744) 0 := pairCut s h eq 1744 724 167778354 (by decide +kernel)
include s h eq in
private theorem c1438 : Cut (present s) (2^724 ||| 2^1750) 0 := pairCut s h eq 1750 724 71309488 (by decide +kernel)
include s h eq in
private theorem c1439 : Cut (present s) (2^1037 ||| 2^1557) (2^1011 ||| 2^891 ||| 2^831 ||| 2^801) := propagate (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 1035 (c383 s h eq) (add 939 (c381 s h eq) (add 855 (c278 s h eq) (add 849 (c807 s h eq) (add 843 (c868 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1440 : Cut (present s) (2^677 ||| 2^1557 ||| 2^1642 ||| 2^1829) (2^893) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 688 (c1401 s h eq) (add 801 (c1023 s h eq) (add 508 (c471 s h eq) (add 724 (c1427 s h eq) (add 700 (c1415 s h eq) (add 1035 (c383 s h eq) (add 939 (c381 s h eq) (add 803 (c965 s h eq) (add 592 (c798 s h eq) (add 833 (c653 s h eq) (add 490 (c238 s h eq) (add 851 (c689 s h eq) (add 857 (c690 s h eq) (add 676 (c1139 s h eq) (add 891 (c1110 s h eq) (add 682 (c1360 s h eq) (add 628 (c1 s h) (add 831 (c922 s h eq) (add 941 (c925 s h eq) (add 1013 (c926 s h eq) (add 1011 (c941 s h eq) (add 1037 (c1439 s h eq) (add 845 (c5 s h) (add 843 (c266 s h eq) (add 849 (c715 s h eq) (add 855 (c716 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1441 : Cut (present s) (2^683 ||| 2^1829) (2^893) := propagate (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 803 (c965 s h eq) (add 833 (c653 s h eq) (add 845 (c340 s h eq) (add 1013 (c358 s h eq) (add 851 (c889 s h eq) (add 857 (c890 s h eq) (add 941 (c891 s h eq) (add 1037 (c892 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1442 : Cut (present s) (2^725 ||| 2^1557 ||| 2^1829) 0 := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 516 (c16 s h eq) (add 519 (c17 s h eq) (add 648 (c39 s h eq) (add 1419 (c114 s h eq) (add 651 (c40 s h eq) (add 534 (c20 s h eq) (add 537 (c21 s h eq) (add 540 (c22 s h eq) (add 543 (c23 s h eq) (add 678 (c41 s h eq) (add 423 (c9 s h eq) (add 552 (c24 s h eq) (add 1323 (c113 s h eq) (add 555 (c25 s h eq) (add 684 (c44 s h eq) (add 696 (c47 s h eq) (add 441 (c10 s h eq) (add 702 (c50 s h eq) (add 705 (c51 s h eq) (add 708 (c52 s h eq) (add 711 (c53 s h eq) (add 720 (c54 s h eq) (add 594 (c28 s h eq) (add 2133 (c170 s h eq) (add 597 (c29 s h eq) (add 726 (c57 s h eq) (add 729 (c58 s h eq) (add 732 (c59 s h eq) (add 606 (c32 s h eq) (add 735 (c60 s h eq) (add 609 (c33 s h eq) (add 612 (c34 s h eq) (add 615 (c35 s h eq) (add 498 (c13 s h eq) (add 2037 (c169 s h eq) (add 501 (c14 s h eq) (add 630 (c36 s h eq) (add 633 (c37 s h eq) (add 636 (c38 s h eq) (add 510 (c15 s h eq) (add 724 (c1427 s h eq) (add 700 (c1415 s h eq) (add 603 (c388 s h eq) (add 531 (c387 s h eq) (add 459 (c386 s h eq) (add 405 (c385 s h eq) (add 592 (c798 s h eq) (add 490 (c238 s h eq) (add 447 (c744 s h eq) (add 489 (c746 s h eq) (add 513 (c747 s h eq) (add 591 (c749 s h eq) (add 627 (c751 s h eq) (add 639 (c752 s h eq) (add 681 (c754 s h eq) (add 687 (c755 s h eq) (add 699 (c756 s h eq) (add 723 (c757 s h eq) (add 628 (c921 s h eq) (add 676 (c1229 s h eq) (add 417 (c1234 s h eq) (add 682 (c1333 s h eq) (add 688 (c1377 s h eq) (add 508 (c1 s h) (add 495 (c473 s h eq) (add 507 (c474 s h eq) (add 585 (c476 s h eq) (add 675 (c753 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1443 : Cut (present s) (2^508 ||| 2^1829) (2^1035 ||| 2^1013 ||| 2^1011 ||| 2^939 ||| 2^893 ||| 2^857 ||| 2^851 ||| 2^849 ||| 2^845 ||| 2^843) := propagate (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 803 (c965 s h eq) (add 833 (c653 s h eq) (add 801 (c464 s h eq) (add 891 (c465 s h eq) (add 1037 (c490 s h eq) (add 941 (c5 s h) (add 855 (c276 s h eq) (add 831 (c574 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1444 : Cut (present s) (2^677 ||| 2^682 ||| 2^1557 ||| 2^1829) (2^1013 ||| 2^1011 ||| 2^893 ||| 2^845 ||| 2^591 ||| 2^585) := propagate (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 516 (c16 s h eq) (add 519 (c17 s h eq) (add 648 (c39 s h eq) (add 1419 (c114 s h eq) (add 651 (c40 s h eq) (add 534 (c20 s h eq) (add 537 (c21 s h eq) (add 540 (c22 s h eq) (add 543 (c23 s h eq) (add 678 (c41 s h eq) (add 423 (c9 s h eq) (add 552 (c24 s h eq) (add 1323 (c113 s h eq) (add 555 (c25 s h eq) (add 684 (c44 s h eq) (add 696 (c47 s h eq) (add 441 (c10 s h eq) (add 702 (c50 s h eq) (add 705 (c51 s h eq) (add 708 (c52 s h eq) (add 711 (c53 s h eq) (add 720 (c54 s h eq) (add 594 (c28 s h eq) (add 2133 (c170 s h eq) (add 597 (c29 s h eq) (add 726 (c57 s h eq) (add 729 (c58 s h eq) (add 732 (c59 s h eq) (add 606 (c32 s h eq) (add 735 (c60 s h eq) (add 609 (c33 s h eq) (add 612 (c34 s h eq) (add 615 (c35 s h eq) (add 498 (c13 s h eq) (add 2037 (c169 s h eq) (add 501 (c14 s h eq) (add 630 (c36 s h eq) (add 633 (c37 s h eq) (add 636 (c38 s h eq) (add 510 (c15 s h eq) (add 857 (c690 s h eq) (add 851 (c689 s h eq) (add 675 (c419 s h eq) (add 603 (c388 s h eq) (add 531 (c387 s h eq) (add 459 (c386 s h eq) (add 405 (c385 s h eq) (add 803 (c965 s h eq) (add 833 (c653 s h eq) (add 417 (c1335 s h eq) (add 941 (c1337 s h eq) (add 489 (c1342 s h eq) (add 507 (c1343 s h eq) (add 513 (c1344 s h eq) (add 627 (c1346 s h eq) (add 681 (c1348 s h eq) (add 699 (c1349 s h eq) (add 831 (c1353 s h eq) (add 495 (c1362 s h eq) (add 639 (c1366 s h eq) (add 687 (c1367 s h eq) (add 723 (c1368 s h eq) (add 1037 (c5 s h) (add 447 (c0 s h) (add 801 (c981 s h eq) (add 891 (c1439 s h eq) (add 0 (c1028 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1445 : Cut (present s) (2^628 ||| 2^1037) 0 := propagate (add 901 (c77 s h eq) (add 904 (c78 s h eq) (add 1033 (c103 s h eq) (add 1039 (c105 s h eq) (add 1042 (c106 s h eq) (add 1045 (c107 s h eq) (add 919 (c81 s h eq) (add 1048 (c108 s h eq) (add 922 (c82 s h eq) (add 925 (c83 s h eq) (add 928 (c84 s h eq) (add 937 (c86 s h eq) (add 811 (c63 s h eq) (add 2350 (c173 s h eq) (add 814 (c64 s h eq) (add 943 (c88 s h eq) (add 946 (c89 s h eq) (add 949 (c90 s h eq) (add 952 (c91 s h eq) (add 1081 (c109 s h eq) (add 1468 (c115 s h eq) (add 1084 (c110 s h eq) (add 835 (c67 s h eq) (add 2374 (c174 s h eq) (add 838 (c68 s h eq) (add 970 (c92 s h eq) (add 847 (c70 s h eq) (add 1105 (c111 s h eq) (add 1492 (c116 s h eq) (add 1108 (c112 s h eq) (add 853 (c73 s h eq) (add 991 (c95 s h eq) (add 994 (c96 s h eq) (add 997 (c97 s h eq) (add 1000 (c98 s h eq) (add 880 (c75 s h eq) (add 1021 (c101 s h eq) (add 1015 (c99 s h eq) (add 1018 (c100 s h eq) (add 895 (c76 s h eq) (add 988 (c1109 s h eq) (add 1012 (c1080 s h eq) (add 976 (c1079 s h eq) (add 892 (c938 s h eq) (add 874 (c937 s h eq) (add 856 (c936 s h eq) (add 850 (c935 s h eq) (add 826 (c934 s h eq) (add 808 (c933 s h eq) (add 790 (c932 s h eq) (add 802 (c1063 s h eq) (add 832 (c1064 s h eq) (add 898 (c1068 s h eq) (add 916 (c1069 s h eq) (add 940 (c1070 s h eq) (add 1024 (c1074 s h eq) (add 1036 (c1075 s h eq) (add 1060 (c1076 s h eq) (add 844 (c1065 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1446 : Cut (present s) (2^677 ||| 2^1557 ||| 2^1642 ||| 2^1829) 0 := propagate (add 893 (c1113 s h eq) (add 0 (c1440 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1447 : Cut (present s) (2^898 ||| 2^1557) (2^1011 ||| 2^855 ||| 2^849 ||| 2^843 ||| 2^831) := propagate (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 1035 (c383 s h eq) (add 939 (c381 s h eq) (add 801 (c544 s h eq) (add 891 (c547 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1448 : Cut (present s) (2^508 ||| 2^677 ||| 2^1570 ||| 2^1829) (2^1035 ||| 2^1011 ||| 2^939 ||| 2^849 ||| 2^845 ||| 2^603 ||| 2^531 ||| 2^459 ||| 2^405) := propagate (add 1032 (c102 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 516 (c16 s h eq) (add 519 (c17 s h eq) (add 648 (c39 s h eq) (add 1419 (c114 s h eq) (add 651 (c40 s h eq) (add 534 (c20 s h eq) (add 537 (c21 s h eq) (add 540 (c22 s h eq) (add 543 (c23 s h eq) (add 678 (c41 s h eq) (add 423 (c9 s h eq) (add 552 (c24 s h eq) (add 1323 (c113 s h eq) (add 555 (c25 s h eq) (add 684 (c44 s h eq) (add 696 (c47 s h eq) (add 441 (c10 s h eq) (add 702 (c50 s h eq) (add 705 (c51 s h eq) (add 708 (c52 s h eq) (add 711 (c53 s h eq) (add 720 (c54 s h eq) (add 594 (c28 s h eq) (add 2133 (c170 s h eq) (add 597 (c29 s h eq) (add 726 (c57 s h eq) (add 729 (c58 s h eq) (add 732 (c59 s h eq) (add 606 (c32 s h eq) (add 735 (c60 s h eq) (add 609 (c33 s h eq) (add 612 (c34 s h eq) (add 615 (c35 s h eq) (add 498 (c13 s h eq) (add 2037 (c169 s h eq) (add 501 (c14 s h eq) (add 630 (c36 s h eq) (add 633 (c37 s h eq) (add 636 (c38 s h eq) (add 510 (c15 s h eq) (add 843 (c702 s h eq) (add 681 (c727 s h eq) (add 723 (c710 s h eq) (add 699 (c709 s h eq) (add 513 (c475 s h eq) (add 507 (c474 s h eq) (add 495 (c473 s h eq) (add 585 (c1285 s h eq) (add 489 (c849 s h eq) (add 417 (c848 s h eq) (add 893 (c844 s h eq) (add 891 (c736 s h eq) (add 855 (c735 s h eq) (add 801 (c733 s h eq) (add 857 (c690 s h eq) (add 851 (c689 s h eq) (add 675 (c419 s h eq) (add 831 (c3 s h) (add 1013 (c1443 s h eq) (add 447 (c553 s h eq) (add 639 (c734 s h eq) (add 627 (c1269 s h eq) (add 687 (c1287 s h eq) (add 591 (c726 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1449 : Cut (present s) (2^677 ||| 2^849 ||| 2^1829) (2^1037 ||| 2^893 ||| 2^845) := propagate (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 857 (c690 s h eq) (add 851 (c689 s h eq) (add 803 (c965 s h eq) (add 833 (c653 s h eq) (add 941 (c576 s h eq) (add 1013 (c594 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1450 : Cut (present s) (2^508 ||| 2^677 ||| 2^1570 ||| 2^1829) (2^1035 ||| 2^939 ||| 2^845 ||| 2^603 ||| 2^531 ||| 2^459 ||| 2^405) := propagate (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 901 (c77 s h eq) (add 904 (c78 s h eq) (add 1033 (c103 s h eq) (add 1039 (c105 s h eq) (add 1042 (c106 s h eq) (add 1045 (c107 s h eq) (add 919 (c81 s h eq) (add 1048 (c108 s h eq) (add 922 (c82 s h eq) (add 925 (c83 s h eq) (add 928 (c84 s h eq) (add 937 (c86 s h eq) (add 811 (c63 s h eq) (add 2350 (c173 s h eq) (add 814 (c64 s h eq) (add 943 (c88 s h eq) (add 946 (c89 s h eq) (add 949 (c90 s h eq) (add 952 (c91 s h eq) (add 1081 (c109 s h eq) (add 1468 (c115 s h eq) (add 1084 (c110 s h eq) (add 835 (c67 s h eq) (add 2374 (c174 s h eq) (add 838 (c68 s h eq) (add 970 (c92 s h eq) (add 847 (c70 s h eq) (add 1105 (c111 s h eq) (add 1492 (c116 s h eq) (add 1108 (c112 s h eq) (add 853 (c73 s h eq) (add 991 (c95 s h eq) (add 994 (c96 s h eq) (add 997 (c97 s h eq) (add 1000 (c98 s h eq) (add 880 (c75 s h eq) (add 1021 (c101 s h eq) (add 1015 (c99 s h eq) (add 1018 (c100 s h eq) (add 895 (c76 s h eq) (add 976 (c1302 s h eq) (add 874 (c854 s h eq) (add 832 (c853 s h eq) (add 826 (c852 s h eq) (add 802 (c851 s h eq) (add 790 (c850 s h eq) (add 893 (c844 s h eq) (add 857 (c690 s h eq) (add 851 (c689 s h eq) (add 803 (c965 s h eq) (add 833 (c653 s h eq) (add 808 (c478 s h eq) (add 850 (c480 s h eq) (add 856 (c481 s h eq) (add 892 (c483 s h eq) (add 916 (c484 s h eq) (add 1037 (c490 s h eq) (add 1012 (c538 s h eq) (add 849 (c1449 s h eq) (add 1011 (c1448 s h eq) (add 1013 (c595 s h eq) (add 1024 (c1017 s h eq) (add 988 (c1310 s h eq) (add 1036 (c1312 s h eq) (add 1060 (c1313 s h eq) (add 941 (c5 s h) (add 898 (c587 s h eq) (add 940 (c589 s h eq) (add 844 (c582 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1451 : Cut (present s) (2^677 ||| 2^1557 ||| 2^1570 ||| 2^1829) (2^845 ||| 2^628) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 516 (c16 s h eq) (add 519 (c17 s h eq) (add 648 (c39 s h eq) (add 1419 (c114 s h eq) (add 651 (c40 s h eq) (add 534 (c20 s h eq) (add 537 (c21 s h eq) (add 540 (c22 s h eq) (add 543 (c23 s h eq) (add 678 (c41 s h eq) (add 423 (c9 s h eq) (add 552 (c24 s h eq) (add 1323 (c113 s h eq) (add 555 (c25 s h eq) (add 684 (c44 s h eq) (add 696 (c47 s h eq) (add 441 (c10 s h eq) (add 702 (c50 s h eq) (add 705 (c51 s h eq) (add 708 (c52 s h eq) (add 711 (c53 s h eq) (add 720 (c54 s h eq) (add 594 (c28 s h eq) (add 2133 (c170 s h eq) (add 597 (c29 s h eq) (add 726 (c57 s h eq) (add 729 (c58 s h eq) (add 732 (c59 s h eq) (add 606 (c32 s h eq) (add 735 (c60 s h eq) (add 609 (c33 s h eq) (add 612 (c34 s h eq) (add 615 (c35 s h eq) (add 498 (c13 s h eq) (add 2037 (c169 s h eq) (add 501 (c14 s h eq) (add 630 (c36 s h eq) (add 633 (c37 s h eq) (add 636 (c38 s h eq) (add 510 (c15 s h eq) (add 724 (c1427 s h eq) (add 700 (c1415 s h eq) (add 603 (c388 s h eq) (add 531 (c387 s h eq) (add 459 (c386 s h eq) (add 405 (c385 s h eq) (add 1035 (c383 s h eq) (add 939 (c381 s h eq) (add 676 (c1139 s h eq) (add 675 (c419 s h eq) (add 592 (c798 s h eq) (add 490 (c238 s h eq) (add 893 (c844 s h eq) (add 417 (c848 s h eq) (add 489 (c849 s h eq) (add 585 (c1285 s h eq) (add 688 (c1400 s h eq) (add 508 (c1450 s h eq) (add 682 (c1 s h) (add 507 (c1343 s h eq) (add 513 (c1344 s h eq) (add 627 (c1346 s h eq) (add 681 (c1348 s h eq) (add 699 (c1349 s h eq) (add 495 (c1362 s h eq) (add 591 (c1364 s h eq) (add 639 (c1366 s h eq) (add 687 (c1367 s h eq) (add 723 (c1368 s h eq) (add 447 (c0 s h) (add 1011 (c566 s h eq) (add 1013 (c596 s h eq) (add 0 (c1444 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1452 : Cut (present s) (2^677 ||| 2^682 ||| 2^1557 ||| 2^1829) (2^1013 ||| 2^1011 ||| 2^849 ||| 2^845 ||| 2^843 ||| 2^591 ||| 2^585) := propagate (add 516 (c16 s h eq) (add 519 (c17 s h eq) (add 648 (c39 s h eq) (add 651 (c40 s h eq) (add 534 (c20 s h eq) (add 537 (c21 s h eq) (add 540 (c22 s h eq) (add 543 (c23 s h eq) (add 678 (c41 s h eq) (add 423 (c9 s h eq) (add 552 (c24 s h eq) (add 555 (c25 s h eq) (add 684 (c44 s h eq) (add 696 (c47 s h eq) (add 441 (c10 s h eq) (add 702 (c50 s h eq) (add 705 (c51 s h eq) (add 708 (c52 s h eq) (add 711 (c53 s h eq) (add 720 (c54 s h eq) (add 594 (c28 s h eq) (add 2133 (c170 s h eq) (add 597 (c29 s h eq) (add 726 (c57 s h eq) (add 729 (c58 s h eq) (add 732 (c59 s h eq) (add 606 (c32 s h eq) (add 735 (c60 s h eq) (add 609 (c33 s h eq) (add 612 (c34 s h eq) (add 615 (c35 s h eq) (add 498 (c13 s h eq) (add 2037 (c169 s h eq) (add 501 (c14 s h eq) (add 630 (c36 s h eq) (add 633 (c37 s h eq) (add 636 (c38 s h eq) (add 510 (c15 s h eq) (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 603 (c388 s h eq) (add 531 (c387 s h eq) (add 459 (c386 s h eq) (add 405 (c385 s h eq) (add 1035 (c383 s h eq) (add 939 (c381 s h eq) (add 675 (c419 s h eq) (add 417 (c1335 s h eq) (add 489 (c1342 s h eq) (add 507 (c1343 s h eq) (add 513 (c1344 s h eq) (add 627 (c1346 s h eq) (add 681 (c1348 s h eq) (add 699 (c1349 s h eq) (add 831 (c1353 s h eq) (add 855 (c1355 s h eq) (add 495 (c1362 s h eq) (add 639 (c1366 s h eq) (add 687 (c1367 s h eq) (add 723 (c1368 s h eq) (add 893 (c1444 s h eq) (add 447 (c0 s h) (add 891 (c1031 s h eq) (add 801 (c1021 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1453 : Cut (present s) (2^508 ||| 2^677 ||| 2^1569 ||| 2^1829) (2^845) := propagate (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 901 (c77 s h eq) (add 904 (c78 s h eq) (add 1033 (c103 s h eq) (add 1039 (c105 s h eq) (add 1042 (c106 s h eq) (add 1045 (c107 s h eq) (add 919 (c81 s h eq) (add 1048 (c108 s h eq) (add 922 (c82 s h eq) (add 925 (c83 s h eq) (add 928 (c84 s h eq) (add 937 (c86 s h eq) (add 811 (c63 s h eq) (add 2350 (c173 s h eq) (add 814 (c64 s h eq) (add 943 (c88 s h eq) (add 946 (c89 s h eq) (add 949 (c90 s h eq) (add 952 (c91 s h eq) (add 1081 (c109 s h eq) (add 1468 (c115 s h eq) (add 1084 (c110 s h eq) (add 835 (c67 s h eq) (add 2374 (c174 s h eq) (add 838 (c68 s h eq) (add 970 (c92 s h eq) (add 847 (c70 s h eq) (add 1105 (c111 s h eq) (add 1492 (c116 s h eq) (add 1108 (c112 s h eq) (add 853 (c73 s h eq) (add 991 (c95 s h eq) (add 994 (c96 s h eq) (add 997 (c97 s h eq) (add 1000 (c98 s h eq) (add 880 (c75 s h eq) (add 1021 (c101 s h eq) (add 1015 (c99 s h eq) (add 1018 (c100 s h eq) (add 895 (c76 s h eq) (add 874 (c1320 s h eq) (add 826 (c791 s h eq) (add 802 (c790 s h eq) (add 790 (c789 s h eq) (add 893 (c784 s h eq) (add 1035 (c659 s h eq) (add 891 (c658 s h eq) (add 855 (c657 s h eq) (add 801 (c655 s h eq) (add 939 (c623 s h eq) (add 831 (c548 s h eq) (add 857 (c690 s h eq) (add 851 (c689 s h eq) (add 803 (c965 s h eq) (add 833 (c653 s h eq) (add 808 (c478 s h eq) (add 850 (c480 s h eq) (add 856 (c481 s h eq) (add 892 (c483 s h eq) (add 916 (c484 s h eq) (add 1037 (c490 s h eq) (add 976 (c536 s h eq) (add 1012 (c538 s h eq) (add 843 (c656 s h eq) (add 849 (c1449 s h eq) (add 1011 (c3 s h) (add 1013 (c595 s h eq) (add 1024 (c1017 s h eq) (add 988 (c1310 s h eq) (add 1036 (c1312 s h eq) (add 1060 (c1313 s h eq) (add 941 (c5 s h) (add 832 (c581 s h eq) (add 898 (c587 s h eq) (add 940 (c589 s h eq) (add 844 (c582 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1454 : Cut (present s) (2^1011 ||| 2^1829) (2^893 ||| 2^874 ||| 2^857 ||| 2^851 ||| 2^845 ||| 2^826 ||| 2^802 ||| 2^790) := propagate (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 901 (c77 s h eq) (add 904 (c78 s h eq) (add 1033 (c103 s h eq) (add 1039 (c105 s h eq) (add 1042 (c106 s h eq) (add 1045 (c107 s h eq) (add 919 (c81 s h eq) (add 1048 (c108 s h eq) (add 922 (c82 s h eq) (add 925 (c83 s h eq) (add 928 (c84 s h eq) (add 937 (c86 s h eq) (add 811 (c63 s h eq) (add 2350 (c173 s h eq) (add 814 (c64 s h eq) (add 943 (c88 s h eq) (add 946 (c89 s h eq) (add 949 (c90 s h eq) (add 952 (c91 s h eq) (add 1081 (c109 s h eq) (add 1468 (c115 s h eq) (add 1084 (c110 s h eq) (add 835 (c67 s h eq) (add 2374 (c174 s h eq) (add 838 (c68 s h eq) (add 970 (c92 s h eq) (add 847 (c70 s h eq) (add 1105 (c111 s h eq) (add 1492 (c116 s h eq) (add 1108 (c112 s h eq) (add 853 (c73 s h eq) (add 991 (c95 s h eq) (add 994 (c96 s h eq) (add 997 (c97 s h eq) (add 1000 (c98 s h eq) (add 880 (c75 s h eq) (add 1021 (c101 s h eq) (add 1015 (c99 s h eq) (add 1018 (c100 s h eq) (add 895 (c76 s h eq) (add 803 (c965 s h eq) (add 833 (c653 s h eq) (add 1013 (c595 s h eq) (add 808 (c719 s h eq) (add 856 (c721 s h eq) (add 1037 (c985 s h eq) (add 1024 (c1017 s h eq) (add 976 (c1309 s h eq) (add 988 (c1310 s h eq) (add 1012 (c1311 s h eq) (add 1036 (c1312 s h eq) (add 1060 (c1313 s h eq) (add 941 (c5 s h) (add 832 (c581 s h eq) (add 850 (c583 s h eq) (add 892 (c586 s h eq) (add 898 (c587 s h eq) (add 916 (c588 s h eq) (add 940 (c589 s h eq) (add 844 (c1308 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1455 : Cut (present s) (2^683 ||| 2^1829) 0 := propagate (add 893 (c841 s h eq) (add 0 (c1441 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1456 : Cut (present s) (2^509 ||| 2^676 ||| 2^1557 ||| 2^1829) (2^845) := propagate (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 826 (c1146 s h eq) (add 790 (c1144 s h eq) (add 939 (c381 s h eq) (add 874 (c998 s h eq) (add 1037 (c992 s h eq) (add 857 (c991 s h eq) (add 851 (c990 s h eq) (add 1035 (c988 s h eq) (add 801 (c987 s h eq) (add 893 (c839 s h eq) (add 891 (c835 s h eq) (add 1013 (c354 s h eq) (add 803 (c965 s h eq) (add 833 (c653 s h eq) (add 941 (c5 s h) (add 855 (c276 s h eq) (add 843 (c400 s h eq) (add 831 (c574 s h eq) (add 849 (c576 s h eq) (add 802 (c580 s h eq) (add 1011 (c3 s h) (add 0 (c1454 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1457 : Cut (present s) (2^629 ||| 2^1037 ||| 2^1569) 0 := propagate (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 1035 (c659 s h eq) (add 891 (c658 s h eq) (add 855 (c657 s h eq) (add 801 (c655 s h eq) (add 939 (c674 s h eq) (add 831 (c673 s h eq) (add 1011 (c351 s h eq) (add 849 (c807 s h eq) (add 843 (c1318 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1458 : Cut (present s) (2^676 ||| 2^1642) (2^1035 ||| 2^1011 ||| 2^939 ||| 2^855 ||| 2^849 ||| 2^843 ||| 2^831) := propagate (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 801 (c1023 s h eq) (add 891 (c1289 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1459 : Cut (present s) (2^689 ||| 2^1829) 0 := propagate (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 803 (c965 s h eq) (add 833 (c653 s h eq) (add 845 (c341 s h eq) (add 1013 (c359 s h eq) (add 851 (c426 s h eq) (add 857 (c427 s h eq) (add 893 (c428 s h eq) (add 941 (c429 s h eq) (add 1037 (c430 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1460 : Cut (present s) (2^1569) (2^1035 ||| 2^1011 ||| 2^849 ||| 2^843) := propagate (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 831 (c548 s h eq) (add 939 (c623 s h eq) (add 801 (c655 s h eq) (add 855 (c657 s h eq) (add 891 (c658 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1461 : Cut (present s) (2^725 ||| 2^1829) (2^724 ||| 2^688 ||| 2^682 ||| 2^676 ||| 2^508) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 592 (c798 s h eq) (add 490 (c238 s h eq) (add 628 (c921 s h eq) (add 700 (c1414 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1462 : Cut (present s) (2^507 ||| 2^1569 ||| 2^1829) (2^701) := propagate (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 724 (c1428 s h eq) (add 893 (c784 s h eq) (add 857 (c783 s h eq) (add 1750 (c662 s h eq) (add 1582 (c661 s h eq) (add 1570 (c660 s h eq) (add 1035 (c659 s h eq) (add 1654 (c435 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 803 (c965 s h eq) (add 592 (c798 s h eq) (add 833 (c653 s h eq) (add 490 (c238 s h eq) (add 508 (c474 s h eq) (add 1011 (c569 s h eq) (add 509 (c1203 s h eq) (add 843 (c1219 s h eq) (add 682 (c1343 s h eq) (add 688 (c1385 s h eq) (add 849 (c1460 s h eq) (add 1600 (c363 s h eq) (add 941 (c576 s h eq) (add 1013 (c594 s h eq) (add 851 (c805 s h eq) (add 1037 (c807 s h eq) (add 1606 (c1235 s h eq) (add 845 (c5 s h) (add 677 (c715 s h eq) (add 676 (c1248 s h eq) (add 725 (c1461 s h eq) (add 629 (c2 s h) (add 1744 (c683 s h eq) (add 628 (c918 s h eq) (add 700 (c1 s h) (add 1558 (c1416 s h eq) (add 1642 (c1421 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1463 : Cut (present s) (2^513 ||| 2^629 ||| 2^1569 ||| 2^1829) 0 := propagate (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 688 (c1404 s h eq) (add 682 (c1344 s h eq) (add 508 (c475 s h eq) (add 724 (c1428 s h eq) (add 893 (c784 s h eq) (add 857 (c783 s h eq) (add 1750 (c662 s h eq) (add 1582 (c661 s h eq) (add 1570 (c660 s h eq) (add 1035 (c659 s h eq) (add 1654 (c435 s h eq) (add 803 (c965 s h eq) (add 592 (c798 s h eq) (add 833 (c653 s h eq) (add 490 (c238 s h eq) (add 1011 (c351 s h eq) (add 1013 (c356 s h eq) (add 851 (c676 s h eq) (add 941 (c679 s h eq) (add 1744 (c683 s h eq) (add 628 (c918 s h eq) (add 1037 (c1457 s h eq) (add 845 (c5 s h) (add 843 (c266 s h eq) (add 1600 (c681 s h eq) (add 849 (c1460 s h eq) (add 1606 (c1235 s h eq) (add 676 (c1248 s h eq) (add 700 (c1 s h) (add 1558 (c1416 s h eq) (add 1642 (c1421 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1464 : Cut (present s) (2^700 ||| 2^1569) (2^1606) := propagate (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1750 (c662 s h eq) (add 1582 (c661 s h eq) (add 1570 (c660 s h eq) (add 1654 (c435 s h eq) (add 1558 (c1416 s h eq) (add 1600 (c1419 s h eq) (add 1642 (c1421 s h eq) (add 1744 (c1423 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1465 : Cut (present s) (2^513 ||| 2^1569 ||| 2^1829) (2^701) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 724 (c1428 s h eq) (add 893 (c784 s h eq) (add 857 (c783 s h eq) (add 1035 (c659 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 803 (c965 s h eq) (add 592 (c798 s h eq) (add 833 (c653 s h eq) (add 490 (c238 s h eq) (add 508 (c475 s h eq) (add 725 (c747 s h eq) (add 509 (c1204 s h eq) (add 682 (c1344 s h eq) (add 688 (c1404 s h eq) (add 629 (c1463 s h eq) (add 677 (c2 s h) (add 851 (c689 s h eq) (add 1606 (c692 s h eq) (add 676 (c1139 s h eq) (add 700 (c1464 s h eq) (add 628 (c1 s h) (add 941 (c925 s h eq) (add 1013 (c926 s h eq) (add 1011 (c941 s h eq) (add 1037 (c1445 s h eq) (add 845 (c5 s h) (add 843 (c266 s h eq) (add 849 (c715 s h eq) (add 0 (c1460 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1466 : Cut (present s) (2^700 ||| 2^1569) 0 := propagate (add 1606 (c1420 s h eq) (add 0 (c1464 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1467 : Cut (present s) (2^508 ||| 2^627 ||| 2^1569 ||| 2^1829) (2^701) := propagate (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 725 (c751 s h eq) (add 1013 (c598 s h eq) (add 893 (c784 s h eq) (add 857 (c783 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 803 (c965 s h eq) (add 833 (c653 s h eq) (add 509 (c460 s h eq) (add 851 (c467 s h eq) (add 1037 (c490 s h eq) (add 845 (c664 s h eq) (add 677 (c1453 s h eq) (add 941 (c5 s h) (add 629 (c2 s h) (add 0 (c679 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1468 : Cut (present s) (2^676 ||| 2^845 ||| 2^1569) (2^1011) := propagate (add 1035 (c659 s h eq) (add 843 (c266 s h eq) (add 849 (c1248 s h eq) (add 0 (c1460 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1469 : Cut (present s) (2^627 ||| 2^941 ||| 2^1569 ||| 2^1829) (2^701) := propagate (add 496 (c11 s h eq) (add 604 (c30 s h eq) (add 1492 (c116 s h eq) (add 721 (c55 s h eq) (add 586 (c26 s h eq) (add 1468 (c115 s h eq) (add 697 (c48 s h eq) (add 685 (c45 s h eq) (add 679 (c42 s h eq) (add 532 (c18 s h eq) (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 682 (c1346 s h eq) (add 628 (c942 s h eq) (add 688 (c1387 s h eq) (add 700 (c1466 s h eq) (add 592 (c798 s h eq) (add 724 (c1428 s h eq) (add 490 (c238 s h eq) (add 508 (c1467 s h eq) (add 676 (c1 s h) (add 677 (c1139 s h eq) (add 725 (c751 s h eq) (add 1011 (c706 s h eq) (add 1035 (c659 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 849 (c576 s h eq) (add 629 (c679 s h eq) (add 843 (c1460 s h eq) (add 509 (c2 s h) (add 0 (c799 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1470 : Cut (present s) (2^627 ||| 2^1569 ||| 2^1829) (2^701) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 700 (c1466 s h eq) (add 724 (c1428 s h eq) (add 893 (c784 s h eq) (add 857 (c783 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 803 (c965 s h eq) (add 592 (c798 s h eq) (add 833 (c653 s h eq) (add 490 (c238 s h eq) (add 1013 (c598 s h eq) (add 1011 (c706 s h eq) (add 725 (c751 s h eq) (add 628 (c942 s h eq) (add 682 (c1346 s h eq) (add 688 (c1387 s h eq) (add 508 (c1467 s h eq) (add 676 (c1 s h) (add 677 (c1139 s h eq) (add 851 (c1140 s h eq) (add 845 (c1468 s h eq) (add 941 (c1469 s h eq) (add 1037 (c5 s h) (add 509 (c992 s h eq) (add 629 (c1457 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1471 : Cut (present s) (2^639 ||| 2^1037 ||| 2^1569 ||| 2^1829) (2^701) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 688 (c1388 s h eq) (add 682 (c1366 s h eq) (add 629 (c1174 s h eq) (add 628 (c943 s h eq) (add 725 (c752 s h eq) (add 700 (c1466 s h eq) (add 724 (c1428 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 592 (c798 s h eq) (add 490 (c238 s h eq) (add 508 (c490 s h eq) (add 509 (c992 s h eq) (add 676 (c1 s h) (add 677 (c2 s h) (add 0 (c1139 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1472 : Cut (present s) (2^639 ||| 2^677 ||| 2^1569 ||| 2^1829) (2^845) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 688 (c1388 s h eq) (add 682 (c1366 s h eq) (add 628 (c943 s h eq) (add 700 (c1466 s h eq) (add 724 (c1428 s h eq) (add 592 (c798 s h eq) (add 490 (c238 s h eq) (add 676 (c1139 s h eq) (add 508 (c1453 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1473 : Cut (present s) (2^639 ||| 2^1569 ||| 2^1829) (2^845 ||| 2^701) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 1037 (c1471 s h eq) (add 629 (c1174 s h eq) (add 725 (c752 s h eq) (add 874 (c1320 s h eq) (add 826 (c791 s h eq) (add 802 (c790 s h eq) (add 790 (c789 s h eq) (add 893 (c784 s h eq) (add 857 (c783 s h eq) (add 1035 (c659 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 803 (c965 s h eq) (add 833 (c653 s h eq) (add 677 (c1472 s h eq) (add 509 (c2 s h) (add 1013 (c354 s h eq) (add 851 (c990 s h eq) (add 843 (c799 s h eq) (add 941 (c5 s h) (add 1011 (c1454 s h eq) (add 849 (c1460 s h eq) (add 0 (c576 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1474 : Cut (present s) (2^639 ||| 2^1569 ||| 2^1829) (2^701) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 700 (c1466 s h eq) (add 724 (c1428 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 592 (c798 s h eq) (add 490 (c238 s h eq) (add 725 (c752 s h eq) (add 628 (c943 s h eq) (add 629 (c1174 s h eq) (add 682 (c1366 s h eq) (add 688 (c1388 s h eq) (add 845 (c1473 s h eq) (add 509 (c993 s h eq) (add 508 (c664 s h eq) (add 677 (c2 s h) (add 676 (c1 s h) (add 0 (c1139 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1475 : Cut (present s) (2^725 ||| 2^1829) (2^724 ||| 2^676 ||| 2^508) := propagate (add 682 (c1333 s h eq) (add 688 (c1377 s h eq) (add 0 (c1461 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c1476 : Cut (present s) (2^675 ||| 2^845 ||| 2^1569 ||| 2^1829) (2^701) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 676 (c1156 s h eq) (add 677 (c419 s h eq) (add 700 (c1466 s h eq) (add 724 (c1428 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 592 (c798 s h eq) (add 490 (c238 s h eq) (add 509 (c993 s h eq) (add 508 (c664 s h eq) (add 725 (c1475 s h eq) (add 629 (c2 s h) (add 628 (c918 s h eq) (add 682 (c1329 s h eq) (add 688 (c1373 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1477 : Cut (present s) (2^629 ||| 2^1569 ||| 2^1829) (2^845) := propagate (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 893 (c784 s h eq) (add 857 (c783 s h eq) (add 803 (c965 s h eq) (add 833 (c653 s h eq) (add 1013 (c356 s h eq) (add 851 (c676 s h eq) (add 941 (c679 s h eq) (add 1037 (c1457 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1478 : Cut (present s) (2^675 ||| 2^1569 ||| 2^1829) (2^1037 ||| 2^1013 ||| 2^851 ||| 2^701) := propagate (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 845 (c1476 s h eq) (add 629 (c1477 s h eq) (add 677 (c419 s h eq) (add 874 (c1320 s h eq) (add 826 (c791 s h eq) (add 802 (c790 s h eq) (add 790 (c789 s h eq) (add 893 (c784 s h eq) (add 857 (c783 s h eq) (add 1035 (c659 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 803 (c965 s h eq) (add 833 (c653 s h eq) (add 1011 (c1454 s h eq) (add 941 (c5 s h) (add 849 (c576 s h eq) (add 725 (c742 s h eq) (add 843 (c1460 s h eq) (add 509 (c2 s h) (add 0 (c799 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1479 : Cut (present s) (2^851 ||| 2^1829) (2^701 ||| 2^677 ||| 2^629) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 725 (c739 s h eq) (add 509 (c990 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1480 : Cut (present s) (2^675 ||| 2^725 ||| 2^1829) (2^724) := propagate (add 676 (c1156 s h eq) (add 508 (c753 s h eq) (add 0 (c1475 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c1481 : Cut (present s) (2^675 ||| 2^1569 ||| 2^1829) (2^701) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 724 (c1428 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 677 (c419 s h eq) (add 845 (c1476 s h eq) (add 629 (c1477 s h eq) (add 851 (c1479 s h eq) (add 725 (c1480 s h eq) (add 509 (c2 s h) (add 1013 (c354 s h eq) (add 1037 (c992 s h eq) (add 0 (c1478 s h eq) (nil (present s)))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1482 : Cut (present s) (2^681 ||| 2^1569 ||| 2^1829) (2^701 ||| 2^677 ||| 2^629) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 725 (c754 s h eq) (add 1011 (c707 s h eq) (add 893 (c784 s h eq) (add 857 (c783 s h eq) (add 1035 (c659 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 803 (c965 s h eq) (add 833 (c653 s h eq) (add 851 (c1479 s h eq) (add 509 (c2 s h) (add 1013 (c354 s h eq) (add 1037 (c992 s h eq) (add 843 (c799 s h eq) (add 845 (c993 s h eq) (add 941 (c5 s h) (add 849 (c1460 s h eq) (add 0 (c576 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1483 : Cut (present s) (2^677 ||| 2^681 ||| 2^1569 ||| 2^1829) 0 := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 688 (c1408 s h eq) (add 682 (c1348 s h eq) (add 508 (c727 s h eq) (add 1011 (c707 s h eq) (add 700 (c1466 s h eq) (add 724 (c1428 s h eq) (add 893 (c784 s h eq) (add 857 (c783 s h eq) (add 1035 (c659 s h eq) (add 803 (c965 s h eq) (add 592 (c798 s h eq) (add 833 (c653 s h eq) (add 490 (c238 s h eq) (add 851 (c689 s h eq) (add 676 (c1139 s h eq) (add 628 (c1 s h) (add 941 (c925 s h eq) (add 1013 (c926 s h eq) (add 1037 (c1445 s h eq) (add 845 (c5 s h) (add 843 (c266 s h eq) (add 849 (c715 s h eq) (add 0 (c1460 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1484 : Cut (present s) (2^681 ||| 2^1569 ||| 2^1829) (2^701) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 700 (c1466 s h eq) (add 724 (c1428 s h eq) (add 592 (c798 s h eq) (add 490 (c238 s h eq) (add 1011 (c707 s h eq) (add 508 (c727 s h eq) (add 682 (c1348 s h eq) (add 688 (c1408 s h eq) (add 677 (c1483 s h eq) (add 629 (c1482 s h eq) (add 628 (c918 s h eq) (add 845 (c1477 s h eq) (add 676 (c1 s h) (add 0 (c1468 s h eq) (nil (present s)))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1485 : Cut (present s) (2^687 ||| 2^845 ||| 2^1569 ||| 2^1829) 0 := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 688 (c1390 s h eq) (add 682 (c1367 s h eq) (add 628 (c1115 s h eq) (add 1011 (c708 s h eq) (add 700 (c1466 s h eq) (add 724 (c1428 s h eq) (add 592 (c798 s h eq) (add 490 (c238 s h eq) (add 508 (c664 s h eq) (add 676 (c1468 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1486 : Cut (present s) (2^508 ||| 2^687 ||| 2^1569 ||| 2^1829) (2^701) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 845 (c1485 s h eq) (add 629 (c1477 s h eq) (add 725 (c755 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 509 (c460 s h eq) (add 677 (c1453 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1487 : Cut (present s) (2^687 ||| 2^1569 ||| 2^1829) (2^701) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 700 (c1466 s h eq) (add 724 (c1428 s h eq) (add 893 (c784 s h eq) (add 857 (c783 s h eq) (add 1035 (c659 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 803 (c965 s h eq) (add 592 (c798 s h eq) (add 833 (c653 s h eq) (add 490 (c238 s h eq) (add 1013 (c601 s h eq) (add 1011 (c708 s h eq) (add 725 (c755 s h eq) (add 628 (c1115 s h eq) (add 682 (c1367 s h eq) (add 688 (c1390 s h eq) (add 845 (c1485 s h eq) (add 629 (c1477 s h eq) (add 508 (c1486 s h eq) (add 676 (c1 s h) (add 677 (c1139 s h eq) (add 851 (c1140 s h eq) (add 509 (c2 s h) (add 1037 (c992 s h eq) (add 843 (c799 s h eq) (add 941 (c5 s h) (add 849 (c1460 s h eq) (add 0 (c576 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1488 : Cut (present s) (2^676 ||| 2^723 ||| 2^1829) (2^701) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 629 (c1176 s h eq) (add 725 (c757 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 677 (c1139 s h eq) (add 509 (c1212 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1489 : Cut (present s) (2^723 ||| 2^1569 ||| 2^1829) (2^701) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 700 (c1466 s h eq) (add 724 (c1428 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 592 (c798 s h eq) (add 490 (c238 s h eq) (add 725 (c757 s h eq) (add 628 (c1095 s h eq) (add 629 (c1176 s h eq) (add 682 (c1368 s h eq) (add 688 (c1391 s h eq) (add 676 (c1488 s h eq) (add 508 (c1 s h) (add 509 (c460 s h eq) (add 677 (c710 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1490 : Cut (present s) (2^459 ||| 2^1569) 0 := propagate (add 1035 (c659 s h eq) (add 1011 (c567 s h eq) (add 843 (c699 s h eq) (add 849 (c1350 s h eq) (add 0 (c1460 s h eq) (nil (present s))))))) (by decide +kernel)
include s h eq in
private theorem c1491 : Cut (present s) (2^585 ||| 2^1569 ||| 2^1829) 0 := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 700 (c1466 s h eq) (add 724 (c1428 s h eq) (add 893 (c784 s h eq) (add 857 (c783 s h eq) (add 1035 (c659 s h eq) (add 803 (c965 s h eq) (add 592 (c798 s h eq) (add 833 (c653 s h eq) (add 490 (c238 s h eq) (add 508 (c476 s h eq) (add 1011 (c571 s h eq) (add 1013 (c597 s h eq) (add 843 (c701 s h eq) (add 628 (c1036 s h eq) (add 682 (c1345 s h eq) (add 688 (c1406 s h eq) (add 849 (c1460 s h eq) (add 676 (c1 s h) (add 941 (c576 s h eq) (add 851 (c805 s h eq) (add 1037 (c807 s h eq) (add 845 (c1468 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1492 : Cut (present s) (2^849 ||| 2^1569 ||| 2^1829) (2^1011 ||| 2^701) := propagate (add 510 (c15 s h eq) (add 636 (c38 s h eq) (add 633 (c37 s h eq) (add 630 (c36 s h eq) (add 501 (c14 s h eq) (add 2037 (c169 s h eq) (add 498 (c13 s h eq) (add 615 (c35 s h eq) (add 612 (c34 s h eq) (add 609 (c33 s h eq) (add 735 (c60 s h eq) (add 606 (c32 s h eq) (add 732 (c59 s h eq) (add 729 (c58 s h eq) (add 726 (c57 s h eq) (add 597 (c29 s h eq) (add 2133 (c170 s h eq) (add 594 (c28 s h eq) (add 720 (c54 s h eq) (add 711 (c53 s h eq) (add 708 (c52 s h eq) (add 705 (c51 s h eq) (add 702 (c50 s h eq) (add 441 (c10 s h eq) (add 696 (c47 s h eq) (add 684 (c44 s h eq) (add 555 (c25 s h eq) (add 1323 (c113 s h eq) (add 552 (c24 s h eq) (add 423 (c9 s h eq) (add 678 (c41 s h eq) (add 543 (c23 s h eq) (add 540 (c22 s h eq) (add 537 (c21 s h eq) (add 534 (c20 s h eq) (add 651 (c40 s h eq) (add 1419 (c114 s h eq) (add 648 (c39 s h eq) (add 519 (c17 s h eq) (add 516 (c16 s h eq) (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 687 (c1487 s h eq) (add 531 (c1221 s h eq) (add 405 (c729 s h eq) (add 723 (c1489 s h eq) (add 675 (c1481 s h eq) (add 699 (c1224 s h eq) (add 459 (c1490 s h eq) (add 681 (c1484 s h eq) (add 627 (c1470 s h eq) (add 417 (c785 s h eq) (add 639 (c1474 s h eq) (add 513 (c1465 s h eq) (add 495 (c788 s h eq) (add 603 (c1222 s h eq) (add 489 (c787 s h eq) (add 507 (c1462 s h eq) (add 447 (c786 s h eq) (add 585 (c1491 s h eq) (add 591 (c0 s h) (add 688 (c1386 s h eq) (add 725 (c749 s h eq) (add 700 (c1466 s h eq) (add 724 (c1428 s h eq) (add 893 (c784 s h eq) (add 857 (c783 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 803 (c965 s h eq) (add 592 (c798 s h eq) (add 833 (c653 s h eq) (add 490 (c238 s h eq) (add 941 (c576 s h eq) (add 1013 (c594 s h eq) (add 851 (c805 s h eq) (add 1037 (c807 s h eq) (add 845 (c5 s h) (add 509 (c993 s h eq) (add 508 (c664 s h eq) (add 676 (c1468 s h eq) (add 677 (c715 s h eq) (add 629 (c2 s h) (add 628 (c918 s h eq) (add 682 (c1329 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1493 : Cut (present s) (2^843 ||| 2^1569 ||| 2^1829) (2^701) := propagate (add 510 (c15 s h eq) (add 636 (c38 s h eq) (add 633 (c37 s h eq) (add 630 (c36 s h eq) (add 501 (c14 s h eq) (add 2037 (c169 s h eq) (add 498 (c13 s h eq) (add 615 (c35 s h eq) (add 612 (c34 s h eq) (add 609 (c33 s h eq) (add 735 (c60 s h eq) (add 606 (c32 s h eq) (add 732 (c59 s h eq) (add 729 (c58 s h eq) (add 726 (c57 s h eq) (add 597 (c29 s h eq) (add 2133 (c170 s h eq) (add 594 (c28 s h eq) (add 720 (c54 s h eq) (add 711 (c53 s h eq) (add 708 (c52 s h eq) (add 705 (c51 s h eq) (add 702 (c50 s h eq) (add 441 (c10 s h eq) (add 696 (c47 s h eq) (add 684 (c44 s h eq) (add 555 (c25 s h eq) (add 1323 (c113 s h eq) (add 552 (c24 s h eq) (add 423 (c9 s h eq) (add 678 (c41 s h eq) (add 543 (c23 s h eq) (add 540 (c22 s h eq) (add 537 (c21 s h eq) (add 534 (c20 s h eq) (add 651 (c40 s h eq) (add 1419 (c114 s h eq) (add 648 (c39 s h eq) (add 519 (c17 s h eq) (add 516 (c16 s h eq) (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 687 (c1487 s h eq) (add 531 (c1221 s h eq) (add 405 (c729 s h eq) (add 723 (c1489 s h eq) (add 675 (c1481 s h eq) (add 699 (c1224 s h eq) (add 459 (c1490 s h eq) (add 681 (c1484 s h eq) (add 627 (c1470 s h eq) (add 417 (c785 s h eq) (add 639 (c1474 s h eq) (add 513 (c1465 s h eq) (add 495 (c788 s h eq) (add 603 (c1222 s h eq) (add 489 (c787 s h eq) (add 507 (c1462 s h eq) (add 447 (c786 s h eq) (add 585 (c1491 s h eq) (add 591 (c0 s h) (add 688 (c1386 s h eq) (add 725 (c749 s h eq) (add 700 (c1466 s h eq) (add 724 (c1428 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 592 (c798 s h eq) (add 490 (c238 s h eq) (add 845 (c266 s h eq) (add 508 (c656 s h eq) (add 509 (c799 s h eq) (add 629 (c1477 s h eq) (add 677 (c2 s h) (add 676 (c1139 s h eq) (add 628 (c1089 s h eq) (add 682 (c1364 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1494 : Cut (present s) (2^1569 ||| 2^1829) (2^1011 ||| 2^701) := propagate (add 843 (c1493 s h eq) (add 1035 (c659 s h eq) (add 849 (c1492 s h eq) (add 0 (c1460 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1495 : Cut (present s) (2^1569 ||| 2^1829) (2^701) := propagate (add 516 (c16 s h eq) (add 519 (c17 s h eq) (add 648 (c39 s h eq) (add 1419 (c114 s h eq) (add 651 (c40 s h eq) (add 534 (c20 s h eq) (add 537 (c21 s h eq) (add 540 (c22 s h eq) (add 543 (c23 s h eq) (add 678 (c41 s h eq) (add 423 (c9 s h eq) (add 552 (c24 s h eq) (add 1323 (c113 s h eq) (add 555 (c25 s h eq) (add 684 (c44 s h eq) (add 696 (c47 s h eq) (add 441 (c10 s h eq) (add 702 (c50 s h eq) (add 705 (c51 s h eq) (add 708 (c52 s h eq) (add 711 (c53 s h eq) (add 720 (c54 s h eq) (add 594 (c28 s h eq) (add 2133 (c170 s h eq) (add 597 (c29 s h eq) (add 726 (c57 s h eq) (add 729 (c58 s h eq) (add 732 (c59 s h eq) (add 606 (c32 s h eq) (add 735 (c60 s h eq) (add 609 (c33 s h eq) (add 612 (c34 s h eq) (add 615 (c35 s h eq) (add 498 (c13 s h eq) (add 2037 (c169 s h eq) (add 501 (c14 s h eq) (add 630 (c36 s h eq) (add 633 (c37 s h eq) (add 636 (c38 s h eq) (add 510 (c15 s h eq) (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 585 (c1491 s h eq) (add 459 (c1490 s h eq) (add 874 (c1320 s h eq) (add 699 (c1224 s h eq) (add 603 (c1222 s h eq) (add 531 (c1221 s h eq) (add 826 (c791 s h eq) (add 802 (c790 s h eq) (add 790 (c789 s h eq) (add 495 (c788 s h eq) (add 489 (c787 s h eq) (add 447 (c786 s h eq) (add 417 (c785 s h eq) (add 893 (c784 s h eq) (add 857 (c783 s h eq) (add 405 (c729 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 507 (c1462 s h eq) (add 513 (c1465 s h eq) (add 627 (c1470 s h eq) (add 639 (c1474 s h eq) (add 675 (c1481 s h eq) (add 681 (c1484 s h eq) (add 687 (c1487 s h eq) (add 723 (c1489 s h eq) (add 591 (c0 s h) (add 725 (c749 s h eq) (add 1011 (c1494 s h eq) (add 629 (c351 s h eq) (add 677 (c705 s h eq) (add 851 (c1479 s h eq) (add 509 (c2 s h) (add 845 (c1454 s h eq) (add 0 (c993 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1496 : Cut (present s) (2^1569 ||| 2^1829) 0 := propagate (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 516 (c16 s h eq) (add 519 (c17 s h eq) (add 648 (c39 s h eq) (add 1419 (c114 s h eq) (add 651 (c40 s h eq) (add 534 (c20 s h eq) (add 537 (c21 s h eq) (add 540 (c22 s h eq) (add 543 (c23 s h eq) (add 678 (c41 s h eq) (add 423 (c9 s h eq) (add 552 (c24 s h eq) (add 1323 (c113 s h eq) (add 555 (c25 s h eq) (add 684 (c44 s h eq) (add 696 (c47 s h eq) (add 441 (c10 s h eq) (add 702 (c50 s h eq) (add 705 (c51 s h eq) (add 708 (c52 s h eq) (add 711 (c53 s h eq) (add 720 (c54 s h eq) (add 594 (c28 s h eq) (add 2133 (c170 s h eq) (add 597 (c29 s h eq) (add 726 (c57 s h eq) (add 729 (c58 s h eq) (add 732 (c59 s h eq) (add 606 (c32 s h eq) (add 735 (c60 s h eq) (add 609 (c33 s h eq) (add 612 (c34 s h eq) (add 615 (c35 s h eq) (add 498 (c13 s h eq) (add 2037 (c169 s h eq) (add 501 (c14 s h eq) (add 630 (c36 s h eq) (add 633 (c37 s h eq) (add 636 (c38 s h eq) (add 510 (c15 s h eq) (add 803 (c965 s h eq) (add 592 (c798 s h eq) (add 833 (c653 s h eq) (add 490 (c238 s h eq) (add 1035 (c659 s h eq) (add 405 (c729 s h eq) (add 857 (c783 s h eq) (add 893 (c784 s h eq) (add 417 (c785 s h eq) (add 447 (c786 s h eq) (add 489 (c787 s h eq) (add 495 (c788 s h eq) (add 531 (c1221 s h eq) (add 603 (c1222 s h eq) (add 699 (c1224 s h eq) (add 724 (c1428 s h eq) (add 700 (c1466 s h eq) (add 459 (c1490 s h eq) (add 585 (c1491 s h eq) (add 701 (c1495 s h eq) (add 1011 (c353 s h eq) (add 1013 (c360 s h eq) (add 508 (c463 s h eq) (add 849 (c802 s h eq) (add 851 (c1121 s h eq) (add 1037 (c1123 s h eq) (add 507 (c1127 s h eq) (add 513 (c1128 s h eq) (add 591 (c1130 s h eq) (add 639 (c1132 s h eq) (add 681 (c1134 s h eq) (add 687 (c1135 s h eq) (add 723 (c1137 s h eq) (add 682 (c1332 s h eq) (add 688 (c1376 s h eq) (add 843 (c1460 s h eq) (add 845 (c266 s h eq) (add 941 (c5 s h) (add 628 (c925 s h eq) (add 676 (c1 s h) (add 675 (c1156 s h eq) (add 627 (c1190 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1497 : Cut (present s) (2^701 ||| 2^941 ||| 2^1829) (2^1557 ||| 2^1011) := propagate (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 1575 (c117 s h eq) (add 1578 (c119 s h eq) (add 1593 (c122 s h eq) (add 1602 (c124 s h eq) (add 1737 (c148 s h eq) (add 1746 (c150 s h eq) (add 2133 (c170 s h eq) (add 2037 (c169 s h eq) (add 1647 (c131 s h eq) (add 1650 (c133 s h eq) (add 901 (c77 s h eq) (add 904 (c78 s h eq) (add 1033 (c103 s h eq) (add 1039 (c105 s h eq) (add 1042 (c106 s h eq) (add 1045 (c107 s h eq) (add 919 (c81 s h eq) (add 1048 (c108 s h eq) (add 922 (c82 s h eq) (add 925 (c83 s h eq) (add 928 (c84 s h eq) (add 937 (c86 s h eq) (add 811 (c63 s h eq) (add 814 (c64 s h eq) (add 943 (c88 s h eq) (add 946 (c89 s h eq) (add 949 (c90 s h eq) (add 952 (c91 s h eq) (add 1081 (c109 s h eq) (add 1468 (c115 s h eq) (add 1084 (c110 s h eq) (add 835 (c67 s h eq) (add 838 (c68 s h eq) (add 970 (c92 s h eq) (add 847 (c70 s h eq) (add 1105 (c111 s h eq) (add 1492 (c116 s h eq) (add 1108 (c112 s h eq) (add 853 (c73 s h eq) (add 991 (c95 s h eq) (add 994 (c96 s h eq) (add 997 (c97 s h eq) (add 1000 (c98 s h eq) (add 880 (c75 s h eq) (add 1021 (c101 s h eq) (add 1015 (c99 s h eq) (add 1018 (c100 s h eq) (add 895 (c76 s h eq) (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 724 (c1426 s h eq) (add 700 (c1413 s h eq) (add 688 (c1376 s h eq) (add 682 (c1332 s h eq) (add 1060 (c1197 s h eq) (add 988 (c1195 s h eq) (add 916 (c1191 s h eq) (add 826 (c1188 s h eq) (add 1606 (c1187 s h eq) (add 1653 (c1184 s h eq) (add 1035 (c1120 s h eq) (add 849 (c802 s h eq) (add 508 (c463 s h eq) (add 1654 (c433 s h eq) (add 1569 (c1496 s h eq) (add 1641 (c831 s h eq) (add 592 (c798 s h eq) (add 1743 (c332 s h eq) (add 490 (c238 s h eq) (add 855 (c276 s h eq) (add 801 (c573 s h eq) (add 831 (c574 s h eq) (add 891 (c577 s h eq) (add 939 (c578 s h eq) (add 802 (c580 s h eq) (add 832 (c581 s h eq) (add 850 (c583 s h eq) (add 856 (c584 s h eq) (add 874 (c585 s h eq) (add 892 (c586 s h eq) (add 898 (c587 s h eq) (add 940 (c589 s h eq) (add 1024 (c591 s h eq) (add 1036 (c592 s h eq) (add 628 (c925 s h eq) (add 1581 (c1298 s h eq) (add 1582 (c1299 s h eq) (add 843 (c3 s h) (add 676 (c1 s h) (add 1749 (c613 s h eq) (add 844 (c617 s h eq) (add 1750 (c1307 s h eq) (add 1012 (c1300 s h eq) (add 1558 (c267 s h eq) (add 790 (c1144 s h eq) (add 808 (c1145 s h eq) (add 1599 (c1183 s h eq) (add 1600 (c1186 s h eq) (add 1605 (c6 s h) (add 976 (c4 s h) (add 1642 (c1272 s h eq) (add 1744 (c1273 s h eq) (add 1570 (c1302 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1498 : Cut (present s) (2^701 ||| 2^893 ||| 2^1829) (2^1557) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 516 (c16 s h eq) (add 519 (c17 s h eq) (add 648 (c39 s h eq) (add 1419 (c114 s h eq) (add 651 (c40 s h eq) (add 534 (c20 s h eq) (add 537 (c21 s h eq) (add 540 (c22 s h eq) (add 543 (c23 s h eq) (add 678 (c41 s h eq) (add 423 (c9 s h eq) (add 552 (c24 s h eq) (add 1323 (c113 s h eq) (add 555 (c25 s h eq) (add 684 (c44 s h eq) (add 696 (c47 s h eq) (add 441 (c10 s h eq) (add 702 (c50 s h eq) (add 705 (c51 s h eq) (add 708 (c52 s h eq) (add 711 (c53 s h eq) (add 720 (c54 s h eq) (add 594 (c28 s h eq) (add 597 (c29 s h eq) (add 726 (c57 s h eq) (add 729 (c58 s h eq) (add 732 (c59 s h eq) (add 606 (c32 s h eq) (add 735 (c60 s h eq) (add 609 (c33 s h eq) (add 612 (c34 s h eq) (add 615 (c35 s h eq) (add 498 (c13 s h eq) (add 501 (c14 s h eq) (add 630 (c36 s h eq) (add 633 (c37 s h eq) (add 636 (c38 s h eq) (add 510 (c15 s h eq) (add 1575 (c117 s h eq) (add 1578 (c119 s h eq) (add 1593 (c122 s h eq) (add 1602 (c124 s h eq) (add 1737 (c148 s h eq) (add 1746 (c150 s h eq) (add 2133 (c170 s h eq) (add 2037 (c169 s h eq) (add 1647 (c131 s h eq) (add 1650 (c133 s h eq) (add 724 (c1426 s h eq) (add 700 (c1413 s h eq) (add 688 (c1376 s h eq) (add 682 (c1332 s h eq) (add 1653 (c1184 s h eq) (add 723 (c1137 s h eq) (add 699 (c1136 s h eq) (add 687 (c1135 s h eq) (add 681 (c1134 s h eq) (add 639 (c1132 s h eq) (add 603 (c1131 s h eq) (add 591 (c1130 s h eq) (add 531 (c1129 s h eq) (add 513 (c1128 s h eq) (add 507 (c1127 s h eq) (add 489 (c1126 s h eq) (add 459 (c1125 s h eq) (add 417 (c1124 s h eq) (add 508 (c463 s h eq) (add 1569 (c1496 s h eq) (add 1641 (c831 s h eq) (add 592 (c798 s h eq) (add 1743 (c332 s h eq) (add 490 (c238 s h eq) (add 495 (c1034 s h eq) (add 1749 (c1116 s h eq) (add 676 (c1291 s h eq) (add 628 (c1 s h) (add 447 (c929 s h eq) (add 627 (c942 s h eq) (add 585 (c1036 s h eq) (add 675 (c1133 s h eq) (add 405 (c0 s h) (add 1581 (c215 s h eq) (add 1599 (c251 s h eq) (add 1605 (c287 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1499 : Cut (present s) (2^628 ||| 2^701 ||| 2^845 ||| 2^1829) (2^1557) := propagate (add 516 (c16 s h eq) (add 519 (c17 s h eq) (add 648 (c39 s h eq) (add 1419 (c114 s h eq) (add 651 (c40 s h eq) (add 534 (c20 s h eq) (add 537 (c21 s h eq) (add 540 (c22 s h eq) (add 543 (c23 s h eq) (add 678 (c41 s h eq) (add 423 (c9 s h eq) (add 552 (c24 s h eq) (add 1323 (c113 s h eq) (add 555 (c25 s h eq) (add 684 (c44 s h eq) (add 696 (c47 s h eq) (add 441 (c10 s h eq) (add 702 (c50 s h eq) (add 705 (c51 s h eq) (add 708 (c52 s h eq) (add 711 (c53 s h eq) (add 720 (c54 s h eq) (add 594 (c28 s h eq) (add 597 (c29 s h eq) (add 726 (c57 s h eq) (add 729 (c58 s h eq) (add 732 (c59 s h eq) (add 606 (c32 s h eq) (add 735 (c60 s h eq) (add 609 (c33 s h eq) (add 612 (c34 s h eq) (add 615 (c35 s h eq) (add 498 (c13 s h eq) (add 501 (c14 s h eq) (add 630 (c36 s h eq) (add 633 (c37 s h eq) (add 636 (c38 s h eq) (add 510 (c15 s h eq) (add 1575 (c117 s h eq) (add 1578 (c119 s h eq) (add 1593 (c122 s h eq) (add 1602 (c124 s h eq) (add 1737 (c148 s h eq) (add 1746 (c150 s h eq) (add 2133 (c170 s h eq) (add 2037 (c169 s h eq) (add 1647 (c131 s h eq) (add 1650 (c133 s h eq) (add 1749 (c688 s h eq) (add 1653 (c1184 s h eq) (add 723 (c1137 s h eq) (add 699 (c1136 s h eq) (add 687 (c1135 s h eq) (add 681 (c1134 s h eq) (add 639 (c1132 s h eq) (add 603 (c1131 s h eq) (add 591 (c1130 s h eq) (add 531 (c1129 s h eq) (add 513 (c1128 s h eq) (add 507 (c1127 s h eq) (add 489 (c1126 s h eq) (add 459 (c1125 s h eq) (add 417 (c1124 s h eq) (add 1569 (c1496 s h eq) (add 1641 (c831 s h eq) (add 1743 (c332 s h eq) (add 447 (c929 s h eq) (add 495 (c931 s h eq) (add 627 (c942 s h eq) (add 1599 (c976 s h eq) (add 585 (c1036 s h eq) (add 675 (c1133 s h eq) (add 405 (c0 s h) (add 1581 (c215 s h eq) (add 1605 (c287 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1500 : Cut (present s) (2^1581) (2^1654 ||| 2^1606 ||| 2^1600 ||| 2^1582 ||| 2^1558) := propagate (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1570 (c845 s h eq) (add 1750 (c896 s h eq) (add 1642 (c1260 s h eq) (add 1744 (c1261 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1501 : Cut (present s) (2^701 ||| 2^1829) (2^1557 ||| 2^1011) := propagate (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 1575 (c117 s h eq) (add 1578 (c119 s h eq) (add 1593 (c122 s h eq) (add 1602 (c124 s h eq) (add 1737 (c148 s h eq) (add 1746 (c150 s h eq) (add 2133 (c170 s h eq) (add 2037 (c169 s h eq) (add 1647 (c131 s h eq) (add 1650 (c133 s h eq) (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 1569 (c1496 s h eq) (add 803 (c965 s h eq) (add 1641 (c831 s h eq) (add 592 (c798 s h eq) (add 833 (c653 s h eq) (add 1743 (c332 s h eq) (add 490 (c238 s h eq) (add 1013 (c360 s h eq) (add 1654 (c433 s h eq) (add 508 (c463 s h eq) (add 849 (c802 s h eq) (add 1035 (c1120 s h eq) (add 851 (c1121 s h eq) (add 857 (c1122 s h eq) (add 1037 (c1123 s h eq) (add 1653 (c1184 s h eq) (add 1606 (c1187 s h eq) (add 682 (c1332 s h eq) (add 688 (c1376 s h eq) (add 700 (c1413 s h eq) (add 724 (c1426 s h eq) (add 941 (c1497 s h eq) (add 893 (c1498 s h eq) (add 845 (c5 s h) (add 843 (c266 s h eq) (add 1749 (c688 s h eq) (add 628 (c1499 s h eq) (add 676 (c1 s h) (add 1582 (c1142 s h eq) (add 831 (c1180 s h eq) (add 891 (c1181 s h eq) (add 1599 (c1183 s h eq) (add 1558 (c1185 s h eq) (add 1600 (c1186 s h eq) (add 855 (c1249 s h eq) (add 1581 (c1500 s h eq) (add 1605 (c6 s h) (add 801 (c281 s h eq) (add 939 (c624 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1502 : Cut (present s) (2^676 ||| 2^1605 ||| 2^1829) (2^1011 ||| 2^701) := propagate (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 1606 (c1143 s h eq) (add 1582 (c1142 s h eq) (add 857 (c1141 s h eq) (add 851 (c1140 s h eq) (add 677 (c1139 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 803 (c965 s h eq) (add 833 (c653 s h eq) (add 801 (c281 s h eq) (add 849 (c283 s h eq) (add 1600 (c368 s h eq) (add 1654 (c438 s h eq) (add 939 (c624 s h eq) (add 1035 (c814 s h eq) (add 1750 (c898 s h eq) (add 1558 (c1199 s h eq) (add 509 (c1209 s h eq) (add 1642 (c1272 s h eq) (add 1744 (c1273 s h eq) (add 893 (c1292 s h eq) (add 891 (c1288 s h eq) (add 1570 (c7 s h) (add 855 (c735 s h eq) (add 725 (c1232 s h eq) (add 629 (c2 s h) (add 1013 (c356 s h eq) (add 831 (c673 s h eq) (add 941 (c679 s h eq) (add 843 (c3 s h) (add 845 (c266 s h eq) (add 1037 (c1318 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1503 : Cut (present s) (2^941 ||| 2^1599 ||| 2^1829) (2^1011 ||| 2^701 ||| 2^677) := propagate (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 1035 (c248 s h eq) (add 939 (c246 s h eq) (add 849 (c245 s h eq) (add 831 (c244 s h eq) (add 801 (c243 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 855 (c276 s h eq) (add 891 (c577 s h eq) (add 629 (c679 s h eq) (add 725 (c742 s h eq) (add 843 (c3 s h) (add 509 (c2 s h) (add 0 (c1297 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1504 : Cut (present s) (2^676 ||| 2^843 ||| 2^1599 ||| 2^1829) (2^701 ||| 2^509) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 516 (c16 s h eq) (add 519 (c17 s h eq) (add 648 (c39 s h eq) (add 1419 (c114 s h eq) (add 651 (c40 s h eq) (add 534 (c20 s h eq) (add 537 (c21 s h eq) (add 540 (c22 s h eq) (add 543 (c23 s h eq) (add 678 (c41 s h eq) (add 423 (c9 s h eq) (add 552 (c24 s h eq) (add 1323 (c113 s h eq) (add 555 (c25 s h eq) (add 684 (c44 s h eq) (add 696 (c47 s h eq) (add 441 (c10 s h eq) (add 702 (c50 s h eq) (add 705 (c51 s h eq) (add 708 (c52 s h eq) (add 711 (c53 s h eq) (add 720 (c54 s h eq) (add 594 (c28 s h eq) (add 2133 (c170 s h eq) (add 597 (c29 s h eq) (add 726 (c57 s h eq) (add 729 (c58 s h eq) (add 732 (c59 s h eq) (add 606 (c32 s h eq) (add 735 (c60 s h eq) (add 609 (c33 s h eq) (add 612 (c34 s h eq) (add 615 (c35 s h eq) (add 498 (c13 s h eq) (add 2037 (c169 s h eq) (add 501 (c14 s h eq) (add 630 (c36 s h eq) (add 633 (c37 s h eq) (add 636 (c38 s h eq) (add 510 (c15 s h eq) (add 603 (c1153 s h eq) (add 585 (c1152 s h eq) (add 531 (c1151 s h eq) (add 591 (c605 s h eq) (add 495 (c254 s h eq) (add 447 (c253 s h eq) (add 417 (c252 s h eq) (add 405 (c251 s h eq) (add 723 (c1488 s h eq) (add 675 (c1156 s h eq) (add 677 (c1139 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 629 (c263 s h eq) (add 459 (c699 s h eq) (add 627 (c1154 s h eq) (add 725 (c2 s h) (add 489 (c746 s h eq) (add 513 (c747 s h eq) (add 639 (c752 s h eq) (add 681 (c754 s h eq) (add 687 (c755 s h eq) (add 699 (c756 s h eq) (add 507 (c1233 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1505 : Cut (present s) (2^676 ||| 2^1037 ||| 2^1599 ||| 2^1829) (2^1011 ||| 2^701) := propagate (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 901 (c77 s h eq) (add 904 (c78 s h eq) (add 1033 (c103 s h eq) (add 1039 (c105 s h eq) (add 1042 (c106 s h eq) (add 1045 (c107 s h eq) (add 919 (c81 s h eq) (add 1048 (c108 s h eq) (add 922 (c82 s h eq) (add 925 (c83 s h eq) (add 928 (c84 s h eq) (add 937 (c86 s h eq) (add 811 (c63 s h eq) (add 2350 (c173 s h eq) (add 814 (c64 s h eq) (add 943 (c88 s h eq) (add 946 (c89 s h eq) (add 949 (c90 s h eq) (add 952 (c91 s h eq) (add 1081 (c109 s h eq) (add 1468 (c115 s h eq) (add 1084 (c110 s h eq) (add 835 (c67 s h eq) (add 2374 (c174 s h eq) (add 838 (c68 s h eq) (add 970 (c92 s h eq) (add 847 (c70 s h eq) (add 1105 (c111 s h eq) (add 1492 (c116 s h eq) (add 1108 (c112 s h eq) (add 853 (c73 s h eq) (add 991 (c95 s h eq) (add 994 (c96 s h eq) (add 997 (c97 s h eq) (add 1000 (c98 s h eq) (add 880 (c75 s h eq) (add 1021 (c101 s h eq) (add 1015 (c99 s h eq) (add 1018 (c100 s h eq) (add 895 (c76 s h eq) (add 976 (c1301 s h eq) (add 832 (c257 s h eq) (add 1035 (c248 s h eq) (add 939 (c246 s h eq) (add 849 (c245 s h eq) (add 831 (c244 s h eq) (add 801 (c243 s h eq) (add 826 (c1146 s h eq) (add 808 (c1145 s h eq) (add 790 (c1144 s h eq) (add 855 (c278 s h eq) (add 509 (c992 s h eq) (add 802 (c1063 s h eq) (add 850 (c1066 s h eq) (add 856 (c1067 s h eq) (add 898 (c1068 s h eq) (add 916 (c1069 s h eq) (add 940 (c1070 s h eq) (add 988 (c1072 s h eq) (add 1012 (c1073 s h eq) (add 1024 (c1074 s h eq) (add 1036 (c1075 s h eq) (add 1060 (c1076 s h eq) (add 843 (c1504 s h eq) (add 891 (c3 s h) (add 874 (c1106 s h eq) (add 892 (c1107 s h eq) (add 844 (c1325 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1506 : Cut (present s) (2^893 ||| 2^1829) (2^701 ||| 2^677) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 629 (c678 s h eq) (add 725 (c741 s h eq) (add 509 (c839 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1507 : Cut (present s) (2^676 ||| 2^1599 ||| 2^1829) (2^1011 ||| 2^701) := propagate (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 677 (c1139 s h eq) (add 893 (c1506 s h eq) (add 857 (c1141 s h eq) (add 851 (c1140 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 803 (c965 s h eq) (add 833 (c653 s h eq) (add 801 (c243 s h eq) (add 831 (c244 s h eq) (add 849 (c245 s h eq) (add 939 (c246 s h eq) (add 1035 (c248 s h eq) (add 1013 (c268 s h eq) (add 941 (c1503 s h eq) (add 1037 (c1505 s h eq) (add 845 (c5 s h) (add 843 (c266 s h eq) (add 855 (c1249 s h eq) (add 629 (c686 s h eq) (add 891 (c3 s h) (add 725 (c738 s h eq) (add 509 (c835 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1508 : Cut (present s) (2^676 ||| 2^1581 ||| 2^1829) (2^1011 ||| 2^701) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 677 (c1139 s h eq) (add 893 (c1506 s h eq) (add 857 (c1141 s h eq) (add 851 (c1140 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 803 (c965 s h eq) (add 833 (c653 s h eq) (add 831 (c209 s h eq) (add 855 (c210 s h eq) (add 939 (c211 s h eq) (add 1035 (c213 s h eq) (add 629 (c1164 s h eq) (add 725 (c1290 s h eq) (add 941 (c1298 s h eq) (add 1013 (c1315 s h eq) (add 509 (c2 s h) (add 891 (c835 s h eq) (add 801 (c987 s h eq) (add 1037 (c992 s h eq) (add 845 (c5 s h) (add 843 (c266 s h eq) (add 849 (c1248 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1509 : Cut (present s) (2^1653) (2^1011) := propagate (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 831 (c550 s h eq) (add 843 (c612 s h eq) (add 939 (c626 s h eq) (add 855 (c671 s h eq) (add 849 (c979 s h eq) (add 801 (c1018 s h eq) (add 891 (c1025 s h eq) (add 1035 (c1061 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1510 : Cut (present s) (2^1749) (2^1011) := propagate (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 831 (c551 s h eq) (add 843 (c613 s h eq) (add 939 (c627 s h eq) (add 855 (c672 s h eq) (add 849 (c980 s h eq) (add 801 (c1019 s h eq) (add 891 (c1026 s h eq) (add 1035 (c1062 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1511 : Cut (present s) (2^677 ||| 2^801 ||| 2^1581 ||| 2^1829) (2^676) := propagate (add 1648 (c132 s h eq) (add 1651 (c134 s h eq) (add 1747 (c151 s h eq) (add 1738 (c149 s h eq) (add 2374 (c174 s h eq) (add 1603 (c125 s h eq) (add 1594 (c123 s h eq) (add 2350 (c173 s h eq) (add 1579 (c120 s h eq) (add 1576 (c118 s h eq) (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 1582 (c1258 s h eq) (add 1744 (c1261 s h eq) (add 1606 (c1259 s h eq) (add 1570 (c845 s h eq) (add 1654 (c436 s h eq) (add 1642 (c1260 s h eq) (add 1750 (c896 s h eq) (add 1558 (c808 s h eq) (add 1600 (c7 s h) (add 700 (c1419 s h eq) (add 508 (c464 s h eq) (add 724 (c1429 s h eq) (add 682 (c1338 s h eq) (add 592 (c798 s h eq) (add 490 (c238 s h eq) (add 628 (c1077 s h eq) (add 688 (c1392 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1512 : Cut (present s) (2^801 ||| 2^1581 ||| 2^1829) (2^701 ||| 2^676) := propagate (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 724 (c1429 s h eq) (add 941 (c1298 s h eq) (add 1744 (c1261 s h eq) (add 1642 (c1260 s h eq) (add 1606 (c1259 s h eq) (add 1582 (c1258 s h eq) (add 1750 (c896 s h eq) (add 1570 (c845 s h eq) (add 857 (c810 s h eq) (add 1654 (c436 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 803 (c965 s h eq) (add 833 (c653 s h eq) (add 508 (c464 s h eq) (add 1558 (c808 s h eq) (add 1037 (c981 s h eq) (add 509 (c987 s h eq) (add 725 (c1475 s h eq) (add 1600 (c7 s h) (add 851 (c365 s h eq) (add 1013 (c366 s h eq) (add 677 (c1511 s h eq) (add 893 (c1506 s h eq) (add 629 (c2 s h) (add 845 (c5 s h) (add 0 (c681 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1513 : Cut (present s) (2^629 ||| 2^1581 ||| 2^1829) (2^676 ||| 2^508) := propagate (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 724 (c1429 s h eq) (add 682 (c1338 s h eq) (add 1744 (c1261 s h eq) (add 1642 (c1260 s h eq) (add 1606 (c1259 s h eq) (add 1582 (c1258 s h eq) (add 1750 (c896 s h eq) (add 1570 (c845 s h eq) (add 1654 (c436 s h eq) (add 592 (c798 s h eq) (add 490 (c238 s h eq) (add 1558 (c207 s h eq) (add 628 (c918 s h eq) (add 688 (c1373 s h eq) (add 1600 (c7 s h) (add 700 (c1 s h) (add 0 (c1419 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1514 : Cut (present s) (2^891 ||| 2^1581 ||| 2^1829) (2^701 ||| 2^676) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 724 (c1429 s h eq) (add 682 (c1338 s h eq) (add 941 (c1298 s h eq) (add 1744 (c1261 s h eq) (add 1642 (c1260 s h eq) (add 1606 (c1259 s h eq) (add 1582 (c1258 s h eq) (add 1750 (c896 s h eq) (add 1570 (c845 s h eq) (add 857 (c810 s h eq) (add 1654 (c436 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 803 (c965 s h eq) (add 592 (c798 s h eq) (add 833 (c653 s h eq) (add 490 (c238 s h eq) (add 508 (c465 s h eq) (add 725 (c738 s h eq) (add 509 (c835 s h eq) (add 893 (c1031 s h eq) (add 629 (c1513 s h eq) (add 677 (c2 s h) (add 1558 (c208 s h eq) (add 851 (c689 s h eq) (add 1013 (c724 s h eq) (add 628 (c1077 s h eq) (add 1600 (c7 s h) (add 700 (c1419 s h eq) (add 688 (c1 s h) (add 1037 (c1380 s h eq) (add 845 (c1396 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1515 : Cut (present s) (2^1829) (2^724 ||| 2^701 ||| 2^700 ||| 2^682 ||| 2^677 ||| 2^676 ||| 2^629 ||| 2^628 ||| 2^508) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 592 (c798 s h eq) (add 490 (c238 s h eq) (add 725 (c1475 s h eq) (add 688 (c1 s h) (add 509 (c2 s h) (add 0 (c1371 s h eq) (nil (present s)))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1516 : Cut (present s) (2^1581 ||| 2^1829) (2^1011 ||| 2^843 ||| 2^701) := propagate (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 901 (c77 s h eq) (add 904 (c78 s h eq) (add 1033 (c103 s h eq) (add 1039 (c105 s h eq) (add 1042 (c106 s h eq) (add 1045 (c107 s h eq) (add 919 (c81 s h eq) (add 1048 (c108 s h eq) (add 922 (c82 s h eq) (add 925 (c83 s h eq) (add 928 (c84 s h eq) (add 937 (c86 s h eq) (add 811 (c63 s h eq) (add 2350 (c173 s h eq) (add 814 (c64 s h eq) (add 943 (c88 s h eq) (add 946 (c89 s h eq) (add 949 (c90 s h eq) (add 952 (c91 s h eq) (add 1081 (c109 s h eq) (add 1468 (c115 s h eq) (add 1084 (c110 s h eq) (add 835 (c67 s h eq) (add 2374 (c174 s h eq) (add 838 (c68 s h eq) (add 970 (c92 s h eq) (add 847 (c70 s h eq) (add 1105 (c111 s h eq) (add 1492 (c116 s h eq) (add 1108 (c112 s h eq) (add 853 (c73 s h eq) (add 991 (c95 s h eq) (add 994 (c96 s h eq) (add 997 (c97 s h eq) (add 1000 (c98 s h eq) (add 880 (c75 s h eq) (add 1021 (c101 s h eq) (add 1015 (c99 s h eq) (add 1018 (c100 s h eq) (add 895 (c76 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 803 (c965 s h eq) (add 833 (c653 s h eq) (add 831 (c209 s h eq) (add 855 (c210 s h eq) (add 939 (c211 s h eq) (add 1035 (c213 s h eq) (add 790 (c219 s h eq) (add 808 (c220 s h eq) (add 826 (c221 s h eq) (add 832 (c222 s h eq) (add 856 (c223 s h eq) (add 1654 (c436 s h eq) (add 857 (c810 s h eq) (add 1582 (c1258 s h eq) (add 1606 (c1259 s h eq) (add 941 (c1298 s h eq) (add 682 (c1338 s h eq) (add 724 (c1429 s h eq) (add 676 (c1508 s h eq) (add 801 (c1512 s h eq) (add 891 (c1514 s h eq) (add 849 (c3 s h) (add 1600 (c363 s h eq) (add 898 (c545 s h eq) (add 1013 (c594 s h eq) (add 851 (c805 s h eq) (add 893 (c806 s h eq) (add 1037 (c807 s h eq) (add 802 (c1012 s h eq) (add 1024 (c1015 s h eq) (add 850 (c1237 s h eq) (add 874 (c1239 s h eq) (add 892 (c1240 s h eq) (add 940 (c1242 s h eq) (add 1012 (c1245 s h eq) (add 1036 (c1246 s h eq) (add 1558 (c1500 s h eq) (add 845 (c5 s h) (add 916 (c345 s h eq) (add 700 (c1416 s h eq) (add 628 (c975 s h eq) (add 629 (c207 s h eq) (add 677 (c208 s h eq) (add 844 (c344 s h eq) (add 508 (c1515 s h eq) (add 509 (c460 s h eq) (add 976 (c536 s h eq) (add 988 (c537 s h eq) (add 725 (c2 s h) (add 1060 (c4 s h) (add 0 (c1247 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1517 : Cut (present s) (2^508 ||| 2^1599 ||| 2^1829) (2^1011 ||| 2^843 ||| 2^701 ||| 2^677) := propagate (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 893 (c1506 s h eq) (add 1013 (c268 s h eq) (add 851 (c250 s h eq) (add 1035 (c248 s h eq) (add 939 (c246 s h eq) (add 849 (c245 s h eq) (add 831 (c244 s h eq) (add 801 (c243 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 509 (c460 s h eq) (add 891 (c465 s h eq) (add 855 (c3 s h) (add 725 (c271 s h eq) (add 857 (c274 s h eq) (add 629 (c2 s h) (add 845 (c1443 s h eq) (add 0 (c686 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1518 : Cut (present s) (2^629 ||| 2^1829) (2^1750 ||| 2^1654 ||| 2^1606 ||| 2^1600 ||| 2^724 ||| 2^676 ||| 2^508) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 592 (c798 s h eq) (add 490 (c238 s h eq) (add 1582 (c680 s h eq) (add 1744 (c683 s h eq) (add 628 (c918 s h eq) (add 682 (c1329 s h eq) (add 688 (c1373 s h eq) (add 700 (c1 s h) (add 1558 (c1416 s h eq) (add 1570 (c1417 s h eq) (add 1642 (c1421 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1519 : Cut (present s) (2^1599 ||| 2^1829) (2^941 ||| 2^724 ||| 2^701 ||| 2^677 ||| 2^676 ||| 2^508) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 893 (c1506 s h eq) (add 1606 (c969 s h eq) (add 1750 (c897 s h eq) (add 1654 (c437 s h eq) (add 1600 (c367 s h eq) (add 1013 (c268 s h eq) (add 851 (c250 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 803 (c965 s h eq) (add 592 (c798 s h eq) (add 833 (c653 s h eq) (add 490 (c238 s h eq) (add 725 (c1475 s h eq) (add 629 (c1518 s h eq) (add 509 (c2 s h) (add 857 (c991 s h eq) (add 1037 (c992 s h eq) (add 682 (c1328 s h eq) (add 688 (c1371 s h eq) (add 700 (c1412 s h eq) (add 845 (c5 s h) (add 628 (c1 s h) (add 0 (c976 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1520 : Cut (present s) (2^724 ||| 2^1599) 0 := propagate (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1606 (c969 s h eq) (add 1750 (c897 s h eq) (add 1654 (c437 s h eq) (add 1600 (c367 s h eq) (add 1558 (c1430 s h eq) (add 1570 (c1431 s h eq) (add 1582 (c1432 s h eq) (add 1642 (c1435 s h eq) (add 1744 (c1437 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1521 : Cut (present s) (2^1599 ||| 2^1829) (2^1011 ||| 2^843 ||| 2^701 ||| 2^677) := propagate (add 724 (c1520 s h eq) (add 676 (c1507 s h eq) (add 941 (c1503 s h eq) (add 508 (c1517 s h eq) (add 0 (c1519 s h eq) (nil (present s))))))) (by decide +kernel)
include s h eq in
private theorem c1522 : Cut (present s) (2^677 ||| 2^1744 ||| 2^1829) (2^724 ||| 2^682 ||| 2^676 ||| 2^508) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 592 (c798 s h eq) (add 490 (c238 s h eq) (add 628 (c970 s h eq) (add 688 (c1402 s h eq) (add 700 (c1423 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1523 : Cut (present s) (2^677 ||| 2^1599 ||| 2^1642 ||| 2^1829) (2^941 ||| 2^676 ||| 2^508) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 682 (c1358 s h eq) (add 857 (c690 s h eq) (add 724 (c1520 s h eq) (add 1013 (c268 s h eq) (add 851 (c250 s h eq) (add 803 (c965 s h eq) (add 592 (c798 s h eq) (add 833 (c653 s h eq) (add 490 (c238 s h eq) (add 893 (c1113 s h eq) (add 688 (c1401 s h eq) (add 700 (c1421 s h eq) (add 628 (c1 s h) (add 845 (c976 s h eq) (add 1037 (c1445 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1524 : Cut (present s) (2^1570) (2^1035 ||| 2^1011 ||| 2^939 ||| 2^849 ||| 2^843 ||| 2^831 ||| 2^801) := propagate (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 855 (c735 s h eq) (add 891 (c736 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1525 : Cut (present s) (2^677 ||| 2^855 ||| 2^1829) (2^1013 ||| 2^941 ||| 2^851) := propagate (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 857 (c690 s h eq) (add 803 (c965 s h eq) (add 833 (c653 s h eq) (add 893 (c275 s h eq) (add 1037 (c278 s h eq) (add 845 (c716 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1526 : Cut (present s) (2^891 ||| 2^1037 ||| 2^1599) (2^916) := propagate (add 901 (c77 s h eq) (add 904 (c78 s h eq) (add 1033 (c103 s h eq) (add 1039 (c105 s h eq) (add 1042 (c106 s h eq) (add 1045 (c107 s h eq) (add 919 (c81 s h eq) (add 1048 (c108 s h eq) (add 922 (c82 s h eq) (add 925 (c83 s h eq) (add 928 (c84 s h eq) (add 937 (c86 s h eq) (add 811 (c63 s h eq) (add 2350 (c173 s h eq) (add 814 (c64 s h eq) (add 943 (c88 s h eq) (add 946 (c89 s h eq) (add 949 (c90 s h eq) (add 952 (c91 s h eq) (add 1081 (c109 s h eq) (add 1468 (c115 s h eq) (add 1084 (c110 s h eq) (add 835 (c67 s h eq) (add 2374 (c174 s h eq) (add 838 (c68 s h eq) (add 970 (c92 s h eq) (add 847 (c70 s h eq) (add 1105 (c111 s h eq) (add 1492 (c116 s h eq) (add 1108 (c112 s h eq) (add 853 (c73 s h eq) (add 991 (c95 s h eq) (add 994 (c96 s h eq) (add 997 (c97 s h eq) (add 1000 (c98 s h eq) (add 880 (c75 s h eq) (add 1021 (c101 s h eq) (add 1015 (c99 s h eq) (add 1018 (c100 s h eq) (add 895 (c76 s h eq) (add 1060 (c1326 s h eq) (add 940 (c1108 s h eq) (add 892 (c1107 s h eq) (add 874 (c1106 s h eq) (add 850 (c1105 s h eq) (add 826 (c1097 s h eq) (add 898 (c547 s h eq) (add 976 (c1301 s h eq) (add 832 (c257 s h eq) (add 808 (c256 s h eq) (add 790 (c255 s h eq) (add 802 (c1063 s h eq) (add 856 (c1067 s h eq) (add 988 (c1072 s h eq) (add 1012 (c1073 s h eq) (add 1024 (c1074 s h eq) (add 1036 (c1075 s h eq) (add 844 (c1325 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1527 : Cut (present s) (2^677 ||| 2^1599 ||| 2^1829) (2^1011 ||| 2^941 ||| 2^843 ||| 2^676 ||| 2^508) := propagate (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 724 (c1520 s h eq) (add 682 (c1358 s h eq) (add 1744 (c1522 s h eq) (add 801 (c243 s h eq) (add 831 (c244 s h eq) (add 849 (c245 s h eq) (add 939 (c246 s h eq) (add 1035 (c248 s h eq) (add 1570 (c1524 s h eq) (add 1582 (c691 s h eq) (add 857 (c690 s h eq) (add 1606 (c969 s h eq) (add 1750 (c897 s h eq) (add 1654 (c437 s h eq) (add 1600 (c367 s h eq) (add 1013 (c268 s h eq) (add 851 (c250 s h eq) (add 803 (c965 s h eq) (add 592 (c798 s h eq) (add 833 (c653 s h eq) (add 490 (c238 s h eq) (add 1642 (c1523 s h eq) (add 1558 (c7 s h) (add 916 (c345 s h eq) (add 700 (c1416 s h eq) (add 855 (c1525 s h eq) (add 891 (c3 s h) (add 893 (c1031 s h eq) (add 1037 (c1526 s h eq) (add 845 (c5 s h) (add 688 (c1396 s h eq) (add 628 (c976 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1528 : Cut (present s) (2^941) (2^1035 ||| 2^1011 ||| 2^939 ||| 2^849 ||| 2^843 ||| 2^831 ||| 2^801) := propagate (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 855 (c276 s h eq) (add 891 (c577 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1529 : Cut (present s) (2^1829) (2^1605 ||| 2^1557 ||| 2^1011 ||| 2^843) := propagate (add 1575 (c117 s h eq) (add 1578 (c119 s h eq) (add 1593 (c122 s h eq) (add 1602 (c124 s h eq) (add 1737 (c148 s h eq) (add 1746 (c150 s h eq) (add 2133 (c170 s h eq) (add 2037 (c169 s h eq) (add 1647 (c131 s h eq) (add 1650 (c133 s h eq) (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 1749 (c1510 s h eq) (add 1653 (c1509 s h eq) (add 701 (c1501 s h eq) (add 1569 (c1496 s h eq) (add 1641 (c831 s h eq) (add 1743 (c332 s h eq) (add 1581 (c1516 s h eq) (add 1599 (c6 s h) (add 801 (c243 s h eq) (add 831 (c244 s h eq) (add 849 (c245 s h eq) (add 939 (c246 s h eq) (add 1035 (c248 s h eq) (add 851 (c250 s h eq) (add 1013 (c268 s h eq) (add 676 (c1507 s h eq) (add 677 (c1521 s h eq) (add 941 (c1528 s h eq) (add 855 (c1525 s h eq) (add 508 (c1527 s h eq) (add 891 (c3 s h) (add 0 (c465 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1530 : Cut (present s) (2^677 ||| 2^1599 ||| 2^1829) (2^941 ||| 2^688 ||| 2^682 ||| 2^676 ||| 2^628 ||| 2^508) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1582 (c691 s h eq) (add 724 (c1520 s h eq) (add 1606 (c969 s h eq) (add 1750 (c897 s h eq) (add 1654 (c437 s h eq) (add 1600 (c367 s h eq) (add 592 (c798 s h eq) (add 490 (c238 s h eq) (add 1642 (c1523 s h eq) (add 1744 (c1522 s h eq) (add 700 (c1 s h) (add 1558 (c1416 s h eq) (add 1570 (c1417 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1531 : Cut (present s) (2^677 ||| 2^843 ||| 2^1599 ||| 2^1829) (2^941 ||| 2^676) := propagate (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 628 (c968 s h eq) (add 1013 (c268 s h eq) (add 851 (c250 s h eq) (add 845 (c266 s h eq) (add 803 (c965 s h eq) (add 833 (c653 s h eq) (add 857 (c690 s h eq) (add 682 (c1354 s h eq) (add 688 (c1393 s h eq) (add 508 (c1530 s h eq) (add 893 (c468 s h eq) (add 1037 (c490 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1532 : Cut (present s) (2^843 ||| 2^1599 ||| 2^1829) (2^941 ||| 2^701 ||| 2^676) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 629 (c263 s h eq) (add 724 (c1520 s h eq) (add 1013 (c268 s h eq) (add 851 (c250 s h eq) (add 845 (c266 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 803 (c965 s h eq) (add 833 (c653 s h eq) (add 677 (c1531 s h eq) (add 893 (c1506 s h eq) (add 508 (c1519 s h eq) (add 509 (c460 s h eq) (add 1037 (c490 s h eq) (add 725 (c2 s h) (add 857 (c5 s h) (add 0 (c740 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1533 : Cut (present s) (2^843 ||| 2^1599 ||| 2^1829) (2^1011 ||| 2^701) := propagate (add 901 (c77 s h eq) (add 904 (c78 s h eq) (add 1033 (c103 s h eq) (add 1039 (c105 s h eq) (add 1042 (c106 s h eq) (add 1045 (c107 s h eq) (add 919 (c81 s h eq) (add 1048 (c108 s h eq) (add 922 (c82 s h eq) (add 925 (c83 s h eq) (add 928 (c84 s h eq) (add 937 (c86 s h eq) (add 811 (c63 s h eq) (add 814 (c64 s h eq) (add 943 (c88 s h eq) (add 946 (c89 s h eq) (add 949 (c90 s h eq) (add 952 (c91 s h eq) (add 1081 (c109 s h eq) (add 1084 (c110 s h eq) (add 835 (c67 s h eq) (add 838 (c68 s h eq) (add 970 (c92 s h eq) (add 847 (c70 s h eq) (add 1105 (c111 s h eq) (add 1108 (c112 s h eq) (add 853 (c73 s h eq) (add 991 (c95 s h eq) (add 994 (c96 s h eq) (add 997 (c97 s h eq) (add 1000 (c98 s h eq) (add 880 (c75 s h eq) (add 1021 (c101 s h eq) (add 1015 (c99 s h eq) (add 1018 (c100 s h eq) (add 895 (c76 s h eq) (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 844 (c617 s h eq) (add 592 (c798 s h eq) (add 490 (c238 s h eq) (add 790 (c255 s h eq) (add 808 (c256 s h eq) (add 832 (c257 s h eq) (add 1600 (c367 s h eq) (add 1654 (c437 s h eq) (add 1750 (c897 s h eq) (add 1606 (c969 s h eq) (add 976 (c1301 s h eq) (add 676 (c1507 s h eq) (add 724 (c1520 s h eq) (add 628 (c968 s h eq) (add 941 (c1532 s h eq) (add 802 (c580 s h eq) (add 850 (c583 s h eq) (add 856 (c584 s h eq) (add 874 (c585 s h eq) (add 892 (c586 s h eq) (add 898 (c587 s h eq) (add 916 (c588 s h eq) (add 940 (c589 s h eq) (add 988 (c590 s h eq) (add 1024 (c591 s h eq) (add 1036 (c592 s h eq) (add 1060 (c593 s h eq) (add 1582 (c1299 s h eq) (add 682 (c1337 s h eq) (add 677 (c1503 s h eq) (add 1012 (c1300 s h eq) (add 1558 (c267 s h eq) (add 508 (c575 s h eq) (add 826 (c4 s h) (add 688 (c1393 s h eq) (add 1744 (c1522 s h eq) (add 700 (c1 s h) (add 1570 (c852 s h eq) (add 1642 (c1421 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1534 : Cut (present s) (2^677 ||| 2^843 ||| 2^1581 ||| 2^1829) (2^676) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 724 (c1429 s h eq) (add 682 (c1338 s h eq) (add 941 (c1298 s h eq) (add 1606 (c1259 s h eq) (add 1582 (c1258 s h eq) (add 857 (c810 s h eq) (add 1654 (c436 s h eq) (add 845 (c266 s h eq) (add 803 (c965 s h eq) (add 592 (c798 s h eq) (add 833 (c653 s h eq) (add 490 (c238 s h eq) (add 851 (c689 s h eq) (add 1013 (c724 s h eq) (add 628 (c1077 s h eq) (add 688 (c1393 s h eq) (add 1558 (c208 s h eq) (add 1600 (c1500 s h eq) (add 700 (c1419 s h eq) (add 508 (c1 s h) (add 893 (c468 s h eq) (add 1037 (c490 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1535 : Cut (present s) (2^1013 ||| 2^1581) 0 := propagate (add 1606 (c1259 s h eq) (add 1582 (c1258 s h eq) (add 1654 (c436 s h eq) (add 1600 (c366 s h eq) (add 1558 (c609 s h eq) (add 0 (c1500 s h eq) (nil (present s)))))))) (by decide +kernel)
include s h eq in
private theorem c1536 : Cut (present s) (2^843 ||| 2^1600 ||| 2^1829) (2^1013 ||| 2^941 ||| 2^857 ||| 2^724 ||| 2^701 ||| 2^682 ||| 2^677 ||| 2^676) := propagate (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 893 (c1506 s h eq) (add 845 (c266 s h eq) (add 803 (c965 s h eq) (add 833 (c653 s h eq) (add 851 (c365 s h eq) (add 629 (c399 s h eq) (add 700 (c1419 s h eq) (add 628 (c1081 s h eq) (add 1037 (c5 s h) (add 508 (c1515 s h eq) (add 0 (c490 s h eq) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1537 : Cut (present s) (2^1829) (2^1605 ||| 2^1557 ||| 2^1011) := propagate (add 1575 (c117 s h eq) (add 1578 (c119 s h eq) (add 1593 (c122 s h eq) (add 1602 (c124 s h eq) (add 1737 (c148 s h eq) (add 1746 (c150 s h eq) (add 2133 (c170 s h eq) (add 2037 (c169 s h eq) (add 1647 (c131 s h eq) (add 1650 (c133 s h eq) (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 1749 (c1510 s h eq) (add 1653 (c1509 s h eq) (add 701 (c1501 s h eq) (add 1569 (c1496 s h eq) (add 803 (c965 s h eq) (add 1641 (c831 s h eq) (add 833 (c653 s h eq) (add 1743 (c332 s h eq) (add 843 (c1529 s h eq) (add 845 (c266 s h eq) (add 1599 (c1533 s h eq) (add 1581 (c6 s h) (add 1654 (c436 s h eq) (add 857 (c810 s h eq) (add 1582 (c1258 s h eq) (add 1606 (c1259 s h eq) (add 941 (c1298 s h eq) (add 682 (c1338 s h eq) (add 724 (c1429 s h eq) (add 676 (c1508 s h eq) (add 677 (c1534 s h eq) (add 893 (c1506 s h eq) (add 1013 (c1535 s h eq) (add 1600 (c1536 s h eq) (add 1558 (c1500 s h eq) (add 1037 (c800 s h eq) (add 629 (c207 s h eq) (add 851 (c5 s h) (add 0 (c1479 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1538 : Cut (present s) (2^1558 ||| 2^1605 ||| 2^1829) (2^701 ||| 2^676) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 1606 (c1271 s h eq) (add 1750 (c898 s h eq) (add 1654 (c438 s h eq) (add 1600 (c368 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 724 (c1430 s h eq) (add 509 (c279 s h eq) (add 508 (c526 s h eq) (add 677 (c280 s h eq) (add 725 (c1475 s h eq) (add 629 (c1518 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1539 : Cut (present s) (2^509 ||| 2^1570 ||| 2^1829) (2^941 ||| 2^851) := propagate (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 893 (c844 s h eq) (add 857 (c843 s h eq) (add 803 (c965 s h eq) (add 833 (c653 s h eq) (add 1013 (c354 s h eq) (add 1037 (c992 s h eq) (add 845 (c994 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1540 : Cut (present s) (2^725 ||| 2^1829) (2^724 ||| 2^676 ||| 2^603 ||| 2^591 ||| 2^585 ||| 2^531 ||| 2^495 ||| 2^489 ||| 2^417 ||| 2^405) := propagate (add 516 (c16 s h eq) (add 519 (c17 s h eq) (add 648 (c39 s h eq) (add 1419 (c114 s h eq) (add 651 (c40 s h eq) (add 534 (c20 s h eq) (add 537 (c21 s h eq) (add 540 (c22 s h eq) (add 543 (c23 s h eq) (add 678 (c41 s h eq) (add 423 (c9 s h eq) (add 552 (c24 s h eq) (add 1323 (c113 s h eq) (add 555 (c25 s h eq) (add 684 (c44 s h eq) (add 696 (c47 s h eq) (add 441 (c10 s h eq) (add 702 (c50 s h eq) (add 705 (c51 s h eq) (add 708 (c52 s h eq) (add 711 (c53 s h eq) (add 720 (c54 s h eq) (add 594 (c28 s h eq) (add 2133 (c170 s h eq) (add 597 (c29 s h eq) (add 726 (c57 s h eq) (add 729 (c58 s h eq) (add 732 (c59 s h eq) (add 606 (c32 s h eq) (add 735 (c60 s h eq) (add 609 (c33 s h eq) (add 612 (c34 s h eq) (add 615 (c35 s h eq) (add 498 (c13 s h eq) (add 2037 (c169 s h eq) (add 501 (c14 s h eq) (add 630 (c36 s h eq) (add 633 (c37 s h eq) (add 636 (c38 s h eq) (add 510 (c15 s h eq) (add 447 (c744 s h eq) (add 459 (c745 s h eq) (add 513 (c747 s h eq) (add 627 (c751 s h eq) (add 639 (c752 s h eq) (add 681 (c754 s h eq) (add 687 (c755 s h eq) (add 699 (c756 s h eq) (add 723 (c757 s h eq) (add 508 (c1475 s h eq) (add 675 (c1480 s h eq) (add 507 (c474 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1541 : Cut (present s) (2^629 ||| 2^1570 ||| 2^1829) (2^1750 ||| 2^1654 ||| 2^1606 ||| 2^1600 ||| 2^1035 ||| 2^1011 ||| 2^939 ||| 2^849 ||| 2^801 ||| 2^676) := propagate (add 724 (c1431 s h eq) (add 831 (c673 s h eq) (add 508 (c1518 s h eq) (add 843 (c1524 s h eq) (add 0 (c702 s h eq) (nil (present s))))))) (by decide +kernel)
include s h eq in
private theorem c1542 : Cut (present s) (2^677 ||| 2^843 ||| 2^1829) (2^941 ||| 2^893 ||| 2^857 ||| 2^851 ||| 2^724 ||| 2^700 ||| 2^688 ||| 2^676 ||| 2^508) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 803 (c965 s h eq) (add 592 (c798 s h eq) (add 833 (c653 s h eq) (add 490 (c238 s h eq) (add 845 (c266 s h eq) (add 682 (c1354 s h eq) (add 628 (c1 s h) (add 1013 (c926 s h eq) (add 1037 (c1445 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1543 : Cut (present s) (2^1605 ||| 2^1829) (2^1011 ||| 2^941 ||| 2^701) := propagate (add 1648 (c132 s h eq) (add 1651 (c134 s h eq) (add 1747 (c151 s h eq) (add 1738 (c149 s h eq) (add 2374 (c174 s h eq) (add 1603 (c125 s h eq) (add 1594 (c123 s h eq) (add 2350 (c173 s h eq) (add 1579 (c120 s h eq) (add 1576 (c118 s h eq) (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 801 (c281 s h eq) (add 849 (c283 s h eq) (add 1600 (c368 s h eq) (add 1654 (c438 s h eq) (add 939 (c624 s h eq) (add 1035 (c814 s h eq) (add 1750 (c898 s h eq) (add 1606 (c1271 s h eq) (add 676 (c1502 s h eq) (add 1582 (c1270 s h eq) (add 1642 (c1272 s h eq) (add 1744 (c1273 s h eq) (add 1558 (c1538 s h eq) (add 1570 (c7 s h) (add 629 (c1541 s h eq) (add 405 (c287 s h eq) (add 417 (c288 s h eq) (add 495 (c289 s h eq) (add 531 (c290 s h eq) (add 585 (c291 s h eq) (add 591 (c292 s h eq) (add 603 (c293 s h eq) (add 489 (c849 s h eq) (add 724 (c1431 s h eq) (add 725 (c1540 s h eq) (add 700 (c1417 s h eq) (add 893 (c844 s h eq) (add 857 (c843 s h eq) (add 688 (c1381 s h eq) (add 851 (c286 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 592 (c798 s h eq) (add 490 (c238 s h eq) (add 509 (c1539 s h eq) (add 677 (c2 s h) (add 508 (c697 s h eq) (add 843 (c1542 s h eq) (add 831 (c1524 s h eq) (add 628 (c922 s h eq) (add 682 (c1353 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1544 : Cut (present s) (2^1829) (2^1557 ||| 2^1011) := propagate (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 592 (c798 s h eq) (add 490 (c238 s h eq) (add 701 (c1501 s h eq) (add 1605 (c1537 s h eq) (add 801 (c281 s h eq) (add 849 (c283 s h eq) (add 1600 (c368 s h eq) (add 1654 (c438 s h eq) (add 939 (c624 s h eq) (add 1035 (c814 s h eq) (add 1750 (c898 s h eq) (add 1582 (c1270 s h eq) (add 1606 (c1271 s h eq) (add 1642 (c1272 s h eq) (add 1744 (c1273 s h eq) (add 688 (c1381 s h eq) (add 676 (c1502 s h eq) (add 1558 (c1538 s h eq) (add 1570 (c7 s h) (add 700 (c1417 s h eq) (add 724 (c1431 s h eq) (add 941 (c1543 s h eq) (add 831 (c574 s h eq) (add 628 (c925 s h eq) (add 682 (c1337 s h eq) (add 843 (c1528 s h eq) (add 508 (c575 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1545 : Cut (present s) (2^1011 ||| 2^1570 ||| 2^1605 ||| 2^1829) (2^676) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 857 (c843 s h eq) (add 893 (c844 s h eq) (add 790 (c294 s h eq) (add 802 (c295 s h eq) (add 826 (c720 s h eq) (add 851 (c286 s h eq) (add 874 (c854 s h eq) (add 845 (c1454 s h eq) (add 509 (c994 s h eq) (add 508 (c665 s h eq) (add 724 (c1431 s h eq) (add 700 (c1417 s h eq) (add 489 (c849 s h eq) (add 688 (c1381 s h eq) (add 603 (c293 s h eq) (add 591 (c292 s h eq) (add 628 (c941 s h eq) (add 585 (c571 s h eq) (add 531 (c570 s h eq) (add 495 (c568 s h eq) (add 417 (c565 s h eq) (add 405 (c564 s h eq) (add 701 (c353 s h eq) (add 629 (c351 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 592 (c798 s h eq) (add 490 (c238 s h eq) (add 725 (c1540 s h eq) (add 682 (c1 s h) (add 677 (c2 s h) (add 0 (c1357 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1546 : Cut (present s) (2^1011 ||| 2^1570 ||| 2^1605 ||| 2^1829) 0 := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 802 (c295 s h eq) (add 790 (c294 s h eq) (add 851 (c286 s h eq) (add 826 (c720 s h eq) (add 701 (c353 s h eq) (add 629 (c351 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 857 (c843 s h eq) (add 893 (c844 s h eq) (add 874 (c854 s h eq) (add 845 (c1454 s h eq) (add 509 (c994 s h eq) (add 676 (c1545 s h eq) (add 677 (c1139 s h eq) (add 725 (c1228 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1547 : Cut (present s) (2^1011 ||| 2^1605 ||| 2^1829) 0 := propagate (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1600 (c382 s h eq) (add 701 (c353 s h eq) (add 1654 (c438 s h eq) (add 1750 (c898 s h eq) (add 1582 (c1270 s h eq) (add 1606 (c1271 s h eq) (add 1642 (c1272 s h eq) (add 1744 (c1273 s h eq) (add 1570 (c1546 s h eq) (add 1558 (c7 s h) (add 676 (c1199 s h eq) (add 0 (c1538 s h eq) (nil (present s)))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1548 : Cut (present s) (2^1829) (2^1557) := propagate (add 1575 (c117 s h eq) (add 1578 (c119 s h eq) (add 1593 (c122 s h eq) (add 1602 (c124 s h eq) (add 1737 (c148 s h eq) (add 1746 (c150 s h eq) (add 2133 (c170 s h eq) (add 2037 (c169 s h eq) (add 1647 (c131 s h eq) (add 1650 (c133 s h eq) (add 1569 (c1496 s h eq) (add 1641 (c831 s h eq) (add 1743 (c332 s h eq) (add 1011 (c1544 s h eq) (add 1599 (c247 s h eq) (add 1600 (c382 s h eq) (add 1653 (c561 s h eq) (add 1749 (c563 s h eq) (add 1605 (c1547 s h eq) (add 1581 (c6 s h) (add 1558 (c212 s h eq) (add 1654 (c436 s h eq) (add 1582 (c1258 s h eq) (add 1606 (c1259 s h eq) (add 0 (c1500 s h eq) (nil (present s))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1549 : Cut (present s) (2^1011 ||| 2^1744 ||| 2^1829) (2^676) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 628 (c941 s h eq) (add 701 (c353 s h eq) (add 629 (c351 s h eq) (add 1557 (c1548 s h eq) (add 725 (c1442 s h eq) (add 724 (c1427 s h eq) (add 700 (c1415 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 677 (c723 s h eq) (add 682 (c1361 s h eq) (add 509 (c2 s h) (add 508 (c1515 s h eq) (add 0 (c460 s h eq) (nil (present s)))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1550 : Cut (present s) (2^1011 ||| 2^1642 ||| 2^1829) 0 := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 701 (c353 s h eq) (add 629 (c351 s h eq) (add 1557 (c1548 s h eq) (add 725 (c1442 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 509 (c996 s h eq) (add 677 (c1446 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1551 : Cut (present s) (2^1011 ||| 2^1744 ||| 2^1829) 0 := propagate (add 676 (c1275 s h eq) (add 0 (c1549 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1552 : Cut (present s) (2^1011 ||| 2^1829) (2^682 ||| 2^677 ||| 2^676) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 628 (c941 s h eq) (add 701 (c353 s h eq) (add 629 (c351 s h eq) (add 1557 (c1548 s h eq) (add 725 (c1442 s h eq) (add 724 (c1427 s h eq) (add 700 (c1415 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 509 (c2 s h) (add 508 (c1515 s h eq) (add 0 (c460 s h eq) (nil (present s)))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1553 : Cut (present s) (2^677 ||| 2^1011 ||| 2^1750 ||| 2^1829) 0 := propagate (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 874 (c1324 s h eq) (add 1557 (c1548 s h eq) (add 893 (c1117 s h eq) (add 845 (c1103 s h eq) (add 790 (c902 s h eq) (add 1037 (c985 s h eq) (add 826 (c720 s h eq) (add 1013 (c595 s h eq) (add 803 (c965 s h eq) (add 833 (c653 s h eq) (add 851 (c689 s h eq) (add 857 (c690 s h eq) (add 802 (c1454 s h eq) (add 941 (c5 s h) (add 0 (c580 s h eq) (nil (present s))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1554 : Cut (present s) (2^1011 ||| 2^1750 ||| 2^1829) 0 := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 701 (c353 s h eq) (add 629 (c351 s h eq) (add 1557 (c1548 s h eq) (add 725 (c1442 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 845 (c1103 s h eq) (add 682 (c1341 s h eq) (add 677 (c1553 s h eq) (add 509 (c2 s h) (add 676 (c1552 s h eq) (add 0 (c1456 s h eq) (nil (present s)))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1555 : Cut (present s) (2^676 ||| 2^1011 ||| 2^1570 ||| 2^1829) 0 := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 874 (c854 s h eq) (add 802 (c851 s h eq) (add 790 (c850 s h eq) (add 893 (c844 s h eq) (add 857 (c843 s h eq) (add 826 (c720 s h eq) (add 701 (c353 s h eq) (add 629 (c351 s h eq) (add 1557 (c1548 s h eq) (add 725 (c1442 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 677 (c1139 s h eq) (add 851 (c1140 s h eq) (add 509 (c2 s h) (add 845 (c1454 s h eq) (add 0 (c994 s h eq) (nil (present s))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1556 : Cut (present s) (2^1011 ||| 2^1829) (2^677 ||| 2^676) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 701 (c353 s h eq) (add 629 (c351 s h eq) (add 1557 (c1548 s h eq) (add 725 (c1442 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 509 (c2 s h) (add 682 (c1552 s h eq) (add 0 (c1328 s h eq) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1557 : Cut (present s) (2^1011 ||| 2^1570 ||| 2^1829) 0 := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 628 (c941 s h eq) (add 1557 (c1548 s h eq) (add 724 (c1427 s h eq) (add 700 (c1415 s h eq) (add 592 (c798 s h eq) (add 490 (c238 s h eq) (add 676 (c1555 s h eq) (add 677 (c1556 s h eq) (add 845 (c1451 s h eq) (add 688 (c1400 s h eq) (add 508 (c665 s h eq) (add 682 (c1357 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1558 : Cut (present s) (2^1011 ||| 2^1582 ||| 2^1829) 0 := propagate (add 628 (c941 s h eq) (add 701 (c353 s h eq) (add 629 (c351 s h eq) (add 1557 (c1548 s h eq) (add 724 (c1427 s h eq) (add 700 (c1415 s h eq) (add 508 (c469 s h eq) (add 677 (c691 s h eq) (add 676 (c1142 s h eq) (add 682 (c1340 s h eq) (add 0 (c1515 s h eq) (nil (present s))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1559 : Cut (present s) (2^1011 ||| 2^1829) 0 := propagate (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 1557 (c1548 s h eq) (add 725 (c1442 s h eq) (add 1558 (c198 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 629 (c351 s h eq) (add 701 (c353 s h eq) (add 1600 (c382 s h eq) (add 1654 (c713 s h eq) (add 1642 (c1550 s h eq) (add 1744 (c1551 s h eq) (add 1750 (c1554 s h eq) (add 1570 (c1557 s h eq) (add 1582 (c1558 s h eq) (add 1606 (c7 s h) (add 677 (c692 s h eq) (add 509 (c995 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1560 : Cut (present s) (2^1606 ||| 2^1829) (2^677) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 1557 (c1548 s h eq) (add 725 (c1442 s h eq) (add 724 (c1427 s h eq) (add 700 (c1415 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 592 (c798 s h eq) (add 490 (c238 s h eq) (add 508 (c470 s h eq) (add 628 (c928 s h eq) (add 509 (c995 s h eq) (add 676 (c1143 s h eq) (add 701 (c1187 s h eq) (add 688 (c1382 s h eq) (add 629 (c2 s h) (add 682 (c1 s h) (add 0 (c1329 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1561 : Cut (present s) (2^508 ||| 2^629 ||| 2^1829) (2^1750 ||| 2^1606 ||| 2^1570 ||| 2^893) := propagate (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1744 (c683 s h eq) (add 1582 (c680 s h eq) (add 941 (c679 s h eq) (add 857 (c677 s h eq) (add 851 (c676 s h eq) (add 1013 (c356 s h eq) (add 1557 (c1548 s h eq) (add 1558 (c198 s h eq) (add 803 (c965 s h eq) (add 833 (c653 s h eq) (add 1642 (c471 s h eq) (add 1037 (c490 s h eq) (add 845 (c5 s h) (add 1654 (c682 s h eq) (add 1600 (c681 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1562 : Cut (present s) (2^676 ||| 2^1642 ||| 2^1829) (2^1013 ||| 2^941 ||| 2^893 ||| 2^857 ||| 2^851 ||| 2^831) := propagate (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 1011 (c1559 s h eq) (add 1557 (c1548 s h eq) (add 1035 (c383 s h eq) (add 939 (c381 s h eq) (add 803 (c965 s h eq) (add 833 (c653 s h eq) (add 801 (c1023 s h eq) (add 891 (c1289 s h eq) (add 1037 (c1439 s h eq) (add 845 (c5 s h) (add 843 (c266 s h eq) (add 849 (c1248 s h eq) (add 855 (c1249 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1563 : Cut (present s) (2^629 ||| 2^1600 ||| 2^1829) (2^893 ||| 2^808 ||| 2^790) := propagate (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 901 (c77 s h eq) (add 904 (c78 s h eq) (add 1033 (c103 s h eq) (add 1039 (c105 s h eq) (add 1042 (c106 s h eq) (add 1045 (c107 s h eq) (add 919 (c81 s h eq) (add 1048 (c108 s h eq) (add 922 (c82 s h eq) (add 925 (c83 s h eq) (add 928 (c84 s h eq) (add 937 (c86 s h eq) (add 811 (c63 s h eq) (add 2350 (c173 s h eq) (add 814 (c64 s h eq) (add 943 (c88 s h eq) (add 946 (c89 s h eq) (add 949 (c90 s h eq) (add 952 (c91 s h eq) (add 1081 (c109 s h eq) (add 1468 (c115 s h eq) (add 1084 (c110 s h eq) (add 835 (c67 s h eq) (add 2374 (c174 s h eq) (add 838 (c68 s h eq) (add 970 (c92 s h eq) (add 847 (c70 s h eq) (add 1105 (c111 s h eq) (add 1492 (c116 s h eq) (add 1108 (c112 s h eq) (add 853 (c73 s h eq) (add 991 (c95 s h eq) (add 994 (c96 s h eq) (add 997 (c97 s h eq) (add 1000 (c98 s h eq) (add 880 (c75 s h eq) (add 1021 (c101 s h eq) (add 1015 (c99 s h eq) (add 1018 (c100 s h eq) (add 895 (c76 s h eq) (add 1012 (c1169 s h eq) (add 988 (c1168 s h eq) (add 976 (c1167 s h eq) (add 856 (c685 s h eq) (add 826 (c684 s h eq) (add 941 (c679 s h eq) (add 857 (c677 s h eq) (add 851 (c676 s h eq) (add 831 (c673 s h eq) (add 1013 (c356 s h eq) (add 1011 (c1559 s h eq) (add 1557 (c1548 s h eq) (add 803 (c965 s h eq) (add 833 (c653 s h eq) (add 802 (c376 s h eq) (add 832 (c378 s h eq) (add 874 (c379 s h eq) (add 916 (c404 s h eq) (add 940 (c405 s h eq) (add 845 (c681 s h eq) (add 1037 (c5 s h) (add 801 (c981 s h eq) (add 850 (c1066 s h eq) (add 898 (c1068 s h eq) (add 1024 (c1074 s h eq) (add 1036 (c1075 s h eq) (add 1060 (c1076 s h eq) (add 891 (c1439 s h eq) (add 844 (c1325 s h eq) (add 892 (c4 s h) (add 0 (c1107 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1564 : Cut (present s) (2^629 ||| 2^1829) (2^1750 ||| 2^1606 ||| 2^1570 ||| 2^893) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 516 (c16 s h eq) (add 519 (c17 s h eq) (add 648 (c39 s h eq) (add 1419 (c114 s h eq) (add 651 (c40 s h eq) (add 534 (c20 s h eq) (add 537 (c21 s h eq) (add 540 (c22 s h eq) (add 543 (c23 s h eq) (add 678 (c41 s h eq) (add 423 (c9 s h eq) (add 552 (c24 s h eq) (add 1323 (c113 s h eq) (add 555 (c25 s h eq) (add 684 (c44 s h eq) (add 696 (c47 s h eq) (add 441 (c10 s h eq) (add 702 (c50 s h eq) (add 705 (c51 s h eq) (add 708 (c52 s h eq) (add 711 (c53 s h eq) (add 720 (c54 s h eq) (add 594 (c28 s h eq) (add 2133 (c170 s h eq) (add 597 (c29 s h eq) (add 726 (c57 s h eq) (add 729 (c58 s h eq) (add 732 (c59 s h eq) (add 606 (c32 s h eq) (add 735 (c60 s h eq) (add 609 (c33 s h eq) (add 612 (c34 s h eq) (add 615 (c35 s h eq) (add 498 (c13 s h eq) (add 2037 (c169 s h eq) (add 501 (c14 s h eq) (add 630 (c36 s h eq) (add 633 (c37 s h eq) (add 636 (c38 s h eq) (add 510 (c15 s h eq) (add 1011 (c1559 s h eq) (add 1557 (c1548 s h eq) (add 724 (c1427 s h eq) (add 700 (c1415 s h eq) (add 603 (c388 s h eq) (add 531 (c387 s h eq) (add 459 (c386 s h eq) (add 405 (c385 s h eq) (add 1558 (c198 s h eq) (add 803 (c965 s h eq) (add 592 (c798 s h eq) (add 833 (c653 s h eq) (add 490 (c238 s h eq) (add 1013 (c356 s h eq) (add 831 (c673 s h eq) (add 851 (c676 s h eq) (add 857 (c677 s h eq) (add 941 (c679 s h eq) (add 1582 (c680 s h eq) (add 1744 (c683 s h eq) (add 628 (c918 s h eq) (add 447 (c1165 s h eq) (add 639 (c1174 s h eq) (add 723 (c1176 s h eq) (add 682 (c1329 s h eq) (add 688 (c1373 s h eq) (add 508 (c1561 s h eq) (add 676 (c1 s h) (add 790 (c1144 s h eq) (add 808 (c1145 s h eq) (add 675 (c1156 s h eq) (add 591 (c1173 s h eq) (add 699 (c1175 s h eq) (add 1642 (c1562 s h eq) (add 1600 (c1563 s h eq) (add 1654 (c7 s h) (add 585 (c448 s h eq) (add 845 (c717 s h eq) (add 513 (c1179 s h eq) (add 1037 (c5 s h) (add 801 (c981 s h eq) (add 891 (c1439 s h eq) (add 417 (c1027 s h eq) (add 495 (c1085 s h eq) (add 507 (c1086 s h eq) (add 627 (c1091 s h eq) (add 681 (c1092 s h eq) (add 687 (c1093 s h eq) (add 489 (c1171 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1565 : Cut (present s) (2^509 ||| 2^676 ||| 2^1829) (2^1750 ||| 2^1606 ||| 2^1570) := propagate (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1642 (c996 s h eq) (add 801 (c987 s h eq) (add 891 (c835 s h eq) (add 1011 (c1559 s h eq) (add 1557 (c1548 s h eq) (add 1035 (c383 s h eq) (add 939 (c381 s h eq) (add 1558 (c198 s h eq) (add 1582 (c1142 s h eq) (add 845 (c1456 s h eq) (add 843 (c266 s h eq) (add 1654 (c717 s h eq) (add 849 (c1248 s h eq) (add 855 (c1249 s h eq) (add 831 (c3 s h) (add 1600 (c362 s h eq) (add 1744 (c559 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1566 : Cut (present s) (2^1829) (2^1750 ||| 2^1570 ||| 2^701 ||| 2^677) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1606 (c1560 s h eq) (add 1557 (c1548 s h eq) (add 725 (c1442 s h eq) (add 724 (c1427 s h eq) (add 700 (c1415 s h eq) (add 1558 (c198 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 803 (c965 s h eq) (add 592 (c798 s h eq) (add 833 (c653 s h eq) (add 490 (c238 s h eq) (add 893 (c1506 s h eq) (add 629 (c1564 s h eq) (add 509 (c2 s h) (add 851 (c1479 s h eq) (add 1013 (c354 s h eq) (add 508 (c460 s h eq) (add 857 (c991 s h eq) (add 1037 (c992 s h eq) (add 1642 (c996 s h eq) (add 682 (c1328 s h eq) (add 688 (c1371 s h eq) (add 676 (c1565 s h eq) (add 628 (c1 s h) (add 941 (c925 s h eq) (add 1582 (c927 s h eq) (add 1744 (c970 s h eq) (add 845 (c5 s h) (add 1654 (c717 s h eq) (add 1600 (c972 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1567 : Cut (present s) (2^701 ||| 2^1829) 0 := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 516 (c16 s h eq) (add 519 (c17 s h eq) (add 648 (c39 s h eq) (add 1419 (c114 s h eq) (add 651 (c40 s h eq) (add 534 (c20 s h eq) (add 537 (c21 s h eq) (add 540 (c22 s h eq) (add 543 (c23 s h eq) (add 678 (c41 s h eq) (add 423 (c9 s h eq) (add 552 (c24 s h eq) (add 1323 (c113 s h eq) (add 555 (c25 s h eq) (add 684 (c44 s h eq) (add 696 (c47 s h eq) (add 441 (c10 s h eq) (add 702 (c50 s h eq) (add 705 (c51 s h eq) (add 708 (c52 s h eq) (add 711 (c53 s h eq) (add 720 (c54 s h eq) (add 594 (c28 s h eq) (add 2133 (c170 s h eq) (add 597 (c29 s h eq) (add 726 (c57 s h eq) (add 729 (c58 s h eq) (add 732 (c59 s h eq) (add 606 (c32 s h eq) (add 735 (c60 s h eq) (add 609 (c33 s h eq) (add 612 (c34 s h eq) (add 615 (c35 s h eq) (add 498 (c13 s h eq) (add 2037 (c169 s h eq) (add 501 (c14 s h eq) (add 630 (c36 s h eq) (add 633 (c37 s h eq) (add 636 (c38 s h eq) (add 510 (c15 s h eq) (add 1557 (c1548 s h eq) (add 724 (c1427 s h eq) (add 700 (c1415 s h eq) (add 603 (c388 s h eq) (add 531 (c387 s h eq) (add 459 (c386 s h eq) (add 405 (c385 s h eq) (add 592 (c798 s h eq) (add 490 (c238 s h eq) (add 508 (c463 s h eq) (add 417 (c1124 s h eq) (add 489 (c1126 s h eq) (add 507 (c1127 s h eq) (add 513 (c1128 s h eq) (add 591 (c1130 s h eq) (add 639 (c1132 s h eq) (add 681 (c1134 s h eq) (add 687 (c1135 s h eq) (add 699 (c1136 s h eq) (add 723 (c1137 s h eq) (add 682 (c1332 s h eq) (add 688 (c1376 s h eq) (add 676 (c1182 s h eq) (add 447 (c1192 s h eq) (add 628 (c1 s h) (add 495 (c931 s h eq) (add 627 (c942 s h eq) (add 585 (c1036 s h eq) (add 675 (c1133 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1568 : Cut (present s) (2^628 ||| 2^1829) (2^845 ||| 2^677) := propagate (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 701 (c1567 s h eq) (add 893 (c1506 s h eq) (add 803 (c965 s h eq) (add 833 (c653 s h eq) (add 629 (c918 s h eq) (add 857 (c924 s h eq) (add 941 (c925 s h eq) (add 1013 (c926 s h eq) (add 1037 (c1445 s h eq) (add 851 (c1479 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1569 : Cut (present s) (2^1750 ||| 2^1829) (2^677 ||| 2^676 ||| 2^508) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 1557 (c1548 s h eq) (add 845 (c1103 s h eq) (add 628 (c1568 s h eq) (add 682 (c1341 s h eq) (add 701 (c1567 s h eq) (add 724 (c1427 s h eq) (add 700 (c1415 s h eq) (add 592 (c798 s h eq) (add 490 (c238 s h eq) (add 688 (c1 s h) (add 629 (c1515 s h eq) (add 0 (c1373 s h eq) (nil (present s)))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1570 : Cut (present s) (2^1750 ||| 2^1829) (2^677 ||| 2^676) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 701 (c1567 s h eq) (add 893 (c1506 s h eq) (add 1557 (c1548 s h eq) (add 725 (c1442 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 803 (c965 s h eq) (add 833 (c653 s h eq) (add 845 (c1103 s h eq) (add 508 (c1569 s h eq) (add 509 (c460 s h eq) (add 851 (c467 s h eq) (add 1037 (c490 s h eq) (add 629 (c2 s h) (add 1013 (c356 s h eq) (add 857 (c677 s h eq) (add 941 (c679 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1571 : Cut (present s) (2^629 ||| 2^1570 ||| 2^1829) (2^893 ||| 2^676) := propagate (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 857 (c843 s h eq) (add 891 (c736 s h eq) (add 801 (c733 s h eq) (add 1011 (c1559 s h eq) (add 1557 (c1548 s h eq) (add 724 (c1427 s h eq) (add 700 (c1415 s h eq) (add 803 (c965 s h eq) (add 592 (c798 s h eq) (add 833 (c653 s h eq) (add 490 (c238 s h eq) (add 1013 (c356 s h eq) (add 831 (c673 s h eq) (add 851 (c676 s h eq) (add 941 (c679 s h eq) (add 628 (c918 s h eq) (add 682 (c1329 s h eq) (add 688 (c1373 s h eq) (add 1037 (c1439 s h eq) (add 845 (c5 s h) (add 508 (c1 s h) (add 0 (c665 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1572 : Cut (present s) (2^1829) (2^677 ||| 2^676) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 701 (c1567 s h eq) (add 893 (c1506 s h eq) (add 1557 (c1548 s h eq) (add 725 (c1442 s h eq) (add 724 (c1427 s h eq) (add 700 (c1415 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 1750 (c1570 s h eq) (add 1570 (c1566 s h eq) (add 629 (c1571 s h eq) (add 509 (c2 s h) (add 508 (c460 s h eq) (add 682 (c1328 s h eq) (add 845 (c994 s h eq) (add 628 (c1515 s h eq) (add 0 (c1568 s h eq) (nil (present s))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1573 : Cut (present s) (2^509 ||| 2^676 ||| 2^1570 ||| 2^1829) 0 := propagate (add 1557 (c1548 s h eq) (add 845 (c994 s h eq) (add 0 (c1456 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c1574 : Cut (present s) (2^1570 ||| 2^1829) (2^677) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 676 (c1572 s h eq) (add 857 (c1141 s h eq) (add 851 (c1140 s h eq) (add 701 (c1567 s h eq) (add 893 (c1506 s h eq) (add 1011 (c1559 s h eq) (add 1557 (c1548 s h eq) (add 725 (c1442 s h eq) (add 1035 (c383 s h eq) (add 939 (c381 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 803 (c965 s h eq) (add 833 (c653 s h eq) (add 801 (c733 s h eq) (add 891 (c736 s h eq) (add 509 (c1573 s h eq) (add 629 (c2 s h) (add 1013 (c356 s h eq) (add 831 (c673 s h eq) (add 941 (c679 s h eq) (add 1037 (c1439 s h eq) (add 845 (c5 s h) (add 843 (c266 s h eq) (add 849 (c1248 s h eq) (add 0 (c1524 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1575 : Cut (present s) (2^1829) (2^677) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 701 (c1567 s h eq) (add 1011 (c1559 s h eq) (add 1557 (c1548 s h eq) (add 725 (c1442 s h eq) (add 689 (c1459 s h eq) (add 683 (c1455 s h eq) (add 593 (c1218 s h eq) (add 491 (c1150 s h eq) (add 803 (c965 s h eq) (add 833 (c653 s h eq) (add 893 (c1506 s h eq) (add 676 (c1572 s h eq) (add 851 (c1140 s h eq) (add 857 (c1141 s h eq) (add 1570 (c1574 s h eq) (add 1750 (c1566 s h eq) (add 845 (c1103 s h eq) (add 891 (c1101 s h eq) (add 509 (c1456 s h eq) (add 629 (c2 s h) (add 1013 (c356 s h eq) (add 831 (c673 s h eq) (add 941 (c679 s h eq) (add 1037 (c5 s h) (add 801 (c981 s h eq) (add 0 (c1439 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1576 : Cut (present s) (2^1037 ||| 2^1829) (2^891) := propagate (add 1011 (c1559 s h eq) (add 1557 (c1548 s h eq) (add 801 (c981 s h eq) (add 831 (c982 s h eq) (add 0 (c1439 s h eq) (nil (present s))))))) (by decide +kernel)
include s h eq in
private theorem c1577 : Cut (present s) (2^801 ||| 2^1829) (2^682 ||| 2^628) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 677 (c1575 s h eq) (add 676 (c1139 s h eq) (add 1557 (c1548 s h eq) (add 724 (c1427 s h eq) (add 700 (c1415 s h eq) (add 592 (c798 s h eq) (add 490 (c238 s h eq) (add 508 (c464 s h eq) (add 688 (c1392 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1578 : Cut (present s) (2^688 ||| 2^1013 ||| 2^1750 ||| 2^1829) 0 := propagate (add 987 (c93 s h eq) (add 852 (c72 s h eq) (add 846 (c69 s h eq) (add 825 (c65 s h eq) (add 936 (c85 s h eq) (add 807 (c61 s h eq) (add 915 (c79 s h eq) (add 1032 (c102 s h eq) (add 516 (c16 s h eq) (add 519 (c17 s h eq) (add 648 (c39 s h eq) (add 1419 (c114 s h eq) (add 651 (c40 s h eq) (add 534 (c20 s h eq) (add 537 (c21 s h eq) (add 540 (c22 s h eq) (add 543 (c23 s h eq) (add 678 (c41 s h eq) (add 423 (c9 s h eq) (add 552 (c24 s h eq) (add 1323 (c113 s h eq) (add 555 (c25 s h eq) (add 684 (c44 s h eq) (add 696 (c47 s h eq) (add 441 (c10 s h eq) (add 702 (c50 s h eq) (add 705 (c51 s h eq) (add 708 (c52 s h eq) (add 711 (c53 s h eq) (add 720 (c54 s h eq) (add 594 (c28 s h eq) (add 2133 (c170 s h eq) (add 597 (c29 s h eq) (add 726 (c57 s h eq) (add 729 (c58 s h eq) (add 732 (c59 s h eq) (add 606 (c32 s h eq) (add 735 (c60 s h eq) (add 609 (c33 s h eq) (add 612 (c34 s h eq) (add 615 (c35 s h eq) (add 498 (c13 s h eq) (add 2037 (c169 s h eq) (add 501 (c14 s h eq) (add 630 (c36 s h eq) (add 633 (c37 s h eq) (add 636 (c38 s h eq) (add 510 (c15 s h eq) (add 1557 (c1548 s h eq) (add 1035 (c383 s h eq) (add 891 (c1101 s h eq) (add 855 (c1001 s h eq) (add 677 (c1575 s h eq) (add 845 (c1103 s h eq) (add 893 (c1117 s h eq) (add 1037 (c1576 s h eq) (add 849 (c1449 s h eq) (add 1011 (c1559 s h eq) (add 843 (c1083 s h eq) (add 939 (c381 s h eq) (add 682 (c1341 s h eq) (add 628 (c926 s h eq) (add 801 (c1577 s h eq) (add 831 (c3 s h) (add 417 (c552 s h eq) (add 591 (c726 s h eq) (add 687 (c601 s h eq) (add 627 (c598 s h eq) (add 585 (c597 s h eq) (add 447 (c596 s h eq) (add 489 (c1047 s h eq) (add 495 (c906 s h eq) (add 675 (c419 s h eq) (add 603 (c388 s h eq) (add 531 (c387 s h eq) (add 459 (c386 s h eq) (add 405 (c385 s h eq) (add 507 (c1385 s h eq) (add 639 (c1388 s h eq) (add 723 (c1391 s h eq) (add 513 (c1404 s h eq) (add 681 (c1408 s h eq) (add 699 (c1409 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1579 : Cut (present s) (2^1013 ||| 2^1750 ||| 2^1829) 0 := propagate (add 1032 (c102 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 516 (c16 s h eq) (add 519 (c17 s h eq) (add 648 (c39 s h eq) (add 1419 (c114 s h eq) (add 651 (c40 s h eq) (add 534 (c20 s h eq) (add 537 (c21 s h eq) (add 540 (c22 s h eq) (add 543 (c23 s h eq) (add 678 (c41 s h eq) (add 423 (c9 s h eq) (add 552 (c24 s h eq) (add 1323 (c113 s h eq) (add 555 (c25 s h eq) (add 684 (c44 s h eq) (add 696 (c47 s h eq) (add 441 (c10 s h eq) (add 702 (c50 s h eq) (add 705 (c51 s h eq) (add 708 (c52 s h eq) (add 711 (c53 s h eq) (add 720 (c54 s h eq) (add 594 (c28 s h eq) (add 2133 (c170 s h eq) (add 597 (c29 s h eq) (add 726 (c57 s h eq) (add 729 (c58 s h eq) (add 732 (c59 s h eq) (add 606 (c32 s h eq) (add 735 (c60 s h eq) (add 609 (c33 s h eq) (add 612 (c34 s h eq) (add 615 (c35 s h eq) (add 498 (c13 s h eq) (add 2037 (c169 s h eq) (add 501 (c14 s h eq) (add 630 (c36 s h eq) (add 633 (c37 s h eq) (add 636 (c38 s h eq) (add 510 (c15 s h eq) (add 677 (c1575 s h eq) (add 1557 (c1548 s h eq) (add 845 (c1103 s h eq) (add 893 (c1117 s h eq) (add 891 (c1101 s h eq) (add 1037 (c1576 s h eq) (add 849 (c1449 s h eq) (add 843 (c1083 s h eq) (add 682 (c1341 s h eq) (add 489 (c1047 s h eq) (add 855 (c1001 s h eq) (add 495 (c906 s h eq) (add 676 (c1139 s h eq) (add 675 (c419 s h eq) (add 1011 (c1559 s h eq) (add 724 (c1427 s h eq) (add 700 (c1415 s h eq) (add 603 (c388 s h eq) (add 531 (c387 s h eq) (add 459 (c386 s h eq) (add 405 (c385 s h eq) (add 1035 (c383 s h eq) (add 939 (c381 s h eq) (add 592 (c798 s h eq) (add 490 (c238 s h eq) (add 447 (c596 s h eq) (add 585 (c597 s h eq) (add 627 (c598 s h eq) (add 687 (c601 s h eq) (add 628 (c926 s h eq) (add 591 (c726 s h eq) (add 801 (c1577 s h eq) (add 831 (c3 s h) (add 417 (c552 s h eq) (add 688 (c1578 s h eq) (add 508 (c1 s h) (add 507 (c474 s h eq) (add 513 (c475 s h eq) (add 699 (c709 s h eq) (add 723 (c710 s h eq) (add 639 (c714 s h eq) (add 681 (c727 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1580 : Cut (present s) (2^1750 ||| 2^1829) 0 := propagate (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 677 (c1575 s h eq) (add 857 (c690 s h eq) (add 851 (c689 s h eq) (add 1011 (c1559 s h eq) (add 1557 (c1548 s h eq) (add 1035 (c383 s h eq) (add 939 (c381 s h eq) (add 803 (c965 s h eq) (add 833 (c653 s h eq) (add 845 (c1103 s h eq) (add 893 (c1117 s h eq) (add 843 (c1083 s h eq) (add 891 (c1101 s h eq) (add 1037 (c1576 s h eq) (add 849 (c1449 s h eq) (add 1013 (c1579 s h eq) (add 941 (c5 s h) (add 801 (c573 s h eq) (add 831 (c574 s h eq) (add 0 (c1528 s h eq) (nil (present s)))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1581 : Cut (present s) (2^941 ||| 2^1829) 0 := propagate (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 1011 (c1559 s h eq) (add 1557 (c1548 s h eq) (add 1035 (c383 s h eq) (add 939 (c381 s h eq) (add 855 (c276 s h eq) (add 801 (c573 s h eq) (add 831 (c574 s h eq) (add 849 (c576 s h eq) (add 891 (c577 s h eq) (add 843 (c400 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1582 : Cut (present s) (2^1829) (2^1013 ||| 2^893 ||| 2^845) := propagate (add 1034 (c104 s h eq) (add 917 (c80 s h eq) (add 809 (c62 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c71 s h eq) (add 2387 (c175 s h eq) (add 854 (c74 s h eq) (add 2393 (c176 s h eq) (add 989 (c94 s h eq) (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 941 (c1581 s h eq) (add 677 (c1575 s h eq) (add 676 (c1139 s h eq) (add 857 (c690 s h eq) (add 851 (c689 s h eq) (add 1011 (c1559 s h eq) (add 1557 (c1548 s h eq) (add 724 (c1427 s h eq) (add 700 (c1415 s h eq) (add 803 (c965 s h eq) (add 592 (c798 s h eq) (add 833 (c653 s h eq) (add 490 (c238 s h eq) (add 1037 (c5 s h) (add 508 (c490 s h eq) (add 688 (c1380 s h eq) (add 628 (c1445 s h eq) (add 891 (c1576 s h eq) (add 682 (c1 s h) (add 585 (c1088 s h eq) (add 591 (c1364 s h eq) (add 0 (c1444 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1583 : Cut (present s) (2^682 ||| 2^1829) (2^1013 ||| 2^845) := propagate (add 893 (c1582 s h eq) (add 849 (c806 s h eq) (add 677 (c1575 s h eq) (add 1011 (c1559 s h eq) (add 1557 (c1548 s h eq) (add 585 (c1345 s h eq) (add 843 (c1354 s h eq) (add 591 (c1364 s h eq) (add 0 (c1452 s h eq) (nil (present s))))))))))) (by decide +kernel)
include s h eq in
private theorem c1584 : Cut (present s) (2^688 ||| 2^893 ||| 2^1829) 0 := propagate (add 516 (c16 s h eq) (add 519 (c17 s h eq) (add 648 (c39 s h eq) (add 1419 (c114 s h eq) (add 651 (c40 s h eq) (add 534 (c20 s h eq) (add 537 (c21 s h eq) (add 540 (c22 s h eq) (add 543 (c23 s h eq) (add 678 (c41 s h eq) (add 423 (c9 s h eq) (add 552 (c24 s h eq) (add 1323 (c113 s h eq) (add 555 (c25 s h eq) (add 684 (c44 s h eq) (add 696 (c47 s h eq) (add 441 (c10 s h eq) (add 702 (c50 s h eq) (add 705 (c51 s h eq) (add 708 (c52 s h eq) (add 711 (c53 s h eq) (add 720 (c54 s h eq) (add 594 (c28 s h eq) (add 2133 (c170 s h eq) (add 597 (c29 s h eq) (add 726 (c57 s h eq) (add 729 (c58 s h eq) (add 732 (c59 s h eq) (add 606 (c32 s h eq) (add 735 (c60 s h eq) (add 609 (c33 s h eq) (add 612 (c34 s h eq) (add 615 (c35 s h eq) (add 498 (c13 s h eq) (add 2037 (c169 s h eq) (add 501 (c14 s h eq) (add 630 (c36 s h eq) (add 633 (c37 s h eq) (add 636 (c38 s h eq) (add 510 (c15 s h eq) (add 677 (c1575 s h eq) (add 489 (c1114 s h eq) (add 681 (c1039 s h eq) (add 507 (c1035 s h eq) (add 495 (c1034 s h eq) (add 417 (c1032 s h eq) (add 675 (c419 s h eq) (add 1557 (c1548 s h eq) (add 603 (c388 s h eq) (add 531 (c387 s h eq) (add 459 (c386 s h eq) (add 405 (c385 s h eq) (add 447 (c1379 s h eq) (add 591 (c1386 s h eq) (add 627 (c1387 s h eq) (add 639 (c1388 s h eq) (add 687 (c1390 s h eq) (add 723 (c1391 s h eq) (add 513 (c1404 s h eq) (add 585 (c1406 s h eq) (add 699 (c1409 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1585 : Cut (present s) (2^1829) (2^1013 ||| 2^845) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 516 (c16 s h eq) (add 519 (c17 s h eq) (add 648 (c39 s h eq) (add 651 (c40 s h eq) (add 534 (c20 s h eq) (add 537 (c21 s h eq) (add 540 (c22 s h eq) (add 543 (c23 s h eq) (add 678 (c41 s h eq) (add 423 (c9 s h eq) (add 552 (c24 s h eq) (add 555 (c25 s h eq) (add 684 (c44 s h eq) (add 696 (c47 s h eq) (add 441 (c10 s h eq) (add 702 (c50 s h eq) (add 705 (c51 s h eq) (add 708 (c52 s h eq) (add 711 (c53 s h eq) (add 720 (c54 s h eq) (add 594 (c28 s h eq) (add 2133 (c170 s h eq) (add 597 (c29 s h eq) (add 726 (c57 s h eq) (add 729 (c58 s h eq) (add 732 (c59 s h eq) (add 606 (c32 s h eq) (add 735 (c60 s h eq) (add 609 (c33 s h eq) (add 612 (c34 s h eq) (add 615 (c35 s h eq) (add 498 (c13 s h eq) (add 2037 (c169 s h eq) (add 501 (c14 s h eq) (add 630 (c36 s h eq) (add 633 (c37 s h eq) (add 636 (c38 s h eq) (add 510 (c15 s h eq) (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 677 (c1575 s h eq) (add 851 (c689 s h eq) (add 941 (c1581 s h eq) (add 855 (c1525 s h eq) (add 1750 (c1580 s h eq) (add 1557 (c1548 s h eq) (add 1642 (c1446 s h eq) (add 676 (c1139 s h eq) (add 1606 (c692 s h eq) (add 1582 (c691 s h eq) (add 675 (c419 s h eq) (add 1011 (c1559 s h eq) (add 724 (c1427 s h eq) (add 700 (c1415 s h eq) (add 603 (c388 s h eq) (add 531 (c387 s h eq) (add 459 (c386 s h eq) (add 405 (c385 s h eq) (add 1035 (c383 s h eq) (add 939 (c381 s h eq) (add 1558 (c198 s h eq) (add 592 (c798 s h eq) (add 490 (c238 s h eq) (add 893 (c1582 s h eq) (add 508 (c468 s h eq) (add 849 (c806 s h eq) (add 1570 (c844 s h eq) (add 891 (c1031 s h eq) (add 417 (c1032 s h eq) (add 495 (c1034 s h eq) (add 507 (c1035 s h eq) (add 681 (c1039 s h eq) (add 489 (c1114 s h eq) (add 682 (c1583 s h eq) (add 1744 (c1522 s h eq) (add 688 (c1584 s h eq) (add 628 (c1 s h) (add 831 (c922 s h eq) (add 447 (c929 s h eq) (add 627 (c942 s h eq) (add 639 (c943 s h eq) (add 585 (c1036 s h eq) (add 591 (c1089 s h eq) (add 699 (c1094 s h eq) (add 723 (c1095 s h eq) (add 687 (c1115 s h eq) (add 513 (c0 s h) (add 1654 (c1100 s h eq) (add 1600 (c7 s h) (add 843 (c1081 s h eq) (add 801 (c1118 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1586 : Cut (present s) (2^845 ||| 2^1829) (2^508) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 677 (c1575 s h eq) (add 682 (c1357 s h eq) (add 849 (c715 s h eq) (add 688 (c1396 s h eq) (add 1557 (c1548 s h eq) (add 1654 (c717 s h eq) (add 843 (c266 s h eq) (add 1750 (c1580 s h eq) (add 1642 (c1446 s h eq) (add 676 (c1139 s h eq) (add 1606 (c692 s h eq) (add 1582 (c691 s h eq) (add 1011 (c1559 s h eq) (add 724 (c1427 s h eq) (add 700 (c1415 s h eq) (add 1035 (c383 s h eq) (add 939 (c381 s h eq) (add 1558 (c198 s h eq) (add 592 (c798 s h eq) (add 490 (c238 s h eq) (add 628 (c1 s h) (add 1744 (c1522 s h eq) (add 831 (c922 s h eq) (add 1600 (c972 s h eq) (add 1570 (c7 s h) (add 801 (c733 s h eq) (add 0 (c1524 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1587 : Cut (present s) (2^1829) (2^1013) := propagate (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 941 (c1581 s h eq) (add 1750 (c1580 s h eq) (add 1557 (c1548 s h eq) (add 677 (c1575 s h eq) (add 1642 (c1446 s h eq) (add 1606 (c692 s h eq) (add 1582 (c691 s h eq) (add 851 (c689 s h eq) (add 1011 (c1559 s h eq) (add 1035 (c383 s h eq) (add 939 (c381 s h eq) (add 1558 (c198 s h eq) (add 855 (c1525 s h eq) (add 845 (c1585 s h eq) (add 843 (c266 s h eq) (add 1654 (c717 s h eq) (add 849 (c715 s h eq) (add 508 (c1586 s h eq) (add 801 (c464 s h eq) (add 891 (c465 s h eq) (add 1570 (c665 s h eq) (add 831 (c3 s h) (add 1600 (c362 s h eq) (add 1744 (c559 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1588 : Cut (present s) (2^677 ||| 2^1557 ||| 2^1570 ||| 2^1829) (2^628) := propagate (add 845 (c1451 s h eq) (add 508 (c665 s h eq) (add 0 (c1586 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c1589 : Cut (present s) (2^1829) 0 := propagate (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1557 (c1548 s h eq) (add 1558 (c198 s h eq) (add 677 (c1575 s h eq) (add 1582 (c691 s h eq) (add 1606 (c692 s h eq) (add 1642 (c1446 s h eq) (add 1750 (c1580 s h eq) (add 1013 (c1587 s h eq) (add 1600 (c366 s h eq) (add 1654 (c731 s h eq) (add 628 (c926 s h eq) (add 1744 (c732 s h eq) (add 1570 (c7 s h) (add 0 (c1588 s h eq) (nil (present s)))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1590 : Cut (present s) (2^592 ||| 2^1557 ||| 2^1570) (2^855 ||| 2^849 ||| 2^843) := propagate (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 1035 (c383 s h eq) (add 939 (c737 s h eq) (add 891 (c736 s h eq) (add 801 (c733 s h eq) (add 1011 (c781 s h eq) (add 831 (c858 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1591 : Cut (present s) (2^1557 ||| 2^1570) (2^855 ||| 2^849 ||| 2^843 ||| 2^688 ||| 2^682 ||| 2^676 ||| 2^508) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 724 (c1431 s h eq) (add 700 (c1417 s h eq) (add 939 (c737 s h eq) (add 891 (c736 s h eq) (add 801 (c733 s h eq) (add 490 (c184 s h eq) (add 1035 (c383 s h eq) (add 592 (c1590 s h eq) (add 628 (c1 s h) (add 831 (c922 s h eq) (add 1011 (c941 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1592 : Cut (present s) (2^628 ||| 2^677 ||| 2^845 ||| 2^1570) 0 := propagate (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 939 (c737 s h eq) (add 891 (c736 s h eq) (add 801 (c733 s h eq) (add 855 (c716 s h eq) (add 849 (c715 s h eq) (add 843 (c266 s h eq) (add 831 (c922 s h eq) (add 1011 (c941 s h eq) (add 1035 (c1004 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1593 : Cut (present s) (2^677 ||| 2^845 ||| 2^1570) (2^508) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 1575 (c117 s h eq) (add 1578 (c119 s h eq) (add 1593 (c122 s h eq) (add 1602 (c124 s h eq) (add 1737 (c148 s h eq) (add 1746 (c150 s h eq) (add 1647 (c131 s h eq) (add 1650 (c133 s h eq) (add 516 (c16 s h eq) (add 519 (c17 s h eq) (add 648 (c39 s h eq) (add 651 (c40 s h eq) (add 534 (c20 s h eq) (add 537 (c21 s h eq) (add 540 (c22 s h eq) (add 543 (c23 s h eq) (add 678 (c41 s h eq) (add 423 (c9 s h eq) (add 552 (c24 s h eq) (add 555 (c25 s h eq) (add 684 (c44 s h eq) (add 696 (c47 s h eq) (add 441 (c10 s h eq) (add 702 (c50 s h eq) (add 705 (c51 s h eq) (add 708 (c52 s h eq) (add 711 (c53 s h eq) (add 720 (c54 s h eq) (add 594 (c28 s h eq) (add 2133 (c170 s h eq) (add 597 (c29 s h eq) (add 726 (c57 s h eq) (add 729 (c58 s h eq) (add 732 (c59 s h eq) (add 606 (c32 s h eq) (add 735 (c60 s h eq) (add 609 (c33 s h eq) (add 612 (c34 s h eq) (add 615 (c35 s h eq) (add 498 (c13 s h eq) (add 2037 (c169 s h eq) (add 501 (c14 s h eq) (add 630 (c36 s h eq) (add 633 (c37 s h eq) (add 636 (c38 s h eq) (add 510 (c15 s h eq) (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 1664 (c136 s h eq) (add 1796 (c163 s h eq) (add 1670 (c137 s h eq) (add 1799 (c164 s h eq) (add 1673 (c138 s h eq) (add 1676 (c139 s h eq) (add 1679 (c140 s h eq) (add 1685 (c141 s h eq) (add 1688 (c142 s h eq) (add 1691 (c143 s h eq) (add 1694 (c144 s h eq) (add 1697 (c145 s h eq) (add 1700 (c146 s h eq) (add 1829 (c1589 s h eq) (add 1703 (c147 s h eq) (add 1832 (c165 s h eq) (add 2219 (c171 s h eq) (add 1835 (c166 s h eq) (add 1580 (c121 s h eq) (add 1838 (c167 s h eq) (add 2225 (c172 s h eq) (add 1841 (c168 s h eq) (add 1604 (c126 s h eq) (add 1616 (c127 s h eq) (add 2387 (c175 s h eq) (add 1619 (c128 s h eq) (add 1748 (c152 s h eq) (add 1622 (c129 s h eq) (add 2393 (c176 s h eq) (add 1625 (c130 s h eq) (add 1757 (c153 s h eq) (add 1760 (c154 s h eq) (add 1763 (c155 s h eq) (add 1766 (c156 s h eq) (add 1769 (c157 s h eq) (add 1772 (c158 s h eq) (add 1775 (c159 s h eq) (add 1652 (c135 s h eq) (add 1790 (c162 s h eq) (add 1784 (c160 s h eq) (add 1787 (c161 s h eq) (add 682 (c1357 s h eq) (add 855 (c716 s h eq) (add 849 (c715 s h eq) (add 688 (c1396 s h eq) (add 676 (c1139 s h eq) (add 1595 (c695 s h eq) (add 1577 (c694 s h eq) (add 675 (c419 s h eq) (add 1749 (c688 s h eq) (add 1653 (c687 s h eq) (add 1649 (c669 s h eq) (add 1613 (c337 s h eq) (add 843 (c266 s h eq) (add 490 (c184 s h eq) (add 1569 (c660 s h eq) (add 801 (c733 s h eq) (add 891 (c736 s h eq) (add 939 (c737 s h eq) (add 1581 (c845 s h eq) (add 405 (c847 s h eq) (add 417 (c848 s h eq) (add 489 (c849 s h eq) (add 1571 (c855 s h eq) (add 1583 (c857 s h eq) (add 1655 (c863 s h eq) (add 1661 (c864 s h eq) (add 1667 (c865 s h eq) (add 1739 (c866 s h eq) (add 585 (c1285 s h eq) (add 603 (c1286 s h eq) (add 700 (c1417 s h eq) (add 724 (c1431 s h eq) (add 1557 (c1591 s h eq) (add 628 (c1592 s h eq) (add 592 (c1 s h) (add 1599 (c764 s h eq) (add 447 (c771 s h eq) (add 1743 (c777 s h eq) (add 495 (c778 s h eq) (add 1607 (c780 s h eq) (add 1011 (c781 s h eq) (add 1745 (c795 s h eq) (add 1781 (c797 s h eq) (add 1605 (c869 s h eq) (add 639 (c879 s h eq) (add 627 (c881 s h eq) (add 681 (c882 s h eq) (add 687 (c883 s h eq) (add 1641 (c6 s h) (add 591 (c606 s h eq) (add 459 (c820 s h eq) (add 531 (c822 s h eq) (add 1643 (c826 s h eq) (add 1035 (c834 s h eq) (add 1559 (c871 s h eq) (add 1751 (c872 s h eq) (add 507 (c880 s h eq) (add 699 (c884 s h eq) (add 723 (c885 s h eq) (add 513 (c0 s h) (add 831 (c3 s h) (add 1793 (c878 s h eq) (add 1601 (c873 s h eq) (add 0 (c8 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1594 : Cut (present s) (2^831 ||| 2^845 ||| 2^1750) (2^1557) := propagate (add 1575 (c117 s h eq) (add 1578 (c119 s h eq) (add 1593 (c122 s h eq) (add 1602 (c124 s h eq) (add 1737 (c148 s h eq) (add 1746 (c150 s h eq) (add 2133 (c170 s h eq) (add 2037 (c169 s h eq) (add 1647 (c131 s h eq) (add 1650 (c133 s h eq) (add 1569 (c548 s h eq) (add 1743 (c311 s h eq) (add 1599 (c244 s h eq) (add 1581 (c209 s h eq) (add 1749 (c688 s h eq) (add 1653 (c687 s h eq) (add 1605 (c898 s h eq) (add 1641 (c1283 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1595 : Cut (present s) (2^831 ||| 2^1641) (2^1750 ||| 2^1606 ||| 2^1582 ||| 2^1570 ||| 2^724 ||| 2^700 ||| 2^688 ||| 2^682 ||| 2^676 ||| 2^628 ||| 2^508) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1744 (c559 s h eq) (add 1600 (c362 s h eq) (add 490 (c183 s h eq) (add 1654 (c439 s h eq) (add 1642 (c1282 s h eq) (add 592 (c1 s h) (add 1558 (c7 s h) (add 0 (c773 s h eq) (nil (present s)))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1596 : Cut (present s) (2^677 ||| 2^831 ||| 2^1605) (2^1750 ||| 2^1570) := propagate (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1744 (c559 s h eq) (add 1600 (c362 s h eq) (add 1606 (c692 s h eq) (add 1582 (c691 s h eq) (add 1654 (c438 s h eq) (add 1642 (c1272 s h eq) (add 1558 (c280 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1597 : Cut (present s) (2^677 ||| 2^831 ||| 2^845) (2^1557 ||| 2^628 ||| 2^508) := propagate (add 1575 (c117 s h eq) (add 1578 (c119 s h eq) (add 1593 (c122 s h eq) (add 1602 (c124 s h eq) (add 1737 (c148 s h eq) (add 1746 (c150 s h eq) (add 2133 (c170 s h eq) (add 2037 (c169 s h eq) (add 1647 (c131 s h eq) (add 1650 (c133 s h eq) (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1744 (c559 s h eq) (add 1569 (c548 s h eq) (add 1600 (c362 s h eq) (add 1743 (c311 s h eq) (add 1599 (c244 s h eq) (add 1581 (c209 s h eq) (add 1570 (c1593 s h eq) (add 682 (c1357 s h eq) (add 688 (c1396 s h eq) (add 676 (c1139 s h eq) (add 1606 (c692 s h eq) (add 1582 (c691 s h eq) (add 1749 (c688 s h eq) (add 1653 (c687 s h eq) (add 1750 (c1594 s h eq) (add 1605 (c1596 s h eq) (add 1641 (c6 s h) (add 1654 (c439 s h eq) (add 1642 (c1282 s h eq) (add 1558 (c7 s h) (add 700 (c1416 s h eq) (add 724 (c1430 s h eq) (add 0 (c1595 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1598 : Cut (present s) (2^677 ||| 2^831 ||| 2^845) (2^628 ||| 2^508) := propagate (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 1570 (c1593 s h eq) (add 682 (c1357 s h eq) (add 688 (c1396 s h eq) (add 676 (c1139 s h eq) (add 1606 (c692 s h eq) (add 1582 (c691 s h eq) (add 1600 (c362 s h eq) (add 1744 (c559 s h eq) (add 1557 (c1597 s h eq) (add 1558 (c198 s h eq) (add 700 (c1415 s h eq) (add 724 (c1427 s h eq) (add 1654 (c717 s h eq) (add 1750 (c1103 s h eq) (add 592 (c858 s h eq) (add 1642 (c7 s h) (add 490 (c1 s h) (add 0 (c187 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1599 : Cut (present s) (2^1557 ||| 2^1642) (2^688 ||| 2^682 ||| 2^676 ||| 2^628 ||| 2^508) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 724 (c1427 s h eq) (add 700 (c1415 s h eq) (add 490 (c187 s h eq) (add 592 (c768 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1600 : Cut (present s) (2^1557 ||| 2^1744) (2^688 ||| 2^682 ||| 2^676 ||| 2^628 ||| 2^508) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 724 (c1427 s h eq) (add 700 (c1415 s h eq) (add 490 (c188 s h eq) (add 592 (c770 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1601 : Cut (present s) (2^677 ||| 2^845 ||| 2^1557) (2^1011 ||| 2^628 ||| 2^508) := propagate (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 831 (c1598 s h eq) (add 1570 (c1593 s h eq) (add 682 (c1357 s h eq) (add 855 (c716 s h eq) (add 849 (c715 s h eq) (add 688 (c1396 s h eq) (add 676 (c1139 s h eq) (add 1606 (c692 s h eq) (add 1582 (c691 s h eq) (add 843 (c266 s h eq) (add 1558 (c198 s h eq) (add 939 (c381 s h eq) (add 1035 (c383 s h eq) (add 700 (c1415 s h eq) (add 724 (c1427 s h eq) (add 1654 (c717 s h eq) (add 1750 (c1103 s h eq) (add 1642 (c1599 s h eq) (add 1744 (c1600 s h eq) (add 1600 (c7 s h) (add 592 (c766 s h eq) (add 490 (c1 s h) (add 891 (c195 s h eq) (add 801 (c380 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1602 : Cut (present s) (2^490 ||| 2^677 ||| 2^845 ||| 2^1600) (2^1557 ||| 2^1011 ||| 2^831) := propagate (add 1575 (c117 s h eq) (add 1578 (c119 s h eq) (add 1593 (c122 s h eq) (add 1602 (c124 s h eq) (add 1737 (c148 s h eq) (add 1746 (c150 s h eq) (add 1647 (c131 s h eq) (add 1650 (c133 s h eq) (add 1032 (c102 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 516 (c16 s h eq) (add 519 (c17 s h eq) (add 648 (c39 s h eq) (add 1419 (c114 s h eq) (add 651 (c40 s h eq) (add 534 (c20 s h eq) (add 537 (c21 s h eq) (add 540 (c22 s h eq) (add 543 (c23 s h eq) (add 678 (c41 s h eq) (add 423 (c9 s h eq) (add 552 (c24 s h eq) (add 1323 (c113 s h eq) (add 555 (c25 s h eq) (add 684 (c44 s h eq) (add 696 (c47 s h eq) (add 441 (c10 s h eq) (add 702 (c50 s h eq) (add 705 (c51 s h eq) (add 708 (c52 s h eq) (add 711 (c53 s h eq) (add 720 (c54 s h eq) (add 594 (c28 s h eq) (add 2133 (c170 s h eq) (add 597 (c29 s h eq) (add 726 (c57 s h eq) (add 729 (c58 s h eq) (add 732 (c59 s h eq) (add 606 (c32 s h eq) (add 735 (c60 s h eq) (add 609 (c33 s h eq) (add 612 (c34 s h eq) (add 615 (c35 s h eq) (add 498 (c13 s h eq) (add 2037 (c169 s h eq) (add 501 (c14 s h eq) (add 630 (c36 s h eq) (add 633 (c37 s h eq) (add 636 (c38 s h eq) (add 510 (c15 s h eq) (add 1664 (c136 s h eq) (add 1796 (c163 s h eq) (add 1670 (c137 s h eq) (add 1799 (c164 s h eq) (add 1673 (c138 s h eq) (add 1676 (c139 s h eq) (add 1679 (c140 s h eq) (add 1685 (c141 s h eq) (add 1688 (c142 s h eq) (add 1691 (c143 s h eq) (add 1694 (c144 s h eq) (add 1697 (c145 s h eq) (add 1700 (c146 s h eq) (add 1829 (c1589 s h eq) (add 1703 (c147 s h eq) (add 1832 (c165 s h eq) (add 2219 (c171 s h eq) (add 1835 (c166 s h eq) (add 1580 (c121 s h eq) (add 1838 (c167 s h eq) (add 2225 (c172 s h eq) (add 1841 (c168 s h eq) (add 1604 (c126 s h eq) (add 1616 (c127 s h eq) (add 2387 (c175 s h eq) (add 1619 (c128 s h eq) (add 1748 (c152 s h eq) (add 1622 (c129 s h eq) (add 2393 (c176 s h eq) (add 1625 (c130 s h eq) (add 1757 (c153 s h eq) (add 1760 (c154 s h eq) (add 1763 (c155 s h eq) (add 1766 (c156 s h eq) (add 1769 (c157 s h eq) (add 1772 (c158 s h eq) (add 1775 (c159 s h eq) (add 1652 (c135 s h eq) (add 1790 (c162 s h eq) (add 1784 (c160 s h eq) (add 1787 (c161 s h eq) (add 687 (c420 s h eq) (add 507 (c417 s h eq) (add 681 (c416 s h eq) (add 603 (c374 s h eq) (add 1661 (c261 s h eq) (add 1643 (c260 s h eq) (add 1583 (c205 s h eq) (add 585 (c201 s h eq) (add 531 (c200 s h eq) (add 513 (c199 s h eq) (add 891 (c195 s h eq) (add 489 (c192 s h eq) (add 417 (c191 s h eq) (add 405 (c190 s h eq) (add 1641 (c183 s h eq) (add 1569 (c182 s h eq) (add 855 (c716 s h eq) (add 849 (c715 s h eq) (add 1595 (c695 s h eq) (add 1577 (c694 s h eq) (add 675 (c419 s h eq) (add 1749 (c688 s h eq) (add 1653 (c687 s h eq) (add 1649 (c669 s h eq) (add 1613 (c337 s h eq) (add 843 (c266 s h eq) (add 1599 (c367 s h eq) (add 1605 (c368 s h eq) (add 447 (c370 s h eq) (add 495 (c371 s h eq) (add 591 (c373 s h eq) (add 1601 (c391 s h eq) (add 1607 (c392 s h eq) (add 1739 (c395 s h eq) (add 1751 (c396 s h eq) (add 1781 (c397 s h eq) (add 1793 (c398 s h eq) (add 1035 (c1119 s h eq) (add 1581 (c401 s h eq) (add 1743 (c6 s h) (add 459 (c316 s h eq) (add 1745 (c328 s h eq) (add 939 (c339 s h eq) (add 627 (c418 s h eq) (add 699 (c421 s h eq) (add 723 (c422 s h eq) (add 1655 (c407 s h eq) (add 1559 (c406 s h eq) (add 801 (c3 s h) (add 639 (c0 s h) (add 1571 (c408 s h eq) (add 1667 (c415 s h eq) (add 0 (c8 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1603 : Cut (present s) (2^490 ||| 2^677 ||| 2^845 ||| 2^1654) (2^1557) := propagate (add 1575 (c117 s h eq) (add 1578 (c119 s h eq) (add 1593 (c122 s h eq) (add 1602 (c124 s h eq) (add 1737 (c148 s h eq) (add 1746 (c150 s h eq) (add 2133 (c170 s h eq) (add 2037 (c169 s h eq) (add 1647 (c131 s h eq) (add 1650 (c133 s h eq) (add 1664 (c136 s h eq) (add 1796 (c163 s h eq) (add 1670 (c137 s h eq) (add 1799 (c164 s h eq) (add 1673 (c138 s h eq) (add 1676 (c139 s h eq) (add 1679 (c140 s h eq) (add 1685 (c141 s h eq) (add 1688 (c142 s h eq) (add 1691 (c143 s h eq) (add 1694 (c144 s h eq) (add 1697 (c145 s h eq) (add 1700 (c146 s h eq) (add 1829 (c1589 s h eq) (add 1703 (c147 s h eq) (add 1832 (c165 s h eq) (add 2219 (c171 s h eq) (add 1835 (c166 s h eq) (add 1580 (c121 s h eq) (add 1838 (c167 s h eq) (add 2225 (c172 s h eq) (add 1841 (c168 s h eq) (add 1604 (c126 s h eq) (add 1616 (c127 s h eq) (add 2387 (c175 s h eq) (add 1619 (c128 s h eq) (add 1748 (c152 s h eq) (add 1622 (c129 s h eq) (add 2393 (c176 s h eq) (add 1625 (c130 s h eq) (add 1757 (c153 s h eq) (add 1760 (c154 s h eq) (add 1763 (c155 s h eq) (add 1766 (c156 s h eq) (add 1769 (c157 s h eq) (add 1772 (c158 s h eq) (add 1775 (c159 s h eq) (add 1652 (c135 s h eq) (add 1790 (c162 s h eq) (add 1784 (c160 s h eq) (add 1787 (c161 s h eq) (add 1661 (c261 s h eq) (add 1643 (c260 s h eq) (add 1583 (c205 s h eq) (add 1641 (c183 s h eq) (add 1569 (c182 s h eq) (add 1595 (c695 s h eq) (add 1577 (c694 s h eq) (add 1749 (c688 s h eq) (add 1653 (c687 s h eq) (add 1649 (c669 s h eq) (add 1613 (c337 s h eq) (add 1581 (c436 s h eq) (add 1599 (c437 s h eq) (add 1605 (c438 s h eq) (add 1571 (c447 s h eq) (add 1601 (c454 s h eq) (add 1655 (c457 s h eq) (add 1667 (c459 s h eq) (add 1559 (c446 s h eq) (add 1743 (c6 s h) (add 1607 (c326 s h eq) (add 1739 (c327 s h eq) (add 1745 (c328 s h eq) (add 1751 (c329 s h eq) (add 1781 (c330 s h eq) (add 1793 (c331 s h eq) (add 0 (c8 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1604 : Cut (present s) (2^490 ||| 2^677 ||| 2^845) (2^1642 ||| 2^1570 ||| 2^1557 ||| 2^1011 ||| 2^831) := propagate (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 855 (c716 s h eq) (add 849 (c715 s h eq) (add 1606 (c692 s h eq) (add 1582 (c691 s h eq) (add 843 (c266 s h eq) (add 1744 (c188 s h eq) (add 1750 (c189 s h eq) (add 891 (c195 s h eq) (add 1600 (c1602 s h eq) (add 1654 (c1603 s h eq) (add 1558 (c7 s h) (add 939 (c196 s h eq) (add 1035 (c525 s h eq) (add 801 (c194 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1605 : Cut (present s) (2^592 ||| 2^677 ||| 2^845 ||| 2^1558) (2^1557 ||| 2^1011 ||| 2^831) := propagate (add 1575 (c117 s h eq) (add 1578 (c119 s h eq) (add 1593 (c122 s h eq) (add 1602 (c124 s h eq) (add 1737 (c148 s h eq) (add 1746 (c150 s h eq) (add 2133 (c170 s h eq) (add 2037 (c169 s h eq) (add 1647 (c131 s h eq) (add 1650 (c133 s h eq) (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 1743 (c777 s h eq) (add 1599 (c764 s h eq) (add 855 (c716 s h eq) (add 849 (c715 s h eq) (add 1749 (c688 s h eq) (add 1653 (c687 s h eq) (add 843 (c266 s h eq) (add 939 (c196 s h eq) (add 1035 (c525 s h eq) (add 1605 (c280 s h eq) (add 1581 (c208 s h eq) (add 1569 (c1460 s h eq) (add 1641 (c6 s h) (add 801 (c817 s h eq) (add 891 (c837 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1606 : Cut (present s) (2^592 ||| 2^677 ||| 2^845) (2^1642 ||| 2^1570 ||| 2^1557 ||| 2^1011 ||| 2^831) := propagate (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1575 (c117 s h eq) (add 1578 (c119 s h eq) (add 1593 (c122 s h eq) (add 1602 (c124 s h eq) (add 1737 (c148 s h eq) (add 1746 (c150 s h eq) (add 2133 (c170 s h eq) (add 2037 (c169 s h eq) (add 1647 (c131 s h eq) (add 1650 (c133 s h eq) (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 855 (c716 s h eq) (add 849 (c715 s h eq) (add 1606 (c692 s h eq) (add 1582 (c691 s h eq) (add 1749 (c688 s h eq) (add 1653 (c687 s h eq) (add 843 (c266 s h eq) (add 1599 (c764 s h eq) (add 1600 (c766 s h eq) (add 1654 (c769 s h eq) (add 1744 (c770 s h eq) (add 1743 (c777 s h eq) (add 1558 (c1605 s h eq) (add 1750 (c7 s h) (add 1581 (c1500 s h eq) (add 1569 (c662 s h eq) (add 1605 (c898 s h eq) (add 939 (c1002 s h eq) (add 891 (c1111 s h eq) (add 1641 (c6 s h) (add 801 (c817 s h eq) (add 1035 (c834 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1607 : Cut (present s) (2^700) (2^1642 ||| 2^1606 ||| 2^1582 ||| 2^1570) := propagate (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1558 (c1416 s h eq) (add 1600 (c1419 s h eq) (add 1654 (c1422 s h eq) (add 1744 (c1423 s h eq) (add 1750 (c1424 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1608 : Cut (present s) (2^677 ||| 2^845) (2^1642 ||| 2^1011 ||| 2^628 ||| 2^508) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1557 (c1601 s h eq) (add 831 (c1598 s h eq) (add 1570 (c1593 s h eq) (add 682 (c1357 s h eq) (add 688 (c1396 s h eq) (add 676 (c1139 s h eq) (add 1606 (c692 s h eq) (add 1582 (c691 s h eq) (add 490 (c1604 s h eq) (add 592 (c1606 s h eq) (add 700 (c1607 s h eq) (add 724 (c1 s h) (add 1558 (c1430 s h eq) (add 1600 (c1433 s h eq) (add 1654 (c1436 s h eq) (add 1744 (c1437 s h eq) (add 1750 (c1438 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1609 : Cut (present s) (2^1642) (2^688 ||| 2^682 ||| 2^676 ||| 2^628 ||| 2^508) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 490 (c187 s h eq) (add 592 (c768 s h eq) (add 700 (c1421 s h eq) (add 724 (c1435 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1610 : Cut (present s) (2^490 ||| 2^677 ||| 2^845) (2^1744 ||| 2^1743 ||| 2^1654 ||| 2^1642 ||| 2^1600 ||| 2^1599 ||| 2^1581 ||| 2^1570) := propagate (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1575 (c117 s h eq) (add 1578 (c119 s h eq) (add 1593 (c122 s h eq) (add 1602 (c124 s h eq) (add 1737 (c148 s h eq) (add 1746 (c150 s h eq) (add 2133 (c170 s h eq) (add 2037 (c169 s h eq) (add 1647 (c131 s h eq) (add 1650 (c133 s h eq) (add 1606 (c692 s h eq) (add 1582 (c691 s h eq) (add 1749 (c688 s h eq) (add 1653 (c687 s h eq) (add 1569 (c182 s h eq) (add 1641 (c183 s h eq) (add 1750 (c189 s h eq) (add 1558 (c7 s h) (add 1557 (c198 s h eq) (add 1605 (c280 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1611 : Cut (present s) (2^677 ||| 2^845) (2^628 ||| 2^508) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1570 (c1593 s h eq) (add 682 (c1357 s h eq) (add 688 (c1396 s h eq) (add 676 (c1139 s h eq) (add 1606 (c692 s h eq) (add 1582 (c691 s h eq) (add 1642 (c1609 s h eq) (add 700 (c1607 s h eq) (add 1011 (c1608 s h eq) (add 1599 (c247 s h eq) (add 1743 (c352 s h eq) (add 1600 (c382 s h eq) (add 592 (c781 s h eq) (add 1654 (c722 s h eq) (add 1581 (c718 s h eq) (add 1744 (c723 s h eq) (add 490 (c1610 s h eq) (add 724 (c1 s h) (add 1558 (c1430 s h eq) (add 1750 (c1438 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1612 : Cut (present s) (2^724) (2^1744 ||| 2^1654 ||| 2^1642 ||| 2^1606 ||| 2^1600 ||| 2^1582 ||| 2^1570) := propagate (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1558 (c1430 s h eq) (add 1750 (c1438 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1613 : Cut (present s) (2^677 ||| 2^1641) (2^1035 ||| 2^1011 ||| 2^939 ||| 2^855 ||| 2^849 ||| 2^843 ||| 2^831) := propagate (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 801 (c817 s h eq) (add 891 (c837 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1614 : Cut (present s) (2^677 ||| 2^1605) (2^1035 ||| 2^1011 ||| 2^939 ||| 2^855 ||| 2^849 ||| 2^843 ||| 2^831) := propagate (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 801 (c281 s h eq) (add 891 (c1104 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1615 : Cut (present s) (2^677 ||| 2^845) (2^508) := propagate (add 1575 (c117 s h eq) (add 1578 (c119 s h eq) (add 1593 (c122 s h eq) (add 1602 (c124 s h eq) (add 1737 (c148 s h eq) (add 1746 (c150 s h eq) (add 2133 (c170 s h eq) (add 2037 (c169 s h eq) (add 1647 (c131 s h eq) (add 1650 (c133 s h eq) (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 1749 (c688 s h eq) (add 1653 (c687 s h eq) (add 843 (c266 s h eq) (add 1582 (c691 s h eq) (add 1606 (c692 s h eq) (add 849 (c715 s h eq) (add 855 (c716 s h eq) (add 1570 (c1593 s h eq) (add 628 (c1611 s h eq) (add 831 (c922 s h eq) (add 939 (c940 s h eq) (add 1011 (c941 s h eq) (add 1743 (c966 s h eq) (add 1744 (c970 s h eq) (add 1035 (c1004 s h eq) (add 1581 (c1077 s h eq) (add 1599 (c976 s h eq) (add 1600 (c972 s h eq) (add 1654 (c973 s h eq) (add 1569 (c1460 s h eq) (add 1641 (c1613 s h eq) (add 1605 (c1614 s h eq) (add 1557 (c6 s h) (add 1558 (c198 s h eq) (add 1750 (c1103 s h eq) (add 1642 (c7 s h) (add 801 (c1023 s h eq) (add 891 (c1110 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1616 : Cut (present s) (2^628 ||| 2^845 ||| 2^1060 ||| 2^1642) (2^677) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 509 (c996 s h eq) (add 491 (c494 s h eq) (add 725 (c921 s h eq) (add 629 (c918 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 593 (c1010 s h eq) (add 701 (c1197 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1617 : Cut (present s) (2^628 ||| 2^802 ||| 2^845) (2^849 ||| 2^801) := propagate (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 1035 (c1004 s h eq) (add 1011 (c941 s h eq) (add 939 (c940 s h eq) (add 831 (c922 s h eq) (add 843 (c266 s h eq) (add 891 (c1014 s h eq) (add 855 (c1013 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1618 : Cut (present s) (2^628 ||| 2^898 ||| 2^1557) (2^849 ||| 2^843) := propagate (add 1011 (c941 s h eq) (add 831 (c922 s h eq) (add 855 (c546 s h eq) (add 0 (c1447 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1619 : Cut (present s) (2^940) (2^1035 ||| 2^1011 ||| 2^939 ||| 2^849 ||| 2^843 ||| 2^831 ||| 2^801) := propagate (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 891 (c1108 s h eq) (add 855 (c1194 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1620 : Cut (present s) (2^628 ||| 2^845 ||| 2^1557) (2^849 ||| 2^801 ||| 2^677) := propagate (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 901 (c77 s h eq) (add 904 (c78 s h eq) (add 1033 (c103 s h eq) (add 1039 (c105 s h eq) (add 1042 (c106 s h eq) (add 1045 (c107 s h eq) (add 919 (c81 s h eq) (add 1048 (c108 s h eq) (add 922 (c82 s h eq) (add 925 (c83 s h eq) (add 928 (c84 s h eq) (add 937 (c86 s h eq) (add 811 (c63 s h eq) (add 2350 (c173 s h eq) (add 814 (c64 s h eq) (add 943 (c88 s h eq) (add 946 (c89 s h eq) (add 949 (c90 s h eq) (add 952 (c91 s h eq) (add 1081 (c109 s h eq) (add 1468 (c115 s h eq) (add 1084 (c110 s h eq) (add 835 (c67 s h eq) (add 2374 (c174 s h eq) (add 838 (c68 s h eq) (add 970 (c92 s h eq) (add 847 (c70 s h eq) (add 1105 (c111 s h eq) (add 1492 (c116 s h eq) (add 1108 (c112 s h eq) (add 853 (c73 s h eq) (add 991 (c95 s h eq) (add 994 (c96 s h eq) (add 997 (c97 s h eq) (add 1000 (c98 s h eq) (add 880 (c75 s h eq) (add 1021 (c101 s h eq) (add 1015 (c99 s h eq) (add 1018 (c100 s h eq) (add 895 (c76 s h eq) (add 1032 (c102 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 516 (c16 s h eq) (add 519 (c17 s h eq) (add 648 (c39 s h eq) (add 1419 (c114 s h eq) (add 651 (c40 s h eq) (add 534 (c20 s h eq) (add 537 (c21 s h eq) (add 540 (c22 s h eq) (add 543 (c23 s h eq) (add 678 (c41 s h eq) (add 423 (c9 s h eq) (add 552 (c24 s h eq) (add 1323 (c113 s h eq) (add 555 (c25 s h eq) (add 684 (c44 s h eq) (add 696 (c47 s h eq) (add 441 (c10 s h eq) (add 702 (c50 s h eq) (add 705 (c51 s h eq) (add 708 (c52 s h eq) (add 711 (c53 s h eq) (add 720 (c54 s h eq) (add 594 (c28 s h eq) (add 2133 (c170 s h eq) (add 597 (c29 s h eq) (add 726 (c57 s h eq) (add 729 (c58 s h eq) (add 732 (c59 s h eq) (add 606 (c32 s h eq) (add 735 (c60 s h eq) (add 609 (c33 s h eq) (add 612 (c34 s h eq) (add 615 (c35 s h eq) (add 498 (c13 s h eq) (add 2037 (c169 s h eq) (add 501 (c14 s h eq) (add 630 (c36 s h eq) (add 633 (c37 s h eq) (add 636 (c38 s h eq) (add 510 (c15 s h eq) (add 843 (c266 s h eq) (add 898 (c1618 s h eq) (add 1750 (c1103 s h eq) (add 603 (c388 s h eq) (add 405 (c385 s h eq) (add 1558 (c198 s h eq) (add 1654 (c973 s h eq) (add 1036 (c1009 s h eq) (add 1600 (c972 s h eq) (add 916 (c1005 s h eq) (add 832 (c978 s h eq) (add 687 (c1115 s h eq) (add 988 (c1109 s h eq) (add 723 (c1095 s h eq) (add 531 (c1087 s h eq) (add 1012 (c1080 s h eq) (add 976 (c1079 s h eq) (add 585 (c1036 s h eq) (add 1035 (c1004 s h eq) (add 1744 (c970 s h eq) (add 639 (c943 s h eq) (add 627 (c942 s h eq) (add 1011 (c941 s h eq) (add 939 (c940 s h eq) (add 892 (c938 s h eq) (add 874 (c937 s h eq) (add 856 (c936 s h eq) (add 850 (c935 s h eq) (add 826 (c934 s h eq) (add 808 (c933 s h eq) (add 790 (c932 s h eq) (add 495 (c931 s h eq) (add 459 (c930 s h eq) (add 447 (c929 s h eq) (add 1606 (c928 s h eq) (add 1582 (c927 s h eq) (add 831 (c922 s h eq) (add 725 (c921 s h eq) (add 629 (c918 s h eq) (add 844 (c344 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 1570 (c1524 s h eq) (add 1642 (c7 s h) (add 491 (c494 s h eq) (add 509 (c996 s h eq) (add 489 (c1046 s h eq) (add 1060 (c1616 s h eq) (add 802 (c1617 s h eq) (add 940 (c1619 s h eq) (add 1024 (c4 s h) (add 855 (c1016 s h eq) (add 593 (c1030 s h eq) (add 891 (c3 s h) (add 701 (c2 s h) (add 417 (c1027 s h eq) (add 507 (c1086 s h eq) (add 681 (c1092 s h eq) (add 513 (c1128 s h eq) (add 591 (c1130 s h eq) (add 699 (c1136 s h eq) (add 675 (c1133 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1621 : Cut (present s) (2^801) (2^1750 ||| 2^1744 ||| 2^1654 ||| 2^1606 ||| 2^1600 ||| 2^1582 ||| 2^1558) := propagate (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1570 (c733 s h eq) (add 1642 (c1023 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1622 : Cut (present s) (2^628 ||| 2^845 ||| 2^1557) (2^677) := propagate (add 901 (c77 s h eq) (add 904 (c78 s h eq) (add 1033 (c103 s h eq) (add 1039 (c105 s h eq) (add 1042 (c106 s h eq) (add 1045 (c107 s h eq) (add 919 (c81 s h eq) (add 1048 (c108 s h eq) (add 922 (c82 s h eq) (add 925 (c83 s h eq) (add 928 (c84 s h eq) (add 937 (c86 s h eq) (add 811 (c63 s h eq) (add 814 (c64 s h eq) (add 943 (c88 s h eq) (add 946 (c89 s h eq) (add 949 (c90 s h eq) (add 952 (c91 s h eq) (add 1081 (c109 s h eq) (add 1468 (c115 s h eq) (add 1084 (c110 s h eq) (add 835 (c67 s h eq) (add 838 (c68 s h eq) (add 970 (c92 s h eq) (add 847 (c70 s h eq) (add 1105 (c111 s h eq) (add 1492 (c116 s h eq) (add 1108 (c112 s h eq) (add 853 (c73 s h eq) (add 991 (c95 s h eq) (add 994 (c96 s h eq) (add 997 (c97 s h eq) (add 1000 (c98 s h eq) (add 880 (c75 s h eq) (add 1021 (c101 s h eq) (add 1015 (c99 s h eq) (add 1018 (c100 s h eq) (add 895 (c76 s h eq) (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1654 (c973 s h eq) (add 1036 (c1009 s h eq) (add 1600 (c972 s h eq) (add 916 (c1005 s h eq) (add 832 (c978 s h eq) (add 988 (c1109 s h eq) (add 1012 (c1080 s h eq) (add 976 (c1079 s h eq) (add 1744 (c970 s h eq) (add 892 (c938 s h eq) (add 874 (c937 s h eq) (add 856 (c936 s h eq) (add 850 (c935 s h eq) (add 826 (c934 s h eq) (add 808 (c933 s h eq) (add 790 (c932 s h eq) (add 1606 (c928 s h eq) (add 1582 (c927 s h eq) (add 725 (c921 s h eq) (add 629 (c918 s h eq) (add 844 (c344 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 1558 (c198 s h eq) (add 1750 (c1103 s h eq) (add 801 (c1621 s h eq) (add 849 (c1620 s h eq) (add 898 (c545 s h eq) (add 593 (c663 s h eq) (add 701 (c802 s h eq) (add 802 (c1012 s h eq) (add 1024 (c1015 s h eq) (add 940 (c1242 s h eq) (add 1060 (c4 s h) (add 491 (c540 s h eq) (add 1642 (c1616 s h eq) (add 509 (c2 s h) (add 1570 (c7 s h) (add 0 (c994 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1623 : Cut (present s) (2^628 ||| 2^845 ||| 2^849) (2^1581 ||| 2^677) := propagate (add 901 (c77 s h eq) (add 904 (c78 s h eq) (add 1033 (c103 s h eq) (add 1039 (c105 s h eq) (add 1042 (c106 s h eq) (add 1045 (c107 s h eq) (add 919 (c81 s h eq) (add 1048 (c108 s h eq) (add 922 (c82 s h eq) (add 925 (c83 s h eq) (add 928 (c84 s h eq) (add 937 (c86 s h eq) (add 811 (c63 s h eq) (add 2350 (c173 s h eq) (add 814 (c64 s h eq) (add 943 (c88 s h eq) (add 946 (c89 s h eq) (add 949 (c90 s h eq) (add 952 (c91 s h eq) (add 1081 (c109 s h eq) (add 1468 (c115 s h eq) (add 1084 (c110 s h eq) (add 835 (c67 s h eq) (add 2374 (c174 s h eq) (add 838 (c68 s h eq) (add 970 (c92 s h eq) (add 847 (c70 s h eq) (add 1105 (c111 s h eq) (add 1492 (c116 s h eq) (add 1108 (c112 s h eq) (add 853 (c73 s h eq) (add 991 (c95 s h eq) (add 994 (c96 s h eq) (add 997 (c97 s h eq) (add 1000 (c98 s h eq) (add 880 (c75 s h eq) (add 1021 (c101 s h eq) (add 1015 (c99 s h eq) (add 1018 (c100 s h eq) (add 895 (c76 s h eq) (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 1575 (c117 s h eq) (add 1578 (c119 s h eq) (add 1593 (c122 s h eq) (add 1602 (c124 s h eq) (add 1737 (c148 s h eq) (add 1746 (c150 s h eq) (add 2133 (c170 s h eq) (add 2037 (c169 s h eq) (add 1647 (c131 s h eq) (add 1650 (c133 s h eq) (add 1557 (c1622 s h eq) (add 1036 (c1009 s h eq) (add 916 (c1005 s h eq) (add 832 (c978 s h eq) (add 1599 (c976 s h eq) (add 988 (c1109 s h eq) (add 1012 (c1080 s h eq) (add 976 (c1079 s h eq) (add 1743 (c966 s h eq) (add 892 (c938 s h eq) (add 874 (c937 s h eq) (add 856 (c936 s h eq) (add 850 (c935 s h eq) (add 826 (c934 s h eq) (add 808 (c933 s h eq) (add 790 (c932 s h eq) (add 725 (c921 s h eq) (add 629 (c918 s h eq) (add 1749 (c688 s h eq) (add 1653 (c687 s h eq) (add 844 (c344 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 1605 (c283 s h eq) (add 898 (c545 s h eq) (add 593 (c663 s h eq) (add 701 (c802 s h eq) (add 802 (c1012 s h eq) (add 1024 (c1015 s h eq) (add 940 (c1242 s h eq) (add 1060 (c4 s h) (add 491 (c540 s h eq) (add 509 (c2 s h) (add 1641 (c816 s h eq) (add 1569 (c993 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1624 : Cut (present s) (2^628 ||| 2^845 ||| 2^1060) (2^1581 ||| 2^677) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 1575 (c117 s h eq) (add 1578 (c119 s h eq) (add 1593 (c122 s h eq) (add 1602 (c124 s h eq) (add 1737 (c148 s h eq) (add 1746 (c150 s h eq) (add 2133 (c170 s h eq) (add 2037 (c169 s h eq) (add 1647 (c131 s h eq) (add 1650 (c133 s h eq) (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1035 (c1004 s h eq) (add 843 (c266 s h eq) (add 1011 (c941 s h eq) (add 849 (c1623 s h eq) (add 1569 (c1460 s h eq) (add 1557 (c1622 s h eq) (add 1654 (c973 s h eq) (add 1600 (c972 s h eq) (add 1599 (c976 s h eq) (add 1744 (c970 s h eq) (add 1743 (c966 s h eq) (add 1606 (c928 s h eq) (add 1582 (c927 s h eq) (add 725 (c921 s h eq) (add 629 (c918 s h eq) (add 1749 (c688 s h eq) (add 1653 (c687 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 491 (c540 s h eq) (add 593 (c1010 s h eq) (add 701 (c1197 s h eq) (add 1642 (c1616 s h eq) (add 509 (c2 s h) (add 1641 (c816 s h eq) (add 1750 (c997 s h eq) (add 1570 (c994 s h eq) (add 1605 (c6 s h) (add 1558 (c7 s h) (add 0 (c279 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1625 : Cut (present s) (2^509 ||| 2^845) (2^1744 ||| 2^1743 ||| 2^1654 ||| 2^1606 ||| 2^1600 ||| 2^1599 ||| 2^1582 ||| 2^1581 ||| 2^1569 ||| 2^1557) := propagate (add 1575 (c117 s h eq) (add 1578 (c119 s h eq) (add 1593 (c122 s h eq) (add 1602 (c124 s h eq) (add 1737 (c148 s h eq) (add 1746 (c150 s h eq) (add 2133 (c170 s h eq) (add 2037 (c169 s h eq) (add 1647 (c131 s h eq) (add 1650 (c133 s h eq) (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1749 (c688 s h eq) (add 1653 (c687 s h eq) (add 1641 (c816 s h eq) (add 1642 (c996 s h eq) (add 1750 (c997 s h eq) (add 1570 (c994 s h eq) (add 1605 (c6 s h) (add 1558 (c7 s h) (add 0 (c279 s h eq) (nil (present s))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1626 : Cut (present s) (2^628 ||| 2^845 ||| 2^1605) (2^1060 ||| 2^849 ||| 2^802) := propagate (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 901 (c77 s h eq) (add 904 (c78 s h eq) (add 1033 (c103 s h eq) (add 1039 (c105 s h eq) (add 1042 (c106 s h eq) (add 1045 (c107 s h eq) (add 919 (c81 s h eq) (add 1048 (c108 s h eq) (add 922 (c82 s h eq) (add 925 (c83 s h eq) (add 928 (c84 s h eq) (add 937 (c86 s h eq) (add 811 (c63 s h eq) (add 2350 (c173 s h eq) (add 814 (c64 s h eq) (add 943 (c88 s h eq) (add 946 (c89 s h eq) (add 949 (c90 s h eq) (add 952 (c91 s h eq) (add 1081 (c109 s h eq) (add 1468 (c115 s h eq) (add 1084 (c110 s h eq) (add 835 (c67 s h eq) (add 2374 (c174 s h eq) (add 838 (c68 s h eq) (add 970 (c92 s h eq) (add 847 (c70 s h eq) (add 1105 (c111 s h eq) (add 1492 (c116 s h eq) (add 1108 (c112 s h eq) (add 853 (c73 s h eq) (add 991 (c95 s h eq) (add 994 (c96 s h eq) (add 997 (c97 s h eq) (add 1000 (c98 s h eq) (add 880 (c75 s h eq) (add 1021 (c101 s h eq) (add 1015 (c99 s h eq) (add 1018 (c100 s h eq) (add 895 (c76 s h eq) (add 1654 (c973 s h eq) (add 1036 (c1009 s h eq) (add 1600 (c972 s h eq) (add 916 (c1005 s h eq) (add 832 (c978 s h eq) (add 988 (c1109 s h eq) (add 1012 (c1080 s h eq) (add 976 (c1079 s h eq) (add 1035 (c1004 s h eq) (add 1744 (c970 s h eq) (add 1011 (c941 s h eq) (add 939 (c940 s h eq) (add 892 (c938 s h eq) (add 874 (c937 s h eq) (add 856 (c936 s h eq) (add 850 (c935 s h eq) (add 826 (c934 s h eq) (add 808 (c933 s h eq) (add 790 (c932 s h eq) (add 1606 (c928 s h eq) (add 1582 (c927 s h eq) (add 831 (c922 s h eq) (add 844 (c344 s h eq) (add 843 (c266 s h eq) (add 801 (c281 s h eq) (add 1750 (c898 s h eq) (add 1642 (c1272 s h eq) (add 1570 (c1524 s h eq) (add 940 (c1619 s h eq) (add 1558 (c7 s h) (add 891 (c813 s h eq) (add 855 (c3 s h) (add 898 (c546 s h eq) (add 1024 (c1016 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1627 : Cut (present s) (2^593 ||| 2^628 ||| 2^845 ||| 2^1641) (2^1060 ||| 2^940 ||| 2^802) := propagate (add 901 (c77 s h eq) (add 904 (c78 s h eq) (add 1033 (c103 s h eq) (add 1039 (c105 s h eq) (add 1042 (c106 s h eq) (add 1045 (c107 s h eq) (add 919 (c81 s h eq) (add 1048 (c108 s h eq) (add 922 (c82 s h eq) (add 925 (c83 s h eq) (add 928 (c84 s h eq) (add 937 (c86 s h eq) (add 811 (c63 s h eq) (add 2350 (c173 s h eq) (add 814 (c64 s h eq) (add 943 (c88 s h eq) (add 946 (c89 s h eq) (add 949 (c90 s h eq) (add 952 (c91 s h eq) (add 1081 (c109 s h eq) (add 1468 (c115 s h eq) (add 1084 (c110 s h eq) (add 835 (c67 s h eq) (add 2374 (c174 s h eq) (add 838 (c68 s h eq) (add 970 (c92 s h eq) (add 847 (c70 s h eq) (add 1105 (c111 s h eq) (add 1492 (c116 s h eq) (add 1108 (c112 s h eq) (add 853 (c73 s h eq) (add 991 (c95 s h eq) (add 994 (c96 s h eq) (add 997 (c97 s h eq) (add 1000 (c98 s h eq) (add 880 (c75 s h eq) (add 1021 (c101 s h eq) (add 1015 (c99 s h eq) (add 1018 (c100 s h eq) (add 895 (c76 s h eq) (add 1036 (c1009 s h eq) (add 916 (c1005 s h eq) (add 832 (c978 s h eq) (add 988 (c1109 s h eq) (add 1012 (c1080 s h eq) (add 976 (c1079 s h eq) (add 892 (c938 s h eq) (add 874 (c937 s h eq) (add 856 (c936 s h eq) (add 850 (c935 s h eq) (add 826 (c934 s h eq) (add 808 (c933 s h eq) (add 790 (c932 s h eq) (add 844 (c344 s h eq) (add 898 (c999 s h eq) (add 1024 (c1024 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1628 : Cut (present s) (2^628 ||| 2^845) (2^1581 ||| 2^802 ||| 2^677) := propagate (add 1575 (c117 s h eq) (add 1578 (c119 s h eq) (add 1593 (c122 s h eq) (add 1602 (c124 s h eq) (add 1737 (c148 s h eq) (add 1746 (c150 s h eq) (add 1647 (c131 s h eq) (add 1650 (c133 s h eq) (add 1032 (c102 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 516 (c16 s h eq) (add 519 (c17 s h eq) (add 648 (c39 s h eq) (add 1419 (c114 s h eq) (add 651 (c40 s h eq) (add 534 (c20 s h eq) (add 537 (c21 s h eq) (add 540 (c22 s h eq) (add 543 (c23 s h eq) (add 678 (c41 s h eq) (add 423 (c9 s h eq) (add 552 (c24 s h eq) (add 1323 (c113 s h eq) (add 555 (c25 s h eq) (add 684 (c44 s h eq) (add 696 (c47 s h eq) (add 441 (c10 s h eq) (add 702 (c50 s h eq) (add 705 (c51 s h eq) (add 708 (c52 s h eq) (add 711 (c53 s h eq) (add 720 (c54 s h eq) (add 594 (c28 s h eq) (add 2133 (c170 s h eq) (add 597 (c29 s h eq) (add 726 (c57 s h eq) (add 729 (c58 s h eq) (add 732 (c59 s h eq) (add 606 (c32 s h eq) (add 735 (c60 s h eq) (add 609 (c33 s h eq) (add 612 (c34 s h eq) (add 615 (c35 s h eq) (add 498 (c13 s h eq) (add 2037 (c169 s h eq) (add 501 (c14 s h eq) (add 630 (c36 s h eq) (add 633 (c37 s h eq) (add 636 (c38 s h eq) (add 510 (c15 s h eq) (add 1582 (c927 s h eq) (add 1606 (c928 s h eq) (add 1743 (c966 s h eq) (add 1744 (c970 s h eq) (add 1599 (c976 s h eq) (add 1600 (c972 s h eq) (add 1654 (c973 s h eq) (add 1557 (c1622 s h eq) (add 1035 (c1004 s h eq) (add 843 (c266 s h eq) (add 1011 (c941 s h eq) (add 849 (c1623 s h eq) (add 1569 (c1460 s h eq) (add 509 (c1625 s h eq) (add 1060 (c1624 s h eq) (add 687 (c1115 s h eq) (add 723 (c1095 s h eq) (add 531 (c1087 s h eq) (add 585 (c1036 s h eq) (add 639 (c943 s h eq) (add 627 (c942 s h eq) (add 939 (c940 s h eq) (add 495 (c931 s h eq) (add 459 (c930 s h eq) (add 447 (c929 s h eq) (add 831 (c922 s h eq) (add 725 (c921 s h eq) (add 629 (c918 s h eq) (add 1749 (c688 s h eq) (add 1653 (c687 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 1605 (c1626 s h eq) (add 1641 (c6 s h) (add 491 (c511 s h eq) (add 591 (c606 s h eq) (add 405 (c730 s h eq) (add 801 (c817 s h eq) (add 417 (c819 s h eq) (add 489 (c821 s h eq) (add 603 (c823 s h eq) (add 855 (c833 s h eq) (add 699 (c884 s h eq) (add 940 (c1619 s h eq) (add 891 (c3 s h) (add 507 (c1086 s h eq) (add 681 (c1092 s h eq) (add 593 (c1627 s h eq) (add 701 (c2 s h) (add 513 (c1128 s h eq) (add 675 (c1133 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1629 : Cut (present s) (2^628 ||| 2^845) (2^1581 ||| 2^677) := propagate (add 849 (c1623 s h eq) (add 802 (c1628 s h eq) (add 801 (c1011 s h eq) (add 0 (c1617 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1630 : Cut (present s) (2^628 ||| 2^845) (2^677) := propagate (add 1582 (c927 s h eq) (add 1606 (c928 s h eq) (add 1600 (c972 s h eq) (add 1654 (c973 s h eq) (add 1581 (c1629 s h eq) (add 1558 (c1500 s h eq) (add 0 (c975 s h eq) (nil (present s))))))))) (by decide +kernel)
include s h eq in
private theorem c1631 : Cut (present s) (2^701 ||| 2^845 ||| 2^1558 ||| 2^1581) 0 := propagate (add 1664 (c136 s h eq) (add 1796 (c163 s h eq) (add 1670 (c137 s h eq) (add 1799 (c164 s h eq) (add 1673 (c138 s h eq) (add 1676 (c139 s h eq) (add 1679 (c140 s h eq) (add 1685 (c141 s h eq) (add 1688 (c142 s h eq) (add 1691 (c143 s h eq) (add 1694 (c144 s h eq) (add 1697 (c145 s h eq) (add 1700 (c146 s h eq) (add 1829 (c1589 s h eq) (add 1703 (c147 s h eq) (add 1832 (c165 s h eq) (add 2219 (c171 s h eq) (add 1835 (c166 s h eq) (add 1580 (c121 s h eq) (add 1838 (c167 s h eq) (add 2225 (c172 s h eq) (add 1841 (c168 s h eq) (add 1604 (c126 s h eq) (add 1616 (c127 s h eq) (add 2387 (c175 s h eq) (add 1619 (c128 s h eq) (add 1748 (c152 s h eq) (add 1622 (c129 s h eq) (add 2393 (c176 s h eq) (add 1625 (c130 s h eq) (add 1757 (c153 s h eq) (add 1760 (c154 s h eq) (add 1763 (c155 s h eq) (add 1766 (c156 s h eq) (add 1769 (c157 s h eq) (add 1772 (c158 s h eq) (add 1775 (c159 s h eq) (add 1652 (c135 s h eq) (add 1790 (c162 s h eq) (add 1784 (c160 s h eq) (add 1787 (c161 s h eq) (add 1601 (c228 s h eq) (add 1559 (c203 s h eq) (add 1793 (c237 s h eq) (add 1751 (c236 s h eq) (add 1745 (c235 s h eq) (add 1667 (c233 s h eq) (add 1661 (c232 s h eq) (add 1655 (c231 s h eq) (add 1643 (c230 s h eq) (add 1607 (c229 s h eq) (add 1595 (c227 s h eq) (add 1583 (c226 s h eq) (add 1577 (c225 s h eq) (add 1571 (c224 s h eq) (add 1649 (c669 s h eq) (add 1613 (c337 s h eq) (add 1781 (c241 s h eq) (add 1739 (c1189 s h eq) (add 0 (c8 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1632 : Cut (present s) (2^593 ||| 2^845 ||| 2^1558 ||| 2^1581) 0 := propagate (add 1664 (c136 s h eq) (add 1796 (c163 s h eq) (add 1670 (c137 s h eq) (add 1799 (c164 s h eq) (add 1673 (c138 s h eq) (add 1676 (c139 s h eq) (add 1679 (c140 s h eq) (add 1685 (c141 s h eq) (add 1688 (c142 s h eq) (add 1691 (c143 s h eq) (add 1694 (c144 s h eq) (add 1697 (c145 s h eq) (add 1700 (c146 s h eq) (add 1829 (c1589 s h eq) (add 1703 (c147 s h eq) (add 1832 (c165 s h eq) (add 2219 (c171 s h eq) (add 1835 (c166 s h eq) (add 1580 (c121 s h eq) (add 1838 (c167 s h eq) (add 2225 (c172 s h eq) (add 1841 (c168 s h eq) (add 1604 (c126 s h eq) (add 1616 (c127 s h eq) (add 2387 (c175 s h eq) (add 1619 (c128 s h eq) (add 1748 (c152 s h eq) (add 1622 (c129 s h eq) (add 2393 (c176 s h eq) (add 1625 (c130 s h eq) (add 1757 (c153 s h eq) (add 1760 (c154 s h eq) (add 1763 (c155 s h eq) (add 1766 (c156 s h eq) (add 1769 (c157 s h eq) (add 1772 (c158 s h eq) (add 1775 (c159 s h eq) (add 1652 (c135 s h eq) (add 1790 (c162 s h eq) (add 1784 (c160 s h eq) (add 1787 (c161 s h eq) (add 1601 (c228 s h eq) (add 1559 (c203 s h eq) (add 1793 (c237 s h eq) (add 1751 (c236 s h eq) (add 1745 (c235 s h eq) (add 1667 (c233 s h eq) (add 1661 (c232 s h eq) (add 1655 (c231 s h eq) (add 1643 (c230 s h eq) (add 1607 (c229 s h eq) (add 1595 (c227 s h eq) (add 1583 (c226 s h eq) (add 1577 (c225 s h eq) (add 1571 (c224 s h eq) (add 1649 (c669 s h eq) (add 1613 (c337 s h eq) (add 1781 (c240 s h eq) (add 1739 (c1217 s h eq) (add 0 (c8 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1633 : Cut (present s) (2^688 ||| 2^845 ||| 2^1558 ||| 2^1581) (2^677) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 1032 (c102 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 516 (c16 s h eq) (add 519 (c17 s h eq) (add 648 (c39 s h eq) (add 1419 (c114 s h eq) (add 651 (c40 s h eq) (add 534 (c20 s h eq) (add 537 (c21 s h eq) (add 540 (c22 s h eq) (add 543 (c23 s h eq) (add 678 (c41 s h eq) (add 423 (c9 s h eq) (add 552 (c24 s h eq) (add 1323 (c113 s h eq) (add 555 (c25 s h eq) (add 684 (c44 s h eq) (add 696 (c47 s h eq) (add 441 (c10 s h eq) (add 702 (c50 s h eq) (add 705 (c51 s h eq) (add 708 (c52 s h eq) (add 711 (c53 s h eq) (add 720 (c54 s h eq) (add 594 (c28 s h eq) (add 2133 (c170 s h eq) (add 597 (c29 s h eq) (add 726 (c57 s h eq) (add 729 (c58 s h eq) (add 732 (c59 s h eq) (add 606 (c32 s h eq) (add 735 (c60 s h eq) (add 609 (c33 s h eq) (add 612 (c34 s h eq) (add 615 (c35 s h eq) (add 498 (c13 s h eq) (add 2037 (c169 s h eq) (add 501 (c14 s h eq) (add 630 (c36 s h eq) (add 633 (c37 s h eq) (add 636 (c38 s h eq) (add 510 (c15 s h eq) (add 593 (c1632 s h eq) (add 701 (c1631 s h eq) (add 417 (c811 s h eq) (add 801 (c808 s h eq) (add 629 (c207 s h eq) (add 1011 (c212 s h eq) (add 495 (c218 s h eq) (add 489 (c217 s h eq) (add 447 (c216 s h eq) (add 405 (c215 s h eq) (add 1035 (c213 s h eq) (add 939 (c211 s h eq) (add 855 (c210 s h eq) (add 831 (c209 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 843 (c266 s h eq) (add 509 (c1371 s h eq) (add 725 (c1377 s h eq) (add 507 (c1385 s h eq) (add 591 (c1386 s h eq) (add 627 (c1387 s h eq) (add 639 (c1388 s h eq) (add 687 (c1390 s h eq) (add 723 (c1391 s h eq) (add 513 (c1404 s h eq) (add 585 (c1406 s h eq) (add 681 (c1408 s h eq) (add 699 (c1409 s h eq) (add 491 (c2 s h) (add 891 (c485 s h eq) (add 531 (c499 s h eq) (add 603 (c501 s h eq) (add 675 (c1389 s h eq) (add 849 (c3 s h) (add 459 (c0 s h) (add 0 (c1350 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1634 : Cut (present s) (2^491 ||| 2^845 ||| 2^1558 ||| 2^1581) (2^508) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 677 (c1615 s h eq) (add 688 (c1633 s h eq) (add 801 (c808 s h eq) (add 676 (c1162 s h eq) (add 1011 (c212 s h eq) (add 1582 (c1258 s h eq) (add 1606 (c1259 s h eq) (add 1642 (c1260 s h eq) (add 1570 (c845 s h eq) (add 700 (c1607 s h eq) (add 724 (c1429 s h eq) (add 682 (c1338 s h eq) (add 1035 (c213 s h eq) (add 939 (c211 s h eq) (add 855 (c210 s h eq) (add 831 (c209 s h eq) (add 628 (c1630 s h eq) (add 843 (c266 s h eq) (add 490 (c177 s h eq) (add 891 (c485 s h eq) (add 592 (c1 s h) (add 849 (c3 s h) (add 0 (c804 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1635 : Cut (present s) (2^725 ||| 2^1581) (2^688 ||| 2^676 ||| 2^628 ||| 2^508) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 1582 (c1258 s h eq) (add 1606 (c1259 s h eq) (add 1642 (c1260 s h eq) (add 1570 (c845 s h eq) (add 700 (c1607 s h eq) (add 724 (c1429 s h eq) (add 682 (c1338 s h eq) (add 490 (c179 s h eq) (add 592 (c762 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1636 : Cut (present s) (2^845 ||| 2^1558 ||| 2^1581) (2^508) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 686 (c46 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 1664 (c136 s h eq) (add 1796 (c163 s h eq) (add 1670 (c137 s h eq) (add 1799 (c164 s h eq) (add 1673 (c138 s h eq) (add 1676 (c139 s h eq) (add 1679 (c140 s h eq) (add 1685 (c141 s h eq) (add 1688 (c142 s h eq) (add 1691 (c143 s h eq) (add 1694 (c144 s h eq) (add 1697 (c145 s h eq) (add 1700 (c146 s h eq) (add 1829 (c1589 s h eq) (add 1703 (c147 s h eq) (add 1832 (c165 s h eq) (add 2219 (c171 s h eq) (add 1835 (c166 s h eq) (add 1580 (c121 s h eq) (add 1838 (c167 s h eq) (add 2225 (c172 s h eq) (add 1841 (c168 s h eq) (add 1604 (c126 s h eq) (add 1616 (c127 s h eq) (add 2387 (c175 s h eq) (add 1619 (c128 s h eq) (add 1748 (c152 s h eq) (add 1622 (c129 s h eq) (add 2393 (c176 s h eq) (add 1625 (c130 s h eq) (add 1757 (c153 s h eq) (add 1760 (c154 s h eq) (add 1763 (c155 s h eq) (add 1766 (c156 s h eq) (add 1769 (c157 s h eq) (add 1772 (c158 s h eq) (add 1775 (c159 s h eq) (add 1652 (c135 s h eq) (add 1790 (c162 s h eq) (add 1784 (c160 s h eq) (add 1787 (c161 s h eq) (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 1582 (c1258 s h eq) (add 1606 (c1259 s h eq) (add 1642 (c1260 s h eq) (add 1570 (c845 s h eq) (add 700 (c1607 s h eq) (add 724 (c1429 s h eq) (add 682 (c1338 s h eq) (add 1793 (c237 s h eq) (add 1751 (c236 s h eq) (add 1745 (c235 s h eq) (add 1667 (c233 s h eq) (add 1661 (c232 s h eq) (add 1655 (c231 s h eq) (add 1643 (c230 s h eq) (add 1607 (c229 s h eq) (add 1595 (c227 s h eq) (add 1583 (c226 s h eq) (add 1577 (c225 s h eq) (add 1571 (c224 s h eq) (add 677 (c1615 s h eq) (add 628 (c1630 s h eq) (add 1649 (c669 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 1613 (c337 s h eq) (add 1559 (c203 s h eq) (add 629 (c207 s h eq) (add 676 (c1162 s h eq) (add 1601 (c228 s h eq) (add 701 (c1631 s h eq) (add 593 (c1632 s h eq) (add 688 (c1633 s h eq) (add 491 (c1634 s h eq) (add 725 (c1635 s h eq) (add 509 (c2 s h) (add 1781 (c239 s h eq) (add 1739 (c8 s h) (add 490 (c234 s h eq) (add 592 (c812 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1637 : Cut (present s) (2^845 ||| 2^1581) (2^508) := propagate (add 1664 (c136 s h eq) (add 1796 (c163 s h eq) (add 1670 (c137 s h eq) (add 1799 (c164 s h eq) (add 1673 (c138 s h eq) (add 1676 (c139 s h eq) (add 1679 (c140 s h eq) (add 1685 (c141 s h eq) (add 1688 (c142 s h eq) (add 1691 (c143 s h eq) (add 1694 (c144 s h eq) (add 1697 (c145 s h eq) (add 1700 (c146 s h eq) (add 1829 (c1589 s h eq) (add 1703 (c147 s h eq) (add 1832 (c165 s h eq) (add 2219 (c171 s h eq) (add 1835 (c166 s h eq) (add 1580 (c121 s h eq) (add 1838 (c167 s h eq) (add 2225 (c172 s h eq) (add 1841 (c168 s h eq) (add 1604 (c126 s h eq) (add 1616 (c127 s h eq) (add 2387 (c175 s h eq) (add 1619 (c128 s h eq) (add 1748 (c152 s h eq) (add 1622 (c129 s h eq) (add 2393 (c176 s h eq) (add 1625 (c130 s h eq) (add 1757 (c153 s h eq) (add 1760 (c154 s h eq) (add 1763 (c155 s h eq) (add 1766 (c156 s h eq) (add 1769 (c157 s h eq) (add 1772 (c158 s h eq) (add 1775 (c159 s h eq) (add 1652 (c135 s h eq) (add 1790 (c162 s h eq) (add 1784 (c160 s h eq) (add 1787 (c161 s h eq) (add 1649 (c669 s h eq) (add 1613 (c337 s h eq) (add 1571 (c224 s h eq) (add 1577 (c225 s h eq) (add 1583 (c226 s h eq) (add 1595 (c227 s h eq) (add 1607 (c229 s h eq) (add 1643 (c230 s h eq) (add 1655 (c231 s h eq) (add 1661 (c232 s h eq) (add 1667 (c233 s h eq) (add 1745 (c235 s h eq) (add 1751 (c236 s h eq) (add 1793 (c237 s h eq) (add 1654 (c436 s h eq) (add 1582 (c1258 s h eq) (add 1606 (c1259 s h eq) (add 1558 (c1636 s h eq) (add 1600 (c1500 s h eq) (add 1601 (c391 s h eq) (add 1739 (c395 s h eq) (add 1781 (c397 s h eq) (add 1559 (c402 s h eq) (add 0 (c8 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1638 : Cut (present s) (2^845 ||| 2^1559 ||| 2^1600) (2^508) := propagate (add 1575 (c117 s h eq) (add 1578 (c119 s h eq) (add 1593 (c122 s h eq) (add 1602 (c124 s h eq) (add 1737 (c148 s h eq) (add 1746 (c150 s h eq) (add 2133 (c170 s h eq) (add 2037 (c169 s h eq) (add 1647 (c131 s h eq) (add 1650 (c133 s h eq) (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 701 (c1138 s h eq) (add 725 (c758 s h eq) (add 1557 (c389 s h eq) (add 1581 (c1637 s h eq) (add 677 (c1615 s h eq) (add 1749 (c688 s h eq) (add 1653 (c687 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 843 (c266 s h eq) (add 593 (c361 s h eq) (add 849 (c363 s h eq) (add 1599 (c367 s h eq) (add 1605 (c368 s h eq) (add 1011 (c382 s h eq) (add 1035 (c1119 s h eq) (add 629 (c681 s h eq) (add 1743 (c406 s h eq) (add 1569 (c1460 s h eq) (add 1641 (c6 s h) (add 491 (c511 s h eq) (add 509 (c816 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1639 : Cut (present s) (2^491 ||| 2^845 ||| 2^1559) (2^1654 ||| 2^1606 ||| 2^1600 ||| 2^1581 ||| 2^1558) := propagate (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1575 (c117 s h eq) (add 1578 (c119 s h eq) (add 1593 (c122 s h eq) (add 1602 (c124 s h eq) (add 1737 (c148 s h eq) (add 1746 (c150 s h eq) (add 2133 (c170 s h eq) (add 2037 (c169 s h eq) (add 1647 (c131 s h eq) (add 1650 (c133 s h eq) (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 1557 (c389 s h eq) (add 1749 (c688 s h eq) (add 1653 (c687 s h eq) (add 843 (c266 s h eq) (add 891 (c485 s h eq) (add 1569 (c491 s h eq) (add 1570 (c492 s h eq) (add 1582 (c493 s h eq) (add 1642 (c494 s h eq) (add 1641 (c511 s h eq) (add 1750 (c513 s h eq) (add 855 (c531 s h eq) (add 1035 (c971 s h eq) (add 801 (c1254 s h eq) (add 1744 (c7 s h) (add 831 (c559 s h eq) (add 1743 (c1264 s h eq) (add 1605 (c1273 s h eq) (add 1599 (c6 s h) (add 849 (c245 s h eq) (add 939 (c246 s h eq) (add 1011 (c247 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1640 : Cut (present s) (2^593 ||| 2^845 ||| 2^1559 ||| 2^1641) (2^1654 ||| 2^1606 ||| 2^1600 ||| 2^1558 ||| 2^1035) := propagate (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 831 (c1278 s h eq) (add 939 (c1276 s h eq) (add 849 (c663 s h eq) (add 1744 (c631 s h eq) (add 1011 (c350 s h eq) (add 843 (c266 s h eq) (add 801 (c817 s h eq) (add 855 (c833 s h eq) (add 1582 (c1280 s h eq) (add 1642 (c1282 s h eq) (add 1570 (c871 s h eq) (add 891 (c3 s h) (add 1750 (c7 s h) (add 0 (c1111 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1641 : Cut (present s) (2^1559 ||| 2^1605) (2^1744 ||| 2^1654 ||| 2^1606 ||| 2^1600 ||| 2^1558) := propagate (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1750 (c898 s h eq) (add 1582 (c1270 s h eq) (add 1642 (c1272 s h eq) (add 1570 (c870 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1642 : Cut (present s) (2^593 ||| 2^845 ||| 2^1559 ||| 2^1641) (2^1600) := propagate (add 1606 (c630 s h eq) (add 1654 (c431 s h eq) (add 1558 (c203 s h eq) (add 1035 (c834 s h eq) (add 0 (c1640 s h eq) (nil (present s))))))) (by decide +kernel)
include s h eq in
private theorem c1643 : Cut (present s) (2^593 ||| 2^845 ||| 2^1559) (2^1600 ||| 2^1581) := propagate (add 1575 (c117 s h eq) (add 1578 (c119 s h eq) (add 1593 (c122 s h eq) (add 1602 (c124 s h eq) (add 1737 (c148 s h eq) (add 1746 (c150 s h eq) (add 2133 (c170 s h eq) (add 2037 (c169 s h eq) (add 1647 (c131 s h eq) (add 1650 (c133 s h eq) (add 1557 (c389 s h eq) (add 1558 (c203 s h eq) (add 1749 (c688 s h eq) (add 1653 (c687 s h eq) (add 843 (c266 s h eq) (add 1599 (c242 s h eq) (add 1743 (c308 s h eq) (add 1011 (c350 s h eq) (add 1654 (c431 s h eq) (add 1606 (c630 s h eq) (add 1744 (c631 s h eq) (add 849 (c663 s h eq) (add 1605 (c1641 s h eq) (add 1641 (c1642 s h eq) (add 1569 (c6 s h) (add 1035 (c659 s h eq) (add 0 (c1460 s h eq) (nil (present s))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1644 : Cut (present s) (2^845 ||| 2^1569) (2^725 ||| 2^701 ||| 2^593 ||| 2^508) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 677 (c1615 s h eq) (add 628 (c1630 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 843 (c266 s h eq) (add 490 (c182 s h eq) (add 491 (c491 s h eq) (add 831 (c548 s h eq) (add 939 (c623 s h eq) (add 801 (c655 s h eq) (add 855 (c657 s h eq) (add 891 (c658 s h eq) (add 1035 (c659 s h eq) (add 724 (c1428 s h eq) (add 700 (c1466 s h eq) (add 509 (c993 s h eq) (add 629 (c2 s h) (add 1011 (c351 s h eq) (add 682 (c1329 s h eq) (add 688 (c1373 s h eq) (add 676 (c1468 s h eq) (add 849 (c3 s h) (add 592 (c1 s h) (add 0 (c804 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1645 : Cut (present s) (2^845 ||| 2^1559 ||| 2^1641) (2^593 ||| 2^508) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 1600 (c1638 s h eq) (add 701 (c1138 s h eq) (add 725 (c758 s h eq) (add 1558 (c203 s h eq) (add 677 (c1615 s h eq) (add 628 (c1630 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 843 (c266 s h eq) (add 490 (c183 s h eq) (add 1654 (c439 s h eq) (add 491 (c511 s h eq) (add 939 (c625 s h eq) (add 509 (c816 s h eq) (add 801 (c817 s h eq) (add 855 (c833 s h eq) (add 1035 (c834 s h eq) (add 1582 (c1280 s h eq) (add 1606 (c1281 s h eq) (add 1642 (c1282 s h eq) (add 688 (c1398 s h eq) (add 1570 (c871 s h eq) (add 629 (c2 s h) (add 700 (c1607 s h eq) (add 1011 (c351 s h eq) (add 831 (c673 s h eq) (add 1744 (c683 s h eq) (add 682 (c1329 s h eq) (add 724 (c1425 s h eq) (add 1750 (c7 s h) (add 891 (c1111 s h eq) (add 592 (c903 s h eq) (add 849 (c3 s h) (add 676 (c1 s h) (add 0 (c1248 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1646 : Cut (present s) (2^845 ||| 2^939) (2^1641 ||| 2^1581 ||| 2^1569 ||| 2^1557) := propagate (add 1575 (c117 s h eq) (add 1578 (c119 s h eq) (add 1593 (c122 s h eq) (add 1602 (c124 s h eq) (add 1737 (c148 s h eq) (add 1746 (c150 s h eq) (add 2133 (c170 s h eq) (add 2037 (c169 s h eq) (add 1647 (c131 s h eq) (add 1650 (c133 s h eq) (add 1749 (c688 s h eq) (add 1653 (c687 s h eq) (add 1599 (c246 s h eq) (add 1743 (c339 s h eq) (add 1605 (c624 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1647 : Cut (present s) (2^629 ||| 2^845 ||| 2^1559) (2^1641 ||| 2^1600 ||| 2^1581 ||| 2^1569) := propagate (add 1575 (c117 s h eq) (add 1578 (c119 s h eq) (add 1593 (c122 s h eq) (add 1602 (c124 s h eq) (add 1737 (c148 s h eq) (add 1746 (c150 s h eq) (add 2133 (c170 s h eq) (add 2037 (c169 s h eq) (add 1647 (c131 s h eq) (add 1650 (c133 s h eq) (add 1557 (c389 s h eq) (add 1558 (c203 s h eq) (add 1749 (c688 s h eq) (add 1653 (c687 s h eq) (add 1743 (c309 s h eq) (add 1744 (c683 s h eq) (add 1654 (c682 s h eq) (add 1599 (c686 s h eq) (add 1605 (c6 s h) (add 1606 (c1271 s h eq) (add 0 (c1641 s h eq) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1648 : Cut (present s) (2^1559 ||| 2^1605) (2^1600) := propagate (add 1558 (c203 s h eq) (add 1654 (c438 s h eq) (add 1606 (c1271 s h eq) (add 1744 (c1273 s h eq) (add 0 (c1641 s h eq) (nil (present s))))))) (by decide +kernel)
include s h eq in
private theorem c1649 : Cut (present s) (2^845 ||| 2^1559) (2^1654 ||| 2^1606 ||| 2^1581 ||| 2^1035 ||| 2^1011 ||| 2^849 ||| 2^831 ||| 2^801 ||| 2^508) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 843 (c266 s h eq) (add 1557 (c389 s h eq) (add 725 (c758 s h eq) (add 701 (c1138 s h eq) (add 1600 (c1638 s h eq) (add 593 (c1643 s h eq) (add 1569 (c1644 s h eq) (add 1641 (c1645 s h eq) (add 939 (c1646 s h eq) (add 1570 (c1524 s h eq) (add 629 (c1647 s h eq) (add 1558 (c203 s h eq) (add 677 (c1615 s h eq) (add 628 (c1630 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 491 (c1639 s h eq) (add 509 (c2 s h) (add 891 (c835 s h eq) (add 1642 (c996 s h eq) (add 1750 (c997 s h eq) (add 682 (c1328 s h eq) (add 688 (c1371 s h eq) (add 700 (c1412 s h eq) (add 855 (c3 s h) (add 490 (c273 s h eq) (add 1582 (c1193 s h eq) (add 676 (c1249 s h eq) (add 1744 (c7 s h) (add 592 (c770 s h eq) (add 724 (c1437 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1650 : Cut (present s) (2^509 ||| 2^845) (2^1035 ||| 2^1011 ||| 2^939 ||| 2^849 ||| 2^831 ||| 2^801 ||| 2^724 ||| 2^700 ||| 2^688 ||| 2^592 ||| 2^508 ||| 2^490) := propagate (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 677 (c1615 s h eq) (add 628 (c1630 s h eq) (add 843 (c266 s h eq) (add 891 (c835 s h eq) (add 682 (c1328 s h eq) (add 855 (c3 s h) (add 676 (c1 s h) (add 0 (c1249 s h eq) (nil (present s)))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1651 : Cut (present s) (2^845 ||| 2^1559 ||| 2^1654) (2^1581 ||| 2^508) := propagate (add 1575 (c117 s h eq) (add 1578 (c119 s h eq) (add 1593 (c122 s h eq) (add 1602 (c124 s h eq) (add 1737 (c148 s h eq) (add 1746 (c150 s h eq) (add 2133 (c170 s h eq) (add 2037 (c169 s h eq) (add 1647 (c131 s h eq) (add 1650 (c133 s h eq) (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 1600 (c1638 s h eq) (add 1605 (c1648 s h eq) (add 725 (c758 s h eq) (add 701 (c1138 s h eq) (add 593 (c1643 s h eq) (add 1569 (c1644 s h eq) (add 1641 (c1645 s h eq) (add 629 (c1647 s h eq) (add 1557 (c389 s h eq) (add 939 (c1646 s h eq) (add 677 (c1615 s h eq) (add 1749 (c688 s h eq) (add 1653 (c687 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 843 (c266 s h eq) (add 1599 (c437 s h eq) (add 849 (c528 s h eq) (add 1035 (c529 s h eq) (add 592 (c769 s h eq) (add 688 (c1383 s h eq) (add 700 (c1422 s h eq) (add 724 (c1436 s h eq) (add 1011 (c722 s h eq) (add 490 (c446 s h eq) (add 1743 (c6 s h) (add 831 (c311 s h eq) (add 801 (c1263 s h eq) (add 509 (c1650 s h eq) (add 491 (c2 s h) (add 891 (c485 s h eq) (add 855 (c531 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1652 : Cut (present s) (2^831 ||| 2^845) (2^1641 ||| 2^1605 ||| 2^1581 ||| 2^1569 ||| 2^1557) := propagate (add 1575 (c117 s h eq) (add 1578 (c119 s h eq) (add 1593 (c122 s h eq) (add 1602 (c124 s h eq) (add 1737 (c148 s h eq) (add 1746 (c150 s h eq) (add 2133 (c170 s h eq) (add 2037 (c169 s h eq) (add 1647 (c131 s h eq) (add 1650 (c133 s h eq) (add 1749 (c688 s h eq) (add 1653 (c687 s h eq) (add 1599 (c244 s h eq) (add 1743 (c311 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1653 : Cut (present s) (2^845 ||| 2^1606) (2^1641 ||| 2^1605 ||| 2^1581 ||| 2^1569 ||| 2^1557) := propagate (add 1575 (c117 s h eq) (add 1578 (c119 s h eq) (add 1593 (c122 s h eq) (add 1602 (c124 s h eq) (add 1737 (c148 s h eq) (add 1746 (c150 s h eq) (add 2133 (c170 s h eq) (add 2037 (c169 s h eq) (add 1647 (c131 s h eq) (add 1650 (c133 s h eq) (add 1749 (c688 s h eq) (add 1653 (c687 s h eq) (add 1599 (c969 s h eq) (add 1743 (c1262 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1654 : Cut (present s) (2^1743) (2^1750 ||| 2^1654 ||| 2^1642 ||| 2^1606 ||| 2^1600 ||| 2^1570 ||| 2^1558) := propagate (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1582 (c1160 s h eq) (add 1744 (c1264 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1655 : Cut (present s) (2^845 ||| 2^1559) (2^1581 ||| 2^508) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 1575 (c117 s h eq) (add 1578 (c119 s h eq) (add 1593 (c122 s h eq) (add 1602 (c124 s h eq) (add 1737 (c148 s h eq) (add 1746 (c150 s h eq) (add 2133 (c170 s h eq) (add 2037 (c169 s h eq) (add 1647 (c131 s h eq) (add 1650 (c133 s h eq) (add 677 (c1615 s h eq) (add 1749 (c688 s h eq) (add 1653 (c687 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 1558 (c203 s h eq) (add 1557 (c389 s h eq) (add 725 (c758 s h eq) (add 701 (c1138 s h eq) (add 1600 (c1638 s h eq) (add 593 (c1643 s h eq) (add 1569 (c1644 s h eq) (add 1641 (c1645 s h eq) (add 629 (c1647 s h eq) (add 1605 (c1648 s h eq) (add 1654 (c1651 s h eq) (add 831 (c1652 s h eq) (add 1606 (c1653 s h eq) (add 491 (c1639 s h eq) (add 509 (c2 s h) (add 801 (c987 s h eq) (add 1642 (c996 s h eq) (add 1750 (c997 s h eq) (add 1570 (c994 s h eq) (add 1743 (c1654 s h eq) (add 1599 (c6 s h) (add 849 (c245 s h eq) (add 1011 (c247 s h eq) (add 1035 (c1649 s h eq) (add 0 (c988 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1656 : Cut (present s) (2^509 ||| 2^845) (2^1035 ||| 2^1011 ||| 2^939 ||| 2^849 ||| 2^831 ||| 2^801 ||| 2^724 ||| 2^592 ||| 2^508) := propagate (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 843 (c266 s h eq) (add 891 (c835 s h eq) (add 688 (c1371 s h eq) (add 700 (c1412 s h eq) (add 490 (c1650 s h eq) (add 855 (c3 s h) (add 0 (c273 s h eq) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1657 : Cut (present s) (2^845 ||| 2^855) (2^724 ||| 2^629 ||| 2^593 ||| 2^592 ||| 2^509 ||| 2^508) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 677 (c1615 s h eq) (add 628 (c1630 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 725 (c271 s h eq) (add 490 (c273 s h eq) (add 491 (c531 s h eq) (add 676 (c1249 s h eq) (add 701 (c2 s h) (add 682 (c1332 s h eq) (add 688 (c1376 s h eq) (add 700 (c1413 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1658 : Cut (present s) (2^845) (2^1743 ||| 2^1641 ||| 2^1605 ||| 2^1569 ||| 2^1557 ||| 2^508) := propagate (add 1575 (c117 s h eq) (add 1578 (c119 s h eq) (add 1593 (c122 s h eq) (add 1602 (c124 s h eq) (add 1737 (c148 s h eq) (add 1746 (c150 s h eq) (add 2133 (c170 s h eq) (add 2037 (c169 s h eq) (add 1647 (c131 s h eq) (add 1650 (c133 s h eq) (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 1581 (c1637 s h eq) (add 939 (c1646 s h eq) (add 677 (c1615 s h eq) (add 628 (c1630 s h eq) (add 1749 (c688 s h eq) (add 1653 (c687 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 843 (c266 s h eq) (add 831 (c1652 s h eq) (add 1599 (c6 s h) (add 593 (c242 s h eq) (add 801 (c243 s h eq) (add 849 (c245 s h eq) (add 1011 (c247 s h eq) (add 1035 (c248 s h eq) (add 592 (c764 s h eq) (add 724 (c1520 s h eq) (add 629 (c686 s h eq) (add 509 (c1656 s h eq) (add 855 (c1657 s h eq) (add 891 (c3 s h) (add 490 (c195 s h eq) (add 491 (c485 s h eq) (add 725 (c738 s h eq) (add 701 (c2 s h) (add 682 (c1332 s h eq) (add 688 (c1376 s h eq) (add 700 (c1413 s h eq) (add 676 (c1183 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1659 : Cut (present s) (2^845 ||| 2^1599) (2^508) := propagate (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 677 (c1615 s h eq) (add 628 (c1630 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 843 (c266 s h eq) (add 593 (c242 s h eq) (add 801 (c243 s h eq) (add 831 (c244 s h eq) (add 849 (c245 s h eq) (add 939 (c246 s h eq) (add 1011 (c247 s h eq) (add 1035 (c248 s h eq) (add 592 (c764 s h eq) (add 724 (c1520 s h eq) (add 629 (c686 s h eq) (add 509 (c1656 s h eq) (add 855 (c1657 s h eq) (add 891 (c3 s h) (add 490 (c195 s h eq) (add 491 (c485 s h eq) (add 725 (c738 s h eq) (add 701 (c2 s h) (add 682 (c1332 s h eq) (add 688 (c1376 s h eq) (add 700 (c1413 s h eq) (add 676 (c1183 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1660 : Cut (present s) (2^701 ||| 2^891) (2^724 ||| 2^700 ||| 2^688 ||| 2^628 ||| 2^592 ||| 2^508) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 490 (c195 s h eq) (add 682 (c1332 s h eq) (add 676 (c1181 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1661 : Cut (present s) (2^629 ||| 2^845 ||| 2^891) (2^1570 ||| 2^1035 ||| 2^1011 ||| 2^939 ||| 2^855 ||| 2^849 ||| 2^831 ||| 2^724 ||| 2^700 ||| 2^688 ||| 2^592 ||| 2^508) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1750 (c1111 s h eq) (add 490 (c195 s h eq) (add 843 (c266 s h eq) (add 1569 (c1460 s h eq) (add 677 (c1615 s h eq) (add 628 (c1630 s h eq) (add 1743 (c309 s h eq) (add 1582 (c680 s h eq) (add 1744 (c683 s h eq) (add 682 (c1329 s h eq) (add 1654 (c682 s h eq) (add 1600 (c681 s h eq) (add 676 (c1 s h) (add 1606 (c1143 s h eq) (add 1605 (c1288 s h eq) (add 1642 (c1458 s h eq) (add 1641 (c1225 s h eq) (add 1558 (c7 s h) (add 1557 (c1658 s h eq) (add 0 (c198 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1662 : Cut (present s) (2^593 ||| 2^676 ||| 2^845 ||| 2^891) (2^1570 ||| 2^1035 ||| 2^1011 ||| 2^939 ||| 2^855 ||| 2^849 ||| 2^831 ||| 2^508) := propagate (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1744 (c631 s h eq) (add 1606 (c630 s h eq) (add 1654 (c431 s h eq) (add 1600 (c361 s h eq) (add 1743 (c308 s h eq) (add 1750 (c1111 s h eq) (add 843 (c266 s h eq) (add 1569 (c1460 s h eq) (add 1582 (c1142 s h eq) (add 1605 (c1288 s h eq) (add 1642 (c1458 s h eq) (add 1641 (c1225 s h eq) (add 1558 (c7 s h) (add 1557 (c1658 s h eq) (add 0 (c198 s h eq) (nil (present s))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1663 : Cut (present s) (2^845 ||| 2^891) (2^1570 ||| 2^1035 ||| 2^1011 ||| 2^939 ||| 2^855 ||| 2^849 ||| 2^831 ||| 2^724 ||| 2^700 ||| 2^688 ||| 2^592 ||| 2^508) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 516 (c16 s h eq) (add 519 (c17 s h eq) (add 648 (c39 s h eq) (add 1419 (c114 s h eq) (add 651 (c40 s h eq) (add 534 (c20 s h eq) (add 537 (c21 s h eq) (add 540 (c22 s h eq) (add 543 (c23 s h eq) (add 678 (c41 s h eq) (add 423 (c9 s h eq) (add 552 (c24 s h eq) (add 1323 (c113 s h eq) (add 555 (c25 s h eq) (add 684 (c44 s h eq) (add 696 (c47 s h eq) (add 441 (c10 s h eq) (add 702 (c50 s h eq) (add 705 (c51 s h eq) (add 708 (c52 s h eq) (add 711 (c53 s h eq) (add 720 (c54 s h eq) (add 594 (c28 s h eq) (add 2133 (c170 s h eq) (add 597 (c29 s h eq) (add 726 (c57 s h eq) (add 729 (c58 s h eq) (add 732 (c59 s h eq) (add 606 (c32 s h eq) (add 735 (c60 s h eq) (add 609 (c33 s h eq) (add 612 (c34 s h eq) (add 615 (c35 s h eq) (add 498 (c13 s h eq) (add 2037 (c169 s h eq) (add 501 (c14 s h eq) (add 630 (c36 s h eq) (add 633 (c37 s h eq) (add 636 (c38 s h eq) (add 510 (c15 s h eq) (add 687 (c1093 s h eq) (add 681 (c1092 s h eq) (add 627 (c1091 s h eq) (add 603 (c1090 s h eq) (add 585 (c1088 s h eq) (add 507 (c1086 s h eq) (add 495 (c1085 s h eq) (add 459 (c1029 s h eq) (add 447 (c1028 s h eq) (add 417 (c1027 s h eq) (add 509 (c835 s h eq) (add 725 (c738 s h eq) (add 405 (c728 s h eq) (add 491 (c485 s h eq) (add 490 (c195 s h eq) (add 677 (c1615 s h eq) (add 628 (c1630 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 701 (c1660 s h eq) (add 629 (c1661 s h eq) (add 593 (c2 s h) (add 531 (c635 s h eq) (add 591 (c636 s h eq) (add 639 (c638 s h eq) (add 723 (c1042 s h eq) (add 676 (c1662 s h eq) (add 682 (c1 s h) (add 489 (c1342 s h eq) (add 513 (c1344 s h eq) (add 675 (c1347 s h eq) (add 699 (c1349 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1664 : Cut (present s) (2^592 ||| 2^845 ||| 2^891) (2^1570 ||| 2^1569 ||| 2^508) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 686 (c46 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1575 (c117 s h eq) (add 1578 (c119 s h eq) (add 1593 (c122 s h eq) (add 1602 (c124 s h eq) (add 1737 (c148 s h eq) (add 1746 (c150 s h eq) (add 2133 (c170 s h eq) (add 2037 (c169 s h eq) (add 1647 (c131 s h eq) (add 1650 (c133 s h eq) (add 1664 (c136 s h eq) (add 1796 (c163 s h eq) (add 1670 (c137 s h eq) (add 1799 (c164 s h eq) (add 1673 (c138 s h eq) (add 1676 (c139 s h eq) (add 1679 (c140 s h eq) (add 1685 (c141 s h eq) (add 1688 (c142 s h eq) (add 1691 (c143 s h eq) (add 1694 (c144 s h eq) (add 1697 (c145 s h eq) (add 1700 (c146 s h eq) (add 1829 (c1589 s h eq) (add 1703 (c147 s h eq) (add 1832 (c165 s h eq) (add 2219 (c171 s h eq) (add 1835 (c166 s h eq) (add 1580 (c121 s h eq) (add 1838 (c167 s h eq) (add 2225 (c172 s h eq) (add 1841 (c168 s h eq) (add 1604 (c126 s h eq) (add 1616 (c127 s h eq) (add 2387 (c175 s h eq) (add 1619 (c128 s h eq) (add 1748 (c152 s h eq) (add 1622 (c129 s h eq) (add 2393 (c176 s h eq) (add 1625 (c130 s h eq) (add 1757 (c153 s h eq) (add 1760 (c154 s h eq) (add 1763 (c155 s h eq) (add 1766 (c156 s h eq) (add 1769 (c157 s h eq) (add 1772 (c158 s h eq) (add 1775 (c159 s h eq) (add 1652 (c135 s h eq) (add 1790 (c162 s h eq) (add 1784 (c160 s h eq) (add 1787 (c161 s h eq) (add 1750 (c1111 s h eq) (add 509 (c835 s h eq) (add 725 (c738 s h eq) (add 491 (c485 s h eq) (add 1571 (c410 s h eq) (add 1599 (c1659 s h eq) (add 1581 (c1637 s h eq) (add 1559 (c1655 s h eq) (add 677 (c1615 s h eq) (add 1749 (c688 s h eq) (add 1653 (c687 s h eq) (add 1649 (c669 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 1613 (c337 s h eq) (add 593 (c759 s h eq) (add 701 (c761 s h eq) (add 1582 (c765 s h eq) (add 1600 (c766 s h eq) (add 1606 (c767 s h eq) (add 1642 (c768 s h eq) (add 1654 (c769 s h eq) (add 1744 (c770 s h eq) (add 1577 (c772 s h eq) (add 1743 (c777 s h eq) (add 1607 (c780 s h eq) (add 1745 (c795 s h eq) (add 1781 (c797 s h eq) (add 1739 (c812 s h eq) (add 629 (c2 s h) (add 1558 (c7 s h) (add 1661 (c815 s h eq) (add 1595 (c1166 s h eq) (add 1793 (c836 s h eq) (add 1557 (c198 s h eq) (add 1655 (c670 s h eq) (add 1605 (c813 s h eq) (add 1751 (c796 s h eq) (add 1601 (c779 s h eq) (add 1641 (c6 s h) (add 1583 (c825 s h eq) (add 1643 (c826 s h eq) (add 1667 (c830 s h eq) (add 0 (c8 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1665 : Cut (present s) (2^688 ||| 2^845 ||| 2^891) (2^677) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 509 (c835 s h eq) (add 725 (c738 s h eq) (add 491 (c485 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 593 (c1372 s h eq) (add 629 (c1373 s h eq) (add 701 (c1376 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1666 : Cut (present s) (2^700) (2^1570) := propagate (add 1582 (c1418 s h eq) (add 1606 (c1420 s h eq) (add 1642 (c1421 s h eq) (add 0 (c1607 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1667 : Cut (present s) (2^724) (2^1570) := propagate (add 1582 (c1432 s h eq) (add 1600 (c1433 s h eq) (add 1606 (c1434 s h eq) (add 1642 (c1435 s h eq) (add 1654 (c1436 s h eq) (add 1744 (c1437 s h eq) (add 0 (c1612 s h eq) (nil (present s))))))))) (by decide +kernel)
include s h eq in
private theorem c1668 : Cut (present s) (2^845) (2^1035 ||| 2^1011 ||| 2^939 ||| 2^855 ||| 2^849 ||| 2^831 ||| 2^801 ||| 2^508) := propagate (add 1032 (c102 s h eq) (add 1419 (c114 s h eq) (add 915 (c79 s h eq) (add 807 (c61 s h eq) (add 936 (c85 s h eq) (add 1323 (c113 s h eq) (add 825 (c65 s h eq) (add 846 (c69 s h eq) (add 852 (c72 s h eq) (add 987 (c93 s h eq) (add 843 (c266 s h eq) (add 1570 (c1524 s h eq) (add 724 (c1667 s h eq) (add 700 (c1666 s h eq) (add 1569 (c1460 s h eq) (add 677 (c1615 s h eq) (add 891 (c3 s h) (add 592 (c1664 s h eq) (add 688 (c1665 s h eq) (add 0 (c1663 s h eq) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1669 : Cut (present s) (2^845) (2^1035 ||| 2^1011 ||| 2^939 ||| 2^849 ||| 2^831 ||| 2^801 ||| 2^688 ||| 2^592 ||| 2^508) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 516 (c16 s h eq) (add 519 (c17 s h eq) (add 648 (c39 s h eq) (add 1419 (c114 s h eq) (add 651 (c40 s h eq) (add 534 (c20 s h eq) (add 537 (c21 s h eq) (add 540 (c22 s h eq) (add 543 (c23 s h eq) (add 678 (c41 s h eq) (add 423 (c9 s h eq) (add 552 (c24 s h eq) (add 1323 (c113 s h eq) (add 555 (c25 s h eq) (add 684 (c44 s h eq) (add 696 (c47 s h eq) (add 441 (c10 s h eq) (add 702 (c50 s h eq) (add 705 (c51 s h eq) (add 708 (c52 s h eq) (add 711 (c53 s h eq) (add 720 (c54 s h eq) (add 594 (c28 s h eq) (add 2133 (c170 s h eq) (add 597 (c29 s h eq) (add 726 (c57 s h eq) (add 729 (c58 s h eq) (add 732 (c59 s h eq) (add 606 (c32 s h eq) (add 735 (c60 s h eq) (add 609 (c33 s h eq) (add 612 (c34 s h eq) (add 615 (c35 s h eq) (add 498 (c13 s h eq) (add 2037 (c169 s h eq) (add 501 (c14 s h eq) (add 630 (c36 s h eq) (add 633 (c37 s h eq) (add 636 (c38 s h eq) (add 510 (c15 s h eq) (add 855 (c1668 s h eq) (add 417 (c1411 s h eq) (add 459 (c1351 s h eq) (add 676 (c1249 s h eq) (add 490 (c273 s h eq) (add 843 (c266 s h eq) (add 1570 (c1524 s h eq) (add 724 (c1667 s h eq) (add 700 (c1666 s h eq) (add 677 (c1615 s h eq) (add 628 (c1630 s h eq) (add 509 (c1656 s h eq) (add 682 (c1 s h) (add 629 (c1329 s h eq) (add 405 (c1334 s h eq) (add 489 (c1342 s h eq) (add 507 (c1343 s h eq) (add 513 (c1344 s h eq) (add 585 (c1345 s h eq) (add 627 (c1346 s h eq) (add 681 (c1348 s h eq) (add 699 (c1349 s h eq) (add 495 (c1362 s h eq) (add 639 (c1366 s h eq) (add 687 (c1367 s h eq) (add 723 (c1368 s h eq) (add 447 (c1370 s h eq) (add 593 (c1657 s h eq) (add 531 (c635 s h eq) (add 591 (c636 s h eq) (add 603 (c637 s h eq) (add 675 (c1347 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1670 : Cut (present s) (2^592 ||| 2^845) (2^1750 ||| 2^1641 ||| 2^1582 ||| 2^1571 ||| 2^1570 ||| 2^1569 ||| 2^725 ||| 2^508 ||| 2^491) := propagate (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1575 (c117 s h eq) (add 1578 (c119 s h eq) (add 1593 (c122 s h eq) (add 1602 (c124 s h eq) (add 1737 (c148 s h eq) (add 1746 (c150 s h eq) (add 2133 (c170 s h eq) (add 2037 (c169 s h eq) (add 1647 (c131 s h eq) (add 1650 (c133 s h eq) (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 686 (c46 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 1664 (c136 s h eq) (add 1796 (c163 s h eq) (add 1670 (c137 s h eq) (add 1799 (c164 s h eq) (add 1673 (c138 s h eq) (add 1676 (c139 s h eq) (add 1679 (c140 s h eq) (add 1685 (c141 s h eq) (add 1688 (c142 s h eq) (add 1691 (c143 s h eq) (add 1694 (c144 s h eq) (add 1697 (c145 s h eq) (add 1700 (c146 s h eq) (add 1829 (c1589 s h eq) (add 1703 (c147 s h eq) (add 1832 (c165 s h eq) (add 2219 (c171 s h eq) (add 1835 (c166 s h eq) (add 1580 (c121 s h eq) (add 1838 (c167 s h eq) (add 2225 (c172 s h eq) (add 1841 (c168 s h eq) (add 1604 (c126 s h eq) (add 1616 (c127 s h eq) (add 2387 (c175 s h eq) (add 1619 (c128 s h eq) (add 1748 (c152 s h eq) (add 1622 (c129 s h eq) (add 2393 (c176 s h eq) (add 1625 (c130 s h eq) (add 1757 (c153 s h eq) (add 1760 (c154 s h eq) (add 1763 (c155 s h eq) (add 1766 (c156 s h eq) (add 1769 (c157 s h eq) (add 1772 (c158 s h eq) (add 1775 (c159 s h eq) (add 1652 (c135 s h eq) (add 1790 (c162 s h eq) (add 1784 (c160 s h eq) (add 1787 (c161 s h eq) (add 1599 (c1659 s h eq) (add 1581 (c1637 s h eq) (add 1559 (c1655 s h eq) (add 677 (c1615 s h eq) (add 1749 (c688 s h eq) (add 1653 (c687 s h eq) (add 1649 (c669 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 1613 (c337 s h eq) (add 593 (c759 s h eq) (add 701 (c761 s h eq) (add 1600 (c766 s h eq) (add 1606 (c767 s h eq) (add 1642 (c768 s h eq) (add 1654 (c769 s h eq) (add 1744 (c770 s h eq) (add 1577 (c772 s h eq) (add 1743 (c777 s h eq) (add 1607 (c780 s h eq) (add 1745 (c795 s h eq) (add 1781 (c797 s h eq) (add 1739 (c812 s h eq) (add 1558 (c7 s h) (add 1557 (c198 s h eq) (add 1655 (c670 s h eq) (add 1751 (c796 s h eq) (add 1601 (c779 s h eq) (add 1605 (c6 s h) (add 509 (c1625 s h eq) (add 1583 (c297 s h eq) (add 1595 (c298 s h eq) (add 1643 (c301 s h eq) (add 1667 (c303 s h eq) (add 1793 (c307 s h eq) (add 629 (c2 s h) (add 1661 (c8 s h) (add 0 (c815 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1671 : Cut (present s) (2^845) (2^1035 ||| 2^1011 ||| 2^939 ||| 2^849 ||| 2^831 ||| 2^801 ||| 2^508) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 843 (c266 s h eq) (add 1569 (c1460 s h eq) (add 677 (c1615 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 1570 (c1524 s h eq) (add 724 (c1667 s h eq) (add 855 (c1668 s h eq) (add 725 (c271 s h eq) (add 1571 (c409 s h eq) (add 491 (c531 s h eq) (add 1641 (c833 s h eq) (add 1750 (c1001 s h eq) (add 1582 (c1193 s h eq) (add 592 (c1670 s h eq) (add 509 (c1656 s h eq) (add 688 (c1669 s h eq) (add 593 (c1372 s h eq) (add 629 (c1373 s h eq) (add 701 (c1376 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1672 : Cut (present s) (2^845 ||| 2^939) (2^1581 ||| 2^1569) := propagate (add 1557 (c381 s h eq) (add 1641 (c625 s h eq) (add 0 (c1646 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c1673 : Cut (present s) (2^831 ||| 2^845) (2^1641 ||| 2^1569 ||| 2^1557 ||| 2^508) := propagate (add 1575 (c117 s h eq) (add 1578 (c119 s h eq) (add 1593 (c122 s h eq) (add 1602 (c124 s h eq) (add 1737 (c148 s h eq) (add 1746 (c150 s h eq) (add 2133 (c170 s h eq) (add 2037 (c169 s h eq) (add 1647 (c131 s h eq) (add 1650 (c133 s h eq) (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1664 (c136 s h eq) (add 1796 (c163 s h eq) (add 1670 (c137 s h eq) (add 1799 (c164 s h eq) (add 1673 (c138 s h eq) (add 1676 (c139 s h eq) (add 1679 (c140 s h eq) (add 1685 (c141 s h eq) (add 1688 (c142 s h eq) (add 1691 (c143 s h eq) (add 1694 (c144 s h eq) (add 1697 (c145 s h eq) (add 1700 (c146 s h eq) (add 1829 (c1589 s h eq) (add 1703 (c147 s h eq) (add 1832 (c165 s h eq) (add 2219 (c171 s h eq) (add 1835 (c166 s h eq) (add 1580 (c121 s h eq) (add 1838 (c167 s h eq) (add 2225 (c172 s h eq) (add 1841 (c168 s h eq) (add 1604 (c126 s h eq) (add 1616 (c127 s h eq) (add 2387 (c175 s h eq) (add 1619 (c128 s h eq) (add 1748 (c152 s h eq) (add 1622 (c129 s h eq) (add 2393 (c176 s h eq) (add 1625 (c130 s h eq) (add 1757 (c153 s h eq) (add 1760 (c154 s h eq) (add 1763 (c155 s h eq) (add 1766 (c156 s h eq) (add 1769 (c157 s h eq) (add 1772 (c158 s h eq) (add 1775 (c159 s h eq) (add 1652 (c135 s h eq) (add 1790 (c162 s h eq) (add 1784 (c160 s h eq) (add 1787 (c161 s h eq) (add 1595 (c1279 s h eq) (add 1601 (c873 s h eq) (add 1744 (c559 s h eq) (add 1582 (c558 s h eq) (add 1600 (c362 s h eq) (add 1743 (c311 s h eq) (add 1599 (c1659 s h eq) (add 1581 (c1637 s h eq) (add 1559 (c1655 s h eq) (add 1749 (c688 s h eq) (add 1653 (c687 s h eq) (add 1649 (c669 s h eq) (add 1613 (c337 s h eq) (add 1605 (c6 s h) (add 1750 (c1594 s h eq) (add 1577 (c296 s h eq) (add 1583 (c297 s h eq) (add 1607 (c300 s h eq) (add 1643 (c301 s h eq) (add 1655 (c302 s h eq) (add 1667 (c303 s h eq) (add 1745 (c304 s h eq) (add 1751 (c305 s h eq) (add 1781 (c306 s h eq) (add 1793 (c307 s h eq) (add 1654 (c438 s h eq) (add 1606 (c1271 s h eq) (add 1642 (c1272 s h eq) (add 1558 (c282 s h eq) (add 1570 (c7 s h) (add 1571 (c855 s h eq) (add 1661 (c864 s h eq) (add 1739 (c866 s h eq) (add 0 (c8 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1674 : Cut (present s) (2^725 ||| 2^1570) (2^724 ||| 2^700 ||| 2^628 ||| 2^592 ||| 2^508) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 490 (c184 s h eq) (add 682 (c1333 s h eq) (add 688 (c1377 s h eq) (add 676 (c1232 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1675 : Cut (present s) (2^831 ||| 2^845 ||| 2^1557 ||| 2^1570) (2^508) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 593 (c1277 s h eq) (add 592 (c858 s h eq) (add 724 (c1427 s h eq) (add 700 (c1415 s h eq) (add 629 (c673 s h eq) (add 677 (c1615 s h eq) (add 628 (c1630 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 843 (c266 s h eq) (add 491 (c492 s h eq) (add 855 (c735 s h eq) (add 509 (c994 s h eq) (add 725 (c1674 s h eq) (add 701 (c2 s h) (add 849 (c802 s h eq) (add 682 (c1332 s h eq) (add 688 (c1376 s h eq) (add 676 (c1180 s h eq) (add 0 (c1591 s h eq) (nil (present s)))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1676 : Cut (present s) (2^701 ||| 2^831 ||| 2^1557) (2^628 ||| 2^508) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 592 (c858 s h eq) (add 724 (c1427 s h eq) (add 700 (c1415 s h eq) (add 490 (c178 s h eq) (add 682 (c1332 s h eq) (add 688 (c1376 s h eq) (add 676 (c1180 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1677 : Cut (present s) (2^831) (2^1750 ||| 2^1654 ||| 2^1570 ||| 2^1558 ||| 2^724 ||| 2^700 ||| 2^688 ||| 2^682 ||| 2^676 ||| 2^628 ||| 2^592 ||| 2^508) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1744 (c559 s h eq) (add 1582 (c558 s h eq) (add 1600 (c362 s h eq) (add 490 (c1 s h) (add 1642 (c1609 s h eq) (add 1606 (c186 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1678 : Cut (present s) (2^676 ||| 2^831 ||| 2^845 ||| 2^1557) (2^1570 ||| 2^701 ||| 2^677) := propagate (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 593 (c1277 s h eq) (add 1750 (c1103 s h eq) (add 1654 (c717 s h eq) (add 1558 (c198 s h eq) (add 629 (c673 s h eq) (add 1744 (c559 s h eq) (add 1582 (c558 s h eq) (add 1600 (c362 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 1606 (c1143 s h eq) (add 725 (c1229 s h eq) (add 1642 (c7 s h) (add 491 (c494 s h eq) (add 509 (c996 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1679 : Cut (present s) (2^682 ||| 2^845) (2^701 ||| 2^677 ||| 2^629 ||| 2^593) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 491 (c1327 s h eq) (add 509 (c1328 s h eq) (add 725 (c1333 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1680 : Cut (present s) (2^831 ||| 2^845 ||| 2^1557) (2^508) := propagate (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 629 (c673 s h eq) (add 1744 (c559 s h eq) (add 1582 (c558 s h eq) (add 1600 (c362 s h eq) (add 677 (c1615 s h eq) (add 628 (c1630 s h eq) (add 1558 (c198 s h eq) (add 700 (c1415 s h eq) (add 724 (c1427 s h eq) (add 1654 (c717 s h eq) (add 1750 (c1103 s h eq) (add 592 (c858 s h eq) (add 593 (c1277 s h eq) (add 1570 (c1675 s h eq) (add 701 (c1676 s h eq) (add 676 (c1678 s h eq) (add 682 (c1679 s h eq) (add 688 (c1677 s h eq) (add 1606 (c1382 s h eq) (add 1642 (c1401 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1681 : Cut (present s) (2^676 ||| 2^831 ||| 2^845 ||| 2^1558) (2^677 ||| 2^509 ||| 2^491) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 701 (c1180 s h eq) (add 629 (c673 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 593 (c667 s h eq) (add 725 (c1231 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1682 : Cut (present s) (2^676 ||| 2^831 ||| 2^845) (2^724 ||| 2^700 ||| 2^592 ||| 2^508) := propagate (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 516 (c16 s h eq) (add 519 (c17 s h eq) (add 648 (c39 s h eq) (add 1419 (c114 s h eq) (add 651 (c40 s h eq) (add 534 (c20 s h eq) (add 537 (c21 s h eq) (add 540 (c22 s h eq) (add 543 (c23 s h eq) (add 678 (c41 s h eq) (add 423 (c9 s h eq) (add 552 (c24 s h eq) (add 1323 (c113 s h eq) (add 555 (c25 s h eq) (add 684 (c44 s h eq) (add 696 (c47 s h eq) (add 441 (c10 s h eq) (add 702 (c50 s h eq) (add 705 (c51 s h eq) (add 708 (c52 s h eq) (add 711 (c53 s h eq) (add 720 (c54 s h eq) (add 594 (c28 s h eq) (add 2133 (c170 s h eq) (add 597 (c29 s h eq) (add 726 (c57 s h eq) (add 729 (c58 s h eq) (add 732 (c59 s h eq) (add 606 (c32 s h eq) (add 735 (c60 s h eq) (add 609 (c33 s h eq) (add 612 (c34 s h eq) (add 615 (c35 s h eq) (add 498 (c13 s h eq) (add 2037 (c169 s h eq) (add 501 (c14 s h eq) (add 630 (c36 s h eq) (add 633 (c37 s h eq) (add 636 (c38 s h eq) (add 510 (c15 s h eq) (add 1569 (c548 s h eq) (add 1557 (c1680 s h eq) (add 1641 (c1673 s h eq) (add 1642 (c1282 s h eq) (add 1606 (c1281 s h eq) (add 723 (c885 s h eq) (add 699 (c884 s h eq) (add 489 (c821 s h eq) (add 509 (c816 s h eq) (add 405 (c730 s h eq) (add 591 (c606 s h eq) (add 491 (c511 s h eq) (add 1654 (c439 s h eq) (add 1750 (c1594 s h eq) (add 687 (c1287 s h eq) (add 627 (c1269 s h eq) (add 603 (c1268 s h eq) (add 629 (c673 s h eq) (add 1744 (c559 s h eq) (add 1582 (c558 s h eq) (add 585 (c557 s h eq) (add 531 (c556 s h eq) (add 495 (c555 s h eq) (add 459 (c554 s h eq) (add 447 (c553 s h eq) (add 417 (c552 s h eq) (add 1600 (c362 s h eq) (add 677 (c1615 s h eq) (add 628 (c1630 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 675 (c1156 s h eq) (add 701 (c1180 s h eq) (add 507 (c1226 s h eq) (add 1558 (c1681 s h eq) (add 1570 (c7 s h) (add 725 (c1674 s h eq) (add 593 (c2 s h) (add 639 (c638 s h eq) (add 513 (c1284 s h eq) (add 681 (c1223 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1683 : Cut (present s) (2^682 ||| 2^845) 44125220735526582654374822610454502570576660357150753848014706436070544621793202571940754123993628139364017805580737137390348292851332251907741738233485325564878778044527584510782075331815550560301597524848961411612672 := propagate (add 516 (c16 s h eq) (add 519 (c17 s h eq) (add 648 (c39 s h eq) (add 1419 (c114 s h eq) (add 651 (c40 s h eq) (add 534 (c20 s h eq) (add 537 (c21 s h eq) (add 540 (c22 s h eq) (add 543 (c23 s h eq) (add 678 (c41 s h eq) (add 423 (c9 s h eq) (add 552 (c24 s h eq) (add 1323 (c113 s h eq) (add 555 (c25 s h eq) (add 684 (c44 s h eq) (add 696 (c47 s h eq) (add 441 (c10 s h eq) (add 702 (c50 s h eq) (add 705 (c51 s h eq) (add 708 (c52 s h eq) (add 711 (c53 s h eq) (add 720 (c54 s h eq) (add 594 (c28 s h eq) (add 2133 (c170 s h eq) (add 597 (c29 s h eq) (add 726 (c57 s h eq) (add 729 (c58 s h eq) (add 732 (c59 s h eq) (add 606 (c32 s h eq) (add 735 (c60 s h eq) (add 609 (c33 s h eq) (add 612 (c34 s h eq) (add 615 (c35 s h eq) (add 498 (c13 s h eq) (add 2037 (c169 s h eq) (add 501 (c14 s h eq) (add 630 (c36 s h eq) (add 633 (c37 s h eq) (add 636 (c38 s h eq) (add 510 (c15 s h eq) (add 701 (c1332 s h eq) (add 507 (c1343 s h eq) (add 513 (c1344 s h eq) (add 681 (c1348 s h eq) (add 639 (c1366 s h eq) (add 593 (c1679 s h eq) (add 675 (c0 s h) (add 0 (c1347 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1684 : Cut (present s) (2^831 ||| 2^845) (2^724 ||| 2^700 ||| 2^592 ||| 2^508) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 677 (c1615 s h eq) (add 417 (c552 s h eq) (add 447 (c553 s h eq) (add 459 (c554 s h eq) (add 495 (c555 s h eq) (add 531 (c556 s h eq) (add 585 (c557 s h eq) (add 629 (c673 s h eq) (add 603 (c1268 s h eq) (add 627 (c1269 s h eq) (add 687 (c1287 s h eq) (add 1569 (c548 s h eq) (add 1557 (c1680 s h eq) (add 1641 (c1673 s h eq) (add 591 (c606 s h eq) (add 405 (c730 s h eq) (add 489 (c821 s h eq) (add 699 (c884 s h eq) (add 723 (c885 s h eq) (add 682 (c1683 s h eq) (add 688 (c1398 s h eq) (add 490 (c183 s h eq) (add 628 (c1630 s h eq) (add 676 (c1682 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1685 : Cut (present s) (2^700) (2^1642 ||| 2^1606 ||| 2^1582) := propagate (add 1570 (c1417 s h eq) (add 0 (c1607 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1686 : Cut (present s) (2^724) (2^1744 ||| 2^1654 ||| 2^1642 ||| 2^1606 ||| 2^1600 ||| 2^1582) := propagate (add 1570 (c1431 s h eq) (add 0 (c1612 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1687 : Cut (present s) (2^831 ||| 2^845) (2^508) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 677 (c1615 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 1600 (c362 s h eq) (add 1569 (c548 s h eq) (add 1582 (c558 s h eq) (add 1744 (c559 s h eq) (add 629 (c673 s h eq) (add 1557 (c1680 s h eq) (add 1641 (c1673 s h eq) (add 1654 (c439 s h eq) (add 491 (c511 s h eq) (add 509 (c816 s h eq) (add 1606 (c1281 s h eq) (add 1642 (c1282 s h eq) (add 700 (c1685 s h eq) (add 724 (c1686 s h eq) (add 592 (c1684 s h eq) (add 593 (c759 s h eq) (add 701 (c761 s h eq) (add 725 (c762 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1688 : Cut (present s) (2^592 ||| 2^845 ||| 2^1641) (2^508) := propagate (add 1581 (c1637 s h eq) (add 725 (c762 s h eq) (add 593 (c759 s h eq) (add 701 (c761 s h eq) (add 1569 (c1644 s h eq) (add 939 (c1672 s h eq) (add 849 (c804 s h eq) (add 1011 (c781 s h eq) (add 831 (c1687 s h eq) (add 801 (c817 s h eq) (add 1035 (c834 s h eq) (add 0 (c1671 s h eq) (nil (present s)))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1689 : Cut (present s) (2^592 ||| 2^801 ||| 2^845) (2^508) := propagate (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1641 (c1688 s h eq) (add 725 (c762 s h eq) (add 593 (c759 s h eq) (add 701 (c761 s h eq) (add 1569 (c1644 s h eq) (add 1743 (c777 s h eq) (add 1744 (c770 s h eq) (add 1654 (c769 s h eq) (add 1642 (c768 s h eq) (add 1606 (c767 s h eq) (add 1600 (c766 s h eq) (add 1582 (c765 s h eq) (add 1605 (c281 s h eq) (add 1570 (c733 s h eq) (add 1557 (c1658 s h eq) (add 1558 (c198 s h eq) (add 1750 (c1103 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1690 : Cut (present s) (2^592 ||| 2^845) (2^508) := propagate (add 1575 (c117 s h eq) (add 1578 (c119 s h eq) (add 1593 (c122 s h eq) (add 1602 (c124 s h eq) (add 1737 (c148 s h eq) (add 1746 (c150 s h eq) (add 2133 (c170 s h eq) (add 2037 (c169 s h eq) (add 1647 (c131 s h eq) (add 1650 (c133 s h eq) (add 831 (c1687 s h eq) (add 1599 (c1659 s h eq) (add 1581 (c1637 s h eq) (add 1749 (c688 s h eq) (add 1653 (c687 s h eq) (add 593 (c759 s h eq) (add 701 (c761 s h eq) (add 725 (c762 s h eq) (add 1743 (c777 s h eq) (add 1011 (c781 s h eq) (add 849 (c804 s h eq) (add 1569 (c1644 s h eq) (add 939 (c1672 s h eq) (add 1641 (c1688 s h eq) (add 801 (c1689 s h eq) (add 1035 (c1671 s h eq) (add 1557 (c383 s h eq) (add 1605 (c814 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1691 : Cut (present s) (2^845 ||| 2^1035) (2^1641 ||| 2^508) := propagate (add 1575 (c117 s h eq) (add 1578 (c119 s h eq) (add 1593 (c122 s h eq) (add 1602 (c124 s h eq) (add 1737 (c148 s h eq) (add 1746 (c150 s h eq) (add 2133 (c170 s h eq) (add 2037 (c169 s h eq) (add 1647 (c131 s h eq) (add 1650 (c133 s h eq) (add 1599 (c1659 s h eq) (add 1581 (c1637 s h eq) (add 1749 (c688 s h eq) (add 1653 (c687 s h eq) (add 1743 (c343 s h eq) (add 1557 (c383 s h eq) (add 1569 (c659 s h eq) (add 1605 (c814 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1692 : Cut (present s) (2^491 ||| 2^676 ||| 2^801 ||| 2^1743) (2^639 ||| 2^627) := propagate (add 516 (c16 s h eq) (add 519 (c17 s h eq) (add 648 (c39 s h eq) (add 1419 (c114 s h eq) (add 651 (c40 s h eq) (add 534 (c20 s h eq) (add 537 (c21 s h eq) (add 540 (c22 s h eq) (add 543 (c23 s h eq) (add 678 (c41 s h eq) (add 423 (c9 s h eq) (add 552 (c24 s h eq) (add 1323 (c113 s h eq) (add 555 (c25 s h eq) (add 684 (c44 s h eq) (add 696 (c47 s h eq) (add 441 (c10 s h eq) (add 702 (c50 s h eq) (add 705 (c51 s h eq) (add 708 (c52 s h eq) (add 711 (c53 s h eq) (add 720 (c54 s h eq) (add 594 (c28 s h eq) (add 2133 (c170 s h eq) (add 597 (c29 s h eq) (add 726 (c57 s h eq) (add 729 (c58 s h eq) (add 732 (c59 s h eq) (add 606 (c32 s h eq) (add 735 (c60 s h eq) (add 609 (c33 s h eq) (add 612 (c34 s h eq) (add 615 (c35 s h eq) (add 498 (c13 s h eq) (add 2037 (c169 s h eq) (add 501 (c14 s h eq) (add 630 (c36 s h eq) (add 633 (c37 s h eq) (add 636 (c38 s h eq) (add 510 (c15 s h eq) (add 513 (c498 s h eq) (add 681 (c1267 s h eq) (add 585 (c1253 s h eq) (add 507 (c1252 s h eq) (add 723 (c422 s h eq) (add 699 (c421 s h eq) (add 603 (c321 s h eq) (add 591 (c320 s h eq) (add 531 (c319 s h eq) (add 495 (c318 s h eq) (add 489 (c317 s h eq) (add 459 (c316 s h eq) (add 447 (c315 s h eq) (add 417 (c314 s h eq) (add 405 (c313 s h eq) (add 675 (c1156 s h eq) (add 687 (c1157 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1693 : Cut (present s) (2^491 ||| 2^801 ||| 2^845 ||| 2^1743) (2^1606 ||| 2^682 ||| 2^508) := propagate (add 1576 (c118 s h eq) (add 1579 (c120 s h eq) (add 2350 (c173 s h eq) (add 1594 (c123 s h eq) (add 1603 (c125 s h eq) (add 2374 (c174 s h eq) (add 1738 (c149 s h eq) (add 1747 (c151 s h eq) (add 1651 (c134 s h eq) (add 1648 (c132 s h eq) (add 1664 (c136 s h eq) (add 1796 (c163 s h eq) (add 1670 (c137 s h eq) (add 1799 (c164 s h eq) (add 1673 (c138 s h eq) (add 1676 (c139 s h eq) (add 1679 (c140 s h eq) (add 1685 (c141 s h eq) (add 1688 (c142 s h eq) (add 1691 (c143 s h eq) (add 1694 (c144 s h eq) (add 1697 (c145 s h eq) (add 1700 (c146 s h eq) (add 1829 (c1589 s h eq) (add 1703 (c147 s h eq) (add 1832 (c165 s h eq) (add 2219 (c171 s h eq) (add 1835 (c166 s h eq) (add 1580 (c121 s h eq) (add 1838 (c167 s h eq) (add 2225 (c172 s h eq) (add 1841 (c168 s h eq) (add 1604 (c126 s h eq) (add 1616 (c127 s h eq) (add 2387 (c175 s h eq) (add 1619 (c128 s h eq) (add 1748 (c152 s h eq) (add 1622 (c129 s h eq) (add 2393 (c176 s h eq) (add 1625 (c130 s h eq) (add 1757 (c153 s h eq) (add 1760 (c154 s h eq) (add 1763 (c155 s h eq) (add 1766 (c156 s h eq) (add 1769 (c157 s h eq) (add 1772 (c158 s h eq) (add 1775 (c159 s h eq) (add 1652 (c135 s h eq) (add 1790 (c162 s h eq) (add 1784 (c160 s h eq) (add 1787 (c161 s h eq) (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 516 (c16 s h eq) (add 519 (c17 s h eq) (add 648 (c39 s h eq) (add 1419 (c114 s h eq) (add 651 (c40 s h eq) (add 534 (c20 s h eq) (add 537 (c21 s h eq) (add 540 (c22 s h eq) (add 543 (c23 s h eq) (add 678 (c41 s h eq) (add 423 (c9 s h eq) (add 552 (c24 s h eq) (add 1323 (c113 s h eq) (add 555 (c25 s h eq) (add 684 (c44 s h eq) (add 696 (c47 s h eq) (add 441 (c10 s h eq) (add 702 (c50 s h eq) (add 705 (c51 s h eq) (add 708 (c52 s h eq) (add 711 (c53 s h eq) (add 720 (c54 s h eq) (add 594 (c28 s h eq) (add 2133 (c170 s h eq) (add 597 (c29 s h eq) (add 726 (c57 s h eq) (add 729 (c58 s h eq) (add 732 (c59 s h eq) (add 606 (c32 s h eq) (add 735 (c60 s h eq) (add 609 (c33 s h eq) (add 612 (c34 s h eq) (add 615 (c35 s h eq) (add 498 (c13 s h eq) (add 2037 (c169 s h eq) (add 501 (c14 s h eq) (add 630 (c36 s h eq) (add 633 (c37 s h eq) (add 636 (c38 s h eq) (add 510 (c15 s h eq) (add 1570 (c733 s h eq) (add 724 (c1667 s h eq) (add 700 (c1666 s h eq) (add 681 (c1267 s h eq) (add 1654 (c1263 s h eq) (add 1661 (c1257 s h eq) (add 1655 (c1256 s h eq) (add 585 (c1253 s h eq) (add 507 (c1252 s h eq) (add 1642 (c1023 s h eq) (add 1571 (c408 s h eq) (add 1744 (c1264 s h eq) (add 1582 (c1160 s h eq) (add 1750 (c899 s h eq) (add 723 (c422 s h eq) (add 699 (c421 s h eq) (add 1793 (c331 s h eq) (add 1781 (c330 s h eq) (add 1751 (c329 s h eq) (add 1745 (c328 s h eq) (add 1739 (c327 s h eq) (add 1607 (c326 s h eq) (add 1595 (c325 s h eq) (add 1577 (c324 s h eq) (add 603 (c321 s h eq) (add 591 (c320 s h eq) (add 531 (c319 s h eq) (add 495 (c318 s h eq) (add 489 (c317 s h eq) (add 459 (c316 s h eq) (add 447 (c315 s h eq) (add 417 (c314 s h eq) (add 405 (c313 s h eq) (add 592 (c1690 s h eq) (add 677 (c1615 s h eq) (add 628 (c1630 s h eq) (add 1581 (c1637 s h eq) (add 1559 (c1655 s h eq) (add 1649 (c669 s h eq) (add 1613 (c337 s h eq) (add 490 (c177 s h eq) (add 513 (c498 s h eq) (add 1583 (c505 s h eq) (add 1643 (c507 s h eq) (add 1558 (c974 s h eq) (add 1600 (c7 s h) (add 1601 (c391 s h eq) (add 639 (c1266 s h eq) (add 1667 (c8 s h) (add 627 (c414 s h eq) (add 676 (c1692 s h eq) (add 688 (c1 s h) (add 687 (c1390 s h eq) (add 675 (c1389 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1694 : Cut (present s) (2^801 ||| 2^845 ||| 2^1743) (2^1606 ||| 2^701 ||| 2^508) := propagate (add 533 (c19 s h eq) (add 680 (c43 s h eq) (add 2219 (c171 s h eq) (add 686 (c46 s h eq) (add 2225 (c172 s h eq) (add 698 (c49 s h eq) (add 587 (c27 s h eq) (add 722 (c56 s h eq) (add 605 (c31 s h eq) (add 497 (c12 s h eq) (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 1570 (c733 s h eq) (add 724 (c1667 s h eq) (add 700 (c1666 s h eq) (add 509 (c987 s h eq) (add 629 (c309 s h eq) (add 593 (c308 s h eq) (add 592 (c1690 s h eq) (add 677 (c1615 s h eq) (add 628 (c1630 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 682 (c1679 s h eq) (add 491 (c1693 s h eq) (add 725 (c2 s h) (add 490 (c179 s h eq) (add 688 (c1377 s h eq) (add 676 (c1227 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1695 : Cut (present s) (2^801 ||| 2^845 ||| 2^1743) (2^1606 ||| 2^508) := propagate (add 532 (c18 s h eq) (add 679 (c42 s h eq) (add 685 (c45 s h eq) (add 697 (c48 s h eq) (add 1468 (c115 s h eq) (add 586 (c26 s h eq) (add 721 (c55 s h eq) (add 1492 (c116 s h eq) (add 604 (c30 s h eq) (add 496 (c11 s h eq) (add 516 (c16 s h eq) (add 519 (c17 s h eq) (add 648 (c39 s h eq) (add 1419 (c114 s h eq) (add 651 (c40 s h eq) (add 534 (c20 s h eq) (add 537 (c21 s h eq) (add 540 (c22 s h eq) (add 543 (c23 s h eq) (add 678 (c41 s h eq) (add 423 (c9 s h eq) (add 552 (c24 s h eq) (add 1323 (c113 s h eq) (add 555 (c25 s h eq) (add 684 (c44 s h eq) (add 696 (c47 s h eq) (add 441 (c10 s h eq) (add 702 (c50 s h eq) (add 705 (c51 s h eq) (add 708 (c52 s h eq) (add 711 (c53 s h eq) (add 720 (c54 s h eq) (add 594 (c28 s h eq) (add 2133 (c170 s h eq) (add 597 (c29 s h eq) (add 726 (c57 s h eq) (add 729 (c58 s h eq) (add 732 (c59 s h eq) (add 606 (c32 s h eq) (add 735 (c60 s h eq) (add 609 (c33 s h eq) (add 612 (c34 s h eq) (add 615 (c35 s h eq) (add 498 (c13 s h eq) (add 2037 (c169 s h eq) (add 501 (c14 s h eq) (add 630 (c36 s h eq) (add 633 (c37 s h eq) (add 636 (c38 s h eq) (add 510 (c15 s h eq) (add 723 (c422 s h eq) (add 699 (c421 s h eq) (add 603 (c321 s h eq) (add 591 (c320 s h eq) (add 531 (c319 s h eq) (add 495 (c318 s h eq) (add 489 (c317 s h eq) (add 459 (c316 s h eq) (add 447 (c315 s h eq) (add 417 (c314 s h eq) (add 405 (c313 s h eq) (add 592 (c1690 s h eq) (add 677 (c1615 s h eq) (add 628 (c1630 s h eq) (add 1570 (c733 s h eq) (add 507 (c1252 s h eq) (add 585 (c1253 s h eq) (add 681 (c1267 s h eq) (add 700 (c1666 s h eq) (add 724 (c1667 s h eq) (add 701 (c1694 s h eq) (add 490 (c178 s h eq) (add 513 (c1128 s h eq) (add 639 (c1132 s h eq) (add 687 (c1135 s h eq) (add 682 (c1332 s h eq) (add 688 (c1376 s h eq) (add 676 (c1 s h) (add 675 (c1156 s h eq) (add 627 (c1190 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1696 : Cut (present s) 0 44125220735536145274597228021883979377834468169142449521504201418792713998868910373798679910685770569257355814558904289731115552828224175283787321261562638694016691582705854786380521889642103423977515860854428837871616 := propagate (add 510 (c15 s h eq) (add 636 (c38 s h eq) (add 633 (c37 s h eq) (add 630 (c36 s h eq) (add 501 (c14 s h eq) (add 2037 (c169 s h eq) (add 498 (c13 s h eq) (add 615 (c35 s h eq) (add 612 (c34 s h eq) (add 609 (c33 s h eq) (add 735 (c60 s h eq) (add 606 (c32 s h eq) (add 732 (c59 s h eq) (add 729 (c58 s h eq) (add 726 (c57 s h eq) (add 597 (c29 s h eq) (add 2133 (c170 s h eq) (add 594 (c28 s h eq) (add 720 (c54 s h eq) (add 711 (c53 s h eq) (add 708 (c52 s h eq) (add 705 (c51 s h eq) (add 702 (c50 s h eq) (add 441 (c10 s h eq) (add 696 (c47 s h eq) (add 684 (c44 s h eq) (add 555 (c25 s h eq) (add 1323 (c113 s h eq) (add 552 (c24 s h eq) (add 423 (c9 s h eq) (add 678 (c41 s h eq) (add 543 (c23 s h eq) (add 540 (c22 s h eq) (add 537 (c21 s h eq) (add 534 (c20 s h eq) (add 651 (c40 s h eq) (add 1419 (c114 s h eq) (add 648 (c39 s h eq) (add 519 (c17 s h eq) (add 516 (c16 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1697 : Cut (present s) 0 (2^724 ||| 2^700 ||| 2^688 ||| 2^682 ||| 2^676 ||| 2^628 ||| 2^592 ||| 2^508 ||| 2^490) := propagate (add 496 (c11 s h eq) (add 604 (c30 s h eq) (add 1492 (c116 s h eq) (add 721 (c55 s h eq) (add 586 (c26 s h eq) (add 1468 (c115 s h eq) (add 697 (c48 s h eq) (add 685 (c45 s h eq) (add 679 (c42 s h eq) (add 532 (c18 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1698 : Cut (present s) 0 (2^725 ||| 2^701 ||| 2^689 ||| 2^683 ||| 2^677 ||| 2^629 ||| 2^593 ||| 2^509 ||| 2^491) := propagate (add 497 (c12 s h eq) (add 605 (c31 s h eq) (add 722 (c56 s h eq) (add 587 (c27 s h eq) (add 698 (c49 s h eq) (add 2225 (c172 s h eq) (add 686 (c46 s h eq) (add 2219 (c171 s h eq) (add 680 (c43 s h eq) (add 533 (c19 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1699 : Cut (present s) 0 (2^1035 ||| 2^1011 ||| 2^939 ||| 2^891 ||| 2^855 ||| 2^849 ||| 2^843 ||| 2^831 ||| 2^801) := propagate (add 987 (c93 s h eq) (add 852 (c72 s h eq) (add 846 (c69 s h eq) (add 825 (c65 s h eq) (add 1323 (c113 s h eq) (add 936 (c85 s h eq) (add 807 (c61 s h eq) (add 915 (c79 s h eq) (add 1419 (c114 s h eq) (add 1032 (c102 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1700 : Cut (present s) 0 12353653892478704100514665437072257788708089675367225145015121364459133839560552294311956158412513739597283109702972704276861551596447959088897205218796108549469684115208629686994153031253820073864884775194174826156700311921519403252655177590129892689519483863742256318340433396506527371907415735738162580565814172188672 := propagate (add 895 (c76 s h eq) (add 1018 (c100 s h eq) (add 1015 (c99 s h eq) (add 1021 (c101 s h eq) (add 880 (c75 s h eq) (add 1000 (c98 s h eq) (add 997 (c97 s h eq) (add 994 (c96 s h eq) (add 991 (c95 s h eq) (add 853 (c73 s h eq) (add 1108 (c112 s h eq) (add 1492 (c116 s h eq) (add 1105 (c111 s h eq) (add 847 (c70 s h eq) (add 970 (c92 s h eq) (add 838 (c68 s h eq) (add 2374 (c174 s h eq) (add 835 (c67 s h eq) (add 1084 (c110 s h eq) (add 1468 (c115 s h eq) (add 1081 (c109 s h eq) (add 952 (c91 s h eq) (add 949 (c90 s h eq) (add 946 (c89 s h eq) (add 943 (c88 s h eq) (add 814 (c64 s h eq) (add 2350 (c173 s h eq) (add 811 (c63 s h eq) (add 937 (c86 s h eq) (add 928 (c84 s h eq) (add 925 (c83 s h eq) (add 922 (c82 s h eq) (add 1048 (c108 s h eq) (add 919 (c81 s h eq) (add 1045 (c107 s h eq) (add 1042 (c106 s h eq) (add 1039 (c105 s h eq) (add 1033 (c103 s h eq) (add 904 (c78 s h eq) (add 901 (c77 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1701 : Cut (present s) 0 (2^1037 ||| 2^1013 ||| 2^941 ||| 2^893 ||| 2^857 ||| 2^851 ||| 2^845 ||| 2^833 ||| 2^803) := propagate (add 989 (c94 s h eq) (add 2393 (c176 s h eq) (add 854 (c74 s h eq) (add 2387 (c175 s h eq) (add 848 (c71 s h eq) (add 827 (c66 s h eq) (add 938 (c87 s h eq) (add 809 (c62 s h eq) (add 917 (c80 s h eq) (add 1034 (c104 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1702 : Cut (present s) 0 (2^1749 ||| 2^1743 ||| 2^1653 ||| 2^1641 ||| 2^1605 ||| 2^1599 ||| 2^1581 ||| 2^1569 ||| 2^1557) := propagate (add 1650 (c133 s h eq) (add 1647 (c131 s h eq) (add 2037 (c169 s h eq) (add 2133 (c170 s h eq) (add 1746 (c150 s h eq) (add 1737 (c148 s h eq) (add 1602 (c124 s h eq) (add 1593 (c122 s h eq) (add 1578 (c119 s h eq) (add 1575 (c117 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1703 : Cut (present s) 0 (2^1750 ||| 2^1744 ||| 2^1654 ||| 2^1642 ||| 2^1606 ||| 2^1600 ||| 2^1582 ||| 2^1570 ||| 2^1558) := propagate (add 1648 (c132 s h eq) (add 1651 (c134 s h eq) (add 1747 (c151 s h eq) (add 1738 (c149 s h eq) (add 2374 (c174 s h eq) (add 1603 (c125 s h eq) (add 1594 (c123 s h eq) (add 2350 (c173 s h eq) (add 1579 (c120 s h eq) (add 1576 (c118 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1704 : Cut (present s) 0 558326500165808221947294790062481966346718280577050297885161537950102733229530625120679998523130380361542437072479714018349813133970660165436812632180008038442515108815521716836607671396805871938759255960255342593994658547347200641514545063882282405335385470827808039163987546472734123527091230755196965100223417368881658946393168771694878282396083257409682236361888250339018704883829904537784713647547894798780005869266421292346414129199953560323895526240793448393713634311082666390072101270415688400441360335879467404257695397788029812736 := propagate (add 1787 (c161 s h eq) (add 1784 (c160 s h eq) (add 1790 (c162 s h eq) (add 1652 (c135 s h eq) (add 1775 (c159 s h eq) (add 1772 (c158 s h eq) (add 1769 (c157 s h eq) (add 1766 (c156 s h eq) (add 1763 (c155 s h eq) (add 1760 (c154 s h eq) (add 1757 (c153 s h eq) (add 1625 (c130 s h eq) (add 2393 (c176 s h eq) (add 1622 (c129 s h eq) (add 1748 (c152 s h eq) (add 1619 (c128 s h eq) (add 2387 (c175 s h eq) (add 1616 (c127 s h eq) (add 1604 (c126 s h eq) (add 1841 (c168 s h eq) (add 2225 (c172 s h eq) (add 1838 (c167 s h eq) (add 1580 (c121 s h eq) (add 1835 (c166 s h eq) (add 2219 (c171 s h eq) (add 1832 (c165 s h eq) (add 1703 (c147 s h eq) (add 1829 (c1589 s h eq) (add 1700 (c146 s h eq) (add 1697 (c145 s h eq) (add 1694 (c144 s h eq) (add 1691 (c143 s h eq) (add 1688 (c142 s h eq) (add 1685 (c141 s h eq) (add 1679 (c140 s h eq) (add 1676 (c139 s h eq) (add 1673 (c138 s h eq) (add 1799 (c164 s h eq) (add 1670 (c137 s h eq) (add 1796 (c163 s h eq) (add 1664 (c136 s h eq) (add 0 (c8 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1705 : Cut (present s) (2^845 ||| 2^1011 ||| 2^1743) (2^1606 ||| 2^724 ||| 2^700 ||| 2^688 ||| 2^508) := propagate (add 677 (c1615 s h eq) (add 629 (c309 s h eq) (add 593 (c308 s h eq) (add 701 (c353 s h eq) (add 682 (c1679 s h eq) (add 676 (c1159 s h eq) (add 1654 (c722 s h eq) (add 1601 (c874 s h eq) (add 1600 (c382 s h eq) (add 1750 (c899 s h eq) (add 1793 (c331 s h eq) (add 1781 (c330 s h eq) (add 1751 (c329 s h eq) (add 1745 (c328 s h eq) (add 1739 (c327 s h eq) (add 1607 (c326 s h eq) (add 1595 (c325 s h eq) (add 1577 (c324 s h eq) (add 592 (c1690 s h eq) (add 628 (c1630 s h eq) (add 1581 (c1637 s h eq) (add 1559 (c1655 s h eq) (add 1649 (c669 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 1613 (c337 s h eq) (add 490 (c1697 s h eq) (add 1642 (c1609 s h eq) (add 491 (c177 s h eq) (add 725 (c179 s h eq) (add 1570 (c184 s h eq) (add 1583 (c205 s h eq) (add 1643 (c260 s h eq) (add 1661 (c261 s h eq) (add 1558 (c1654 s h eq) (add 509 (c1698 s h eq) (add 1655 (c670 s h eq) (add 1571 (c204 s h eq) (add 1667 (c349 s h eq) (add 0 (c1704 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1706 : Cut (present s) (2^688 ||| 2^845) 44125231255808418664142063329745137528488480106122303782541613200975037988608164285763696965704867774297299257294782812998149779116899897192607986552074393595226415796253620576912796489897831028903963230052905643933696 := propagate (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 509 (c1371 s h eq) (add 725 (c1377 s h eq) (add 639 (c1388 s h eq) (add 513 (c1404 s h eq) (add 491 (c1698 s h eq) (add 675 (c1696 s h eq) (add 0 (c1389 s h eq) (nil (present s))))))))))) (by decide +kernel)
include s h eq in
private theorem c1707 : Cut (present s) (2^845) (2^1641 ||| 2^1605 ||| 2^1569 ||| 2^1557 ||| 2^849 ||| 2^508) := propagate (add 1581 (c1637 s h eq) (add 939 (c1672 s h eq) (add 1035 (c1691 s h eq) (add 831 (c1687 s h eq) (add 677 (c1615 s h eq) (add 628 (c1630 s h eq) (add 1743 (c1658 s h eq) (add 1606 (c1653 s h eq) (add 593 (c308 s h eq) (add 629 (c309 s h eq) (add 405 (c313 s h eq) (add 417 (c314 s h eq) (add 447 (c315 s h eq) (add 459 (c316 s h eq) (add 489 (c317 s h eq) (add 495 (c318 s h eq) (add 531 (c319 s h eq) (add 591 (c320 s h eq) (add 603 (c321 s h eq) (add 699 (c421 s h eq) (add 723 (c422 s h eq) (add 1582 (c1160 s h eq) (add 1744 (c1264 s h eq) (add 801 (c1695 s h eq) (add 1011 (c1671 s h eq) (add 701 (c353 s h eq) (add 1600 (c382 s h eq) (add 507 (c569 s h eq) (add 585 (c571 s h eq) (add 627 (c706 s h eq) (add 681 (c707 s h eq) (add 687 (c708 s h eq) (add 1654 (c722 s h eq) (add 676 (c1159 s h eq) (add 682 (c1679 s h eq) (add 688 (c1706 s h eq) (add 1642 (c1609 s h eq) (add 700 (c1685 s h eq) (add 724 (c1686 s h eq) (add 0 (c1705 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1708 : Cut (present s) (2^490 ||| 2^845 ||| 2^1011) (2^677 ||| 2^509) := propagate (add 701 (c353 s h eq) (add 629 (c351 s h eq) (add 593 (c350 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 491 (c177 s h eq) (add 725 (c179 s h eq) (add 0 (c1698 s h eq) (nil (present s)))))))))) (by decide +kernel)
include s h eq in
private theorem c1709 : Cut (present s) (2^845 ||| 2^1011) (2^1743 ||| 2^1641 ||| 2^1606 ||| 2^1569 ||| 2^1557 ||| 2^724 ||| 2^700 ||| 2^688 ||| 2^508) := propagate (add 677 (c1615 s h eq) (add 629 (c351 s h eq) (add 593 (c350 s h eq) (add 701 (c353 s h eq) (add 682 (c1679 s h eq) (add 1654 (c722 s h eq) (add 1600 (c382 s h eq) (add 592 (c1690 s h eq) (add 1599 (c1659 s h eq) (add 628 (c1630 s h eq) (add 1581 (c1637 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 1605 (c1658 s h eq) (add 1750 (c898 s h eq) (add 1582 (c1270 s h eq) (add 1642 (c1272 s h eq) (add 1744 (c1273 s h eq) (add 509 (c1625 s h eq) (add 490 (c1708 s h eq) (add 676 (c1697 s h eq) (add 725 (c1228 s h eq) (add 1558 (c1199 s h eq) (add 491 (c1698 s h eq) (add 1570 (c1703 s h eq) (add 0 (c492 s h eq) (nil (present s)))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1710 : Cut (present s) (2^845 ||| 2^1011 ||| 2^1569) (2^724 ||| 2^700 ||| 2^688 ||| 2^508) := propagate (add 677 (c1615 s h eq) (add 629 (c351 s h eq) (add 593 (c350 s h eq) (add 701 (c353 s h eq) (add 682 (c1679 s h eq) (add 592 (c1690 s h eq) (add 628 (c1630 s h eq) (add 490 (c182 s h eq) (add 725 (c1644 s h eq) (add 676 (c1697 s h eq) (add 0 (c1230 s h eq) (nil (present s))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1711 : Cut (present s) (2^845 ||| 2^1011 ||| 2^1641) (2^724 ||| 2^700 ||| 2^688 ||| 2^508) := propagate (add 677 (c1615 s h eq) (add 629 (c351 s h eq) (add 593 (c350 s h eq) (add 701 (c353 s h eq) (add 682 (c1679 s h eq) (add 592 (c1690 s h eq) (add 628 (c1630 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 490 (c183 s h eq) (add 491 (c511 s h eq) (add 509 (c816 s h eq) (add 676 (c1697 s h eq) (add 725 (c1698 s h eq) (add 0 (c1228 s h eq) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1712 : Cut (present s) (2^491) (2^1750 ||| 2^1744 ||| 2^1654 ||| 2^1606 ||| 2^1600 ||| 2^1582 ||| 2^1558) := propagate (add 1570 (c492 s h eq) (add 1642 (c494 s h eq) (add 0 (c1703 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c1713 : Cut (present s) (2^676 ||| 2^845 ||| 2^1011 ||| 2^1557) (2^1606 ||| 2^677) := propagate (add 1750 (c1103 s h eq) (add 1558 (c198 s h eq) (add 1654 (c722 s h eq) (add 1600 (c382 s h eq) (add 701 (c353 s h eq) (add 629 (c351 s h eq) (add 593 (c350 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 1582 (c1142 s h eq) (add 725 (c1229 s h eq) (add 1744 (c1275 s h eq) (add 491 (c1712 s h eq) (add 509 (c1698 s h eq) (add 1642 (c996 s h eq) (add 1570 (c994 s h eq) (add 0 (c1703 s h eq) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1714 : Cut (present s) (2^845 ||| 2^1011) (2^1743 ||| 2^1606 ||| 2^724 ||| 2^700 ||| 2^688 ||| 2^508) := propagate (add 1641 (c1711 s h eq) (add 1569 (c1710 s h eq) (add 677 (c1615 s h eq) (add 629 (c351 s h eq) (add 593 (c350 s h eq) (add 701 (c353 s h eq) (add 682 (c1679 s h eq) (add 1654 (c722 s h eq) (add 1600 (c382 s h eq) (add 592 (c1690 s h eq) (add 628 (c1630 s h eq) (add 1557 (c1709 s h eq) (add 1558 (c198 s h eq) (add 1750 (c1103 s h eq) (add 676 (c1713 s h eq) (add 490 (c1697 s h eq) (add 1642 (c1609 s h eq) (add 1744 (c1600 s h eq) (add 1570 (c184 s h eq) (add 1582 (c185 s h eq) (add 0 (c1703 s h eq) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1715 : Cut (present s) (2^845 ||| 2^1011) (2^1743 ||| 2^724 ||| 2^700 ||| 2^688 ||| 2^508) := propagate (add 677 (c1615 s h eq) (add 629 (c351 s h eq) (add 593 (c350 s h eq) (add 701 (c353 s h eq) (add 682 (c1679 s h eq) (add 592 (c1690 s h eq) (add 628 (c1630 s h eq) (add 1606 (c1714 s h eq) (add 490 (c186 s h eq) (add 676 (c1143 s h eq) (add 0 (c1697 s h eq) (nil (present s))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1716 : Cut (present s) (2^688 ||| 2^845 ||| 2^1011) (2^677) := propagate (add 687 (c708 s h eq) (add 681 (c707 s h eq) (add 627 (c706 s h eq) (add 585 (c571 s h eq) (add 531 (c570 s h eq) (add 507 (c569 s h eq) (add 495 (c568 s h eq) (add 459 (c567 s h eq) (add 447 (c566 s h eq) (add 417 (c565 s h eq) (add 405 (c564 s h eq) (add 701 (c353 s h eq) (add 629 (c351 s h eq) (add 593 (c350 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 509 (c1371 s h eq) (add 725 (c1377 s h eq) (add 591 (c1386 s h eq) (add 723 (c1391 s h eq) (add 699 (c1409 s h eq) (add 491 (c1698 s h eq) (add 489 (c497 s h eq) (add 603 (c501 s h eq) (add 0 (c1706 s h eq) (nil (present s))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1717 : Cut (present s) (2^700) 0 := propagate (add 1570 (c1417 s h eq) (add 0 (c1666 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1718 : Cut (present s) (2^724) 0 := propagate (add 1570 (c1431 s h eq) (add 0 (c1667 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1719 : Cut (present s) (2^845 ||| 2^1011) (2^688 ||| 2^508) := propagate (add 700 (c1717 s h eq) (add 724 (c1718 s h eq) (add 1743 (c1715 s h eq) (add 1606 (c1262 s h eq) (add 0 (c1705 s h eq) (nil (present s))))))) (by decide +kernel)
include s h eq in
private theorem c1720 : Cut (present s) (2^845 ||| 2^1011) (2^508) := propagate (add 677 (c1615 s h eq) (add 688 (c1716 s h eq) (add 0 (c1719 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c1721 : Cut (present s) (2^845 ||| 2^1011 ||| 2^1743) (2^677) := propagate (add 508 (c1720 s h eq) (add 790 (c477 s h eq) (add 874 (c482 s h eq) (add 1036 (c1312 s h eq) (add 976 (c1309 s h eq) (add 850 (c480 s h eq) (add 1012 (c1311 s h eq) (add 826 (c720 s h eq) (add 1024 (c1017 s h eq) (add 1060 (c1313 s h eq) (add 802 (c533 s h eq) (add 988 (c1310 s h eq) (add 808 (c719 s h eq) (add 844 (c344 s h eq) (add 832 (c543 s h eq) (add 856 (c721 s h eq) (add 916 (c484 s h eq) (add 892 (c483 s h eq) (add 940 (c535 s h eq) (add 898 (c1700 s h eq) (add 699 (c709 s h eq) (add 603 (c693 s h eq) (add 513 (c475 s h eq) (add 509 (c460 s h eq) (add 687 (c708 s h eq) (add 681 (c707 s h eq) (add 627 (c706 s h eq) (add 585 (c571 s h eq) (add 531 (c570 s h eq) (add 507 (c569 s h eq) (add 495 (c568 s h eq) (add 459 (c567 s h eq) (add 447 (c566 s h eq) (add 417 (c565 s h eq) (add 405 (c564 s h eq) (add 701 (c353 s h eq) (add 629 (c351 s h eq) (add 593 (c350 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 489 (c317 s h eq) (add 591 (c320 s h eq) (add 723 (c422 s h eq) (add 491 (c562 s h eq) (add 725 (c1698 s h eq) (add 639 (c752 s h eq) (add 675 (c753 s h eq) (add 0 (c1696 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1722 : Cut (present s) (2^508 ||| 2^725) (2^687 ||| 2^681 ||| 2^627 ||| 2^585 ||| 2^531 ||| 2^507 ||| 2^495 ||| 2^459 ||| 2^447 ||| 2^417 ||| 2^405) := propagate (add 699 (c709 s h eq) (add 603 (c693 s h eq) (add 513 (c475 s h eq) (add 489 (c746 s h eq) (add 591 (c749 s h eq) (add 639 (c752 s h eq) (add 723 (c757 s h eq) (add 675 (c753 s h eq) (add 0 (c1696 s h eq) (nil (present s))))))))))) (by decide +kernel)
include s h eq in
private theorem c1723 : Cut (present s) (2^845 ||| 2^1011) (2^677) := propagate (add 405 (c564 s h eq) (add 417 (c565 s h eq) (add 447 (c566 s h eq) (add 459 (c567 s h eq) (add 495 (c568 s h eq) (add 507 (c569 s h eq) (add 531 (c570 s h eq) (add 585 (c571 s h eq) (add 627 (c706 s h eq) (add 681 (c707 s h eq) (add 687 (c708 s h eq) (add 508 (c1720 s h eq) (add 725 (c1722 s h eq) (add 790 (c477 s h eq) (add 874 (c482 s h eq) (add 1036 (c1312 s h eq) (add 976 (c1309 s h eq) (add 850 (c480 s h eq) (add 1012 (c1311 s h eq) (add 826 (c720 s h eq) (add 1024 (c1017 s h eq) (add 1060 (c1313 s h eq) (add 802 (c533 s h eq) (add 988 (c1310 s h eq) (add 808 (c719 s h eq) (add 844 (c344 s h eq) (add 832 (c543 s h eq) (add 856 (c721 s h eq) (add 916 (c484 s h eq) (add 892 (c483 s h eq) (add 940 (c535 s h eq) (add 898 (c1700 s h eq) (add 1581 (c560 s h eq) (add 1569 (c664 s h eq) (add 1750 (c666 s h eq) (add 1641 (c654 s h eq) (add 1606 (c470 s h eq) (add 1582 (c469 s h eq) (add 509 (c460 s h eq) (add 1654 (c722 s h eq) (add 1600 (c382 s h eq) (add 701 (c353 s h eq) (add 629 (c351 s h eq) (add 593 (c350 s h eq) (add 1599 (c247 s h eq) (add 1749 (c688 s h eq) (add 1653 (c687 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 1743 (c1721 s h eq) (add 491 (c1698 s h eq) (add 1605 (c549 s h eq) (add 1744 (c572 s h eq) (add 1557 (c1702 s h eq) (add 1558 (c1712 s h eq) (add 0 (c198 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1724 : Cut (present s) (2^845 ||| 2^1011) 0 := propagate (add 1749 (c688 s h eq) (add 1653 (c687 s h eq) (add 844 (c344 s h eq) (add 1599 (c247 s h eq) (add 1600 (c382 s h eq) (add 808 (c719 s h eq) (add 826 (c720 s h eq) (add 856 (c721 s h eq) (add 1024 (c1017 s h eq) (add 976 (c1309 s h eq) (add 988 (c1310 s h eq) (add 1012 (c1311 s h eq) (add 1036 (c1312 s h eq) (add 1060 (c1313 s h eq) (add 1654 (c722 s h eq) (add 832 (c543 s h eq) (add 508 (c1720 s h eq) (add 1582 (c469 s h eq) (add 1606 (c470 s h eq) (add 1642 (c471 s h eq) (add 790 (c477 s h eq) (add 850 (c480 s h eq) (add 874 (c482 s h eq) (add 892 (c483 s h eq) (add 916 (c484 s h eq) (add 1641 (c654 s h eq) (add 1750 (c666 s h eq) (add 1569 (c664 s h eq) (add 1570 (c665 s h eq) (add 802 (c533 s h eq) (add 940 (c535 s h eq) (add 898 (c1700 s h eq) (add 1581 (c560 s h eq) (add 677 (c1723 s h eq) (add 1605 (c697 s h eq) (add 1743 (c352 s h eq) (add 1744 (c723 s h eq) (add 1557 (c1702 s h eq) (add 1558 (c1703 s h eq) (add 0 (c198 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1725 : Cut (present s) (2^508 ||| 2^677 ||| 2^845) 0 := propagate (add 939 (c532 s h eq) (add 1570 (c665 s h eq) (add 1569 (c664 s h eq) (add 1750 (c666 s h eq) (add 1641 (c654 s h eq) (add 1035 (c486 s h eq) (add 1642 (c471 s h eq) (add 1606 (c470 s h eq) (add 1582 (c469 s h eq) (add 891 (c465 s h eq) (add 801 (c464 s h eq) (add 1011 (c1724 s h eq) (add 843 (c266 s h eq) (add 1605 (c697 s h eq) (add 849 (c715 s h eq) (add 855 (c716 s h eq) (add 831 (c1699 s h eq) (add 1581 (c209 s h eq) (add 1600 (c362 s h eq) (add 1744 (c559 s h eq) (add 1557 (c1652 s h eq) (add 1558 (c198 s h eq) (add 1654 (c717 s h eq) (add 0 (c1703 s h eq) (nil (present s)))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1726 : Cut (present s) (2^508 ||| 2^845 ||| 2^855 ||| 2^1744) 0 := propagate (add 629 (c683 s h eq) (add 593 (c631 s h eq) (add 677 (c1725 s h eq) (add 701 (c463 s h eq) (add 509 (c460 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 725 (c271 s h eq) (add 491 (c531 s h eq) (add 0 (c1698 s h eq) (nil (present s)))))))))))) (by decide +kernel)
include s h eq in
private theorem c1727 : Cut (present s) (2^508 ||| 2^845 ||| 2^1744) 0 := propagate (add 677 (c1725 s h eq) (add 939 (c532 s h eq) (add 988 (c537 s h eq) (add 940 (c535 s h eq) (add 802 (c533 s h eq) (add 1012 (c538 s h eq) (add 976 (c536 s h eq) (add 1035 (c486 s h eq) (add 916 (c484 s h eq) (add 892 (c483 s h eq) (add 874 (c482 s h eq) (add 856 (c481 s h eq) (add 850 (c480 s h eq) (add 826 (c479 s h eq) (add 808 (c478 s h eq) (add 790 (c477 s h eq) (add 891 (c465 s h eq) (add 801 (c464 s h eq) (add 701 (c463 s h eq) (add 509 (c460 s h eq) (add 1011 (c1724 s h eq) (add 844 (c344 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 843 (c266 s h eq) (add 831 (c559 s h eq) (add 593 (c631 s h eq) (add 629 (c683 s h eq) (add 855 (c1726 s h eq) (add 849 (c1699 s h eq) (add 898 (c545 s h eq) (add 1024 (c1015 s h eq) (add 1036 (c1246 s h eq) (add 832 (c541 s h eq) (add 1060 (c1700 s h eq) (add 491 (c540 s h eq) (add 725 (c1247 s h eq) (add 0 (c1698 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1728 : Cut (present s) (2^508 ||| 2^845 ||| 2^1600) 0 := propagate (add 677 (c1725 s h eq) (add 939 (c532 s h eq) (add 1035 (c486 s h eq) (add 891 (c465 s h eq) (add 801 (c464 s h eq) (add 701 (c463 s h eq) (add 509 (c460 s h eq) (add 1011 (c1724 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 843 (c266 s h eq) (add 593 (c361 s h eq) (add 831 (c362 s h eq) (add 849 (c363 s h eq) (add 629 (c681 s h eq) (add 855 (c1699 s h eq) (add 725 (c271 s h eq) (add 491 (c531 s h eq) (add 0 (c1698 s h eq) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1729 : Cut (present s) (2^508 ||| 2^845 ||| 2^855 ||| 2^1558) 0 := propagate (add 1605 (c526 s h eq) (add 1557 (c198 s h eq) (add 677 (c1725 s h eq) (add 988 (c537 s h eq) (add 940 (c535 s h eq) (add 802 (c533 s h eq) (add 1569 (c664 s h eq) (add 1641 (c654 s h eq) (add 1012 (c538 s h eq) (add 976 (c536 s h eq) (add 916 (c484 s h eq) (add 892 (c483 s h eq) (add 874 (c482 s h eq) (add 856 (c481 s h eq) (add 850 (c480 s h eq) (add 826 (c479 s h eq) (add 808 (c478 s h eq) (add 790 (c477 s h eq) (add 701 (c463 s h eq) (add 509 (c460 s h eq) (add 1749 (c688 s h eq) (add 1653 (c687 s h eq) (add 844 (c344 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 1581 (c210 s h eq) (add 725 (c271 s h eq) (add 832 (c542 s h eq) (add 898 (c546 s h eq) (add 1024 (c1016 s h eq) (add 1036 (c1196 s h eq) (add 491 (c531 s h eq) (add 1060 (c1700 s h eq) (add 593 (c1010 s h eq) (add 629 (c1698 s h eq) (add 1743 (c309 s h eq) (add 1599 (c686 s h eq) (add 0 (c1702 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1730 : Cut (present s) (2^508 ||| 2^845 ||| 2^849 ||| 2^1558) 0 := propagate (add 1605 (c526 s h eq) (add 1557 (c198 s h eq) (add 677 (c1725 s h eq) (add 988 (c537 s h eq) (add 940 (c535 s h eq) (add 802 (c533 s h eq) (add 1569 (c664 s h eq) (add 1641 (c654 s h eq) (add 1012 (c538 s h eq) (add 976 (c536 s h eq) (add 916 (c484 s h eq) (add 892 (c483 s h eq) (add 874 (c482 s h eq) (add 856 (c481 s h eq) (add 850 (c480 s h eq) (add 826 (c479 s h eq) (add 808 (c478 s h eq) (add 790 (c477 s h eq) (add 701 (c463 s h eq) (add 509 (c460 s h eq) (add 1749 (c688 s h eq) (add 1653 (c687 s h eq) (add 844 (c344 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 1599 (c245 s h eq) (add 898 (c545 s h eq) (add 1024 (c1015 s h eq) (add 1036 (c1246 s h eq) (add 1743 (c342 s h eq) (add 593 (c663 s h eq) (add 832 (c541 s h eq) (add 1060 (c1700 s h eq) (add 1581 (c1702 s h eq) (add 491 (c540 s h eq) (add 725 (c1247 s h eq) (add 629 (c207 s h eq) (add 0 (c1698 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1731 : Cut (present s) (2^508 ||| 2^845 ||| 2^1558) 0 := propagate (add 939 (c532 s h eq) (add 1569 (c664 s h eq) (add 1641 (c654 s h eq) (add 1035 (c486 s h eq) (add 891 (c465 s h eq) (add 801 (c464 s h eq) (add 1011 (c1724 s h eq) (add 843 (c266 s h eq) (add 1557 (c198 s h eq) (add 1605 (c526 s h eq) (add 855 (c1729 s h eq) (add 849 (c1730 s h eq) (add 831 (c1699 s h eq) (add 1581 (c209 s h eq) (add 0 (c1652 s h eq) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1732 : Cut (present s) (2^508 ||| 2^845) 0 := propagate (add 1011 (c1724 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 843 (c266 s h eq) (add 509 (c460 s h eq) (add 701 (c463 s h eq) (add 801 (c464 s h eq) (add 891 (c465 s h eq) (add 1582 (c469 s h eq) (add 1606 (c470 s h eq) (add 1642 (c471 s h eq) (add 1035 (c486 s h eq) (add 1641 (c654 s h eq) (add 1750 (c666 s h eq) (add 1569 (c664 s h eq) (add 1570 (c665 s h eq) (add 939 (c532 s h eq) (add 677 (c1725 s h eq) (add 1744 (c1727 s h eq) (add 1600 (c1728 s h eq) (add 1558 (c1731 s h eq) (add 1654 (c1703 s h eq) (add 593 (c431 s h eq) (add 1581 (c436 s h eq) (add 1605 (c438 s h eq) (add 849 (c528 s h eq) (add 1557 (c717 s h eq) (add 629 (c682 s h eq) (add 831 (c1652 s h eq) (add 855 (c1699 s h eq) (add 725 (c271 s h eq) (add 491 (c531 s h eq) (add 0 (c1698 s h eq) (nil (present s))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1733 : Cut (present s) (2^845 ||| 2^1654) 0 := propagate (add 508 (c1732 s h eq) (add 1569 (c435 s h eq) (add 1605 (c438 s h eq) (add 1641 (c439 s h eq) (add 849 (c528 s h eq) (add 1557 (c717 s h eq) (add 0 (c1707 s h eq) (nil (present s))))))))) (by decide +kernel)
include s h eq in
private theorem c1734 : Cut (present s) (2^845) (2^1641 ||| 2^1569 ||| 2^1557 ||| 2^849) := propagate (add 508 (c1732 s h eq) (add 1581 (c1637 s h eq) (add 939 (c1672 s h eq) (add 831 (c1687 s h eq) (add 1011 (c1724 s h eq) (add 1035 (c1691 s h eq) (add 1605 (c1707 s h eq) (add 801 (c1671 s h eq) (add 0 (c281 s h eq) (nil (present s))))))))))) (by decide +kernel)
include s h eq in
private theorem c1735 : Cut (present s) (2^845) (2^1569 ||| 2^1557 ||| 2^849) := propagate (add 508 (c1732 s h eq) (add 831 (c1687 s h eq) (add 1581 (c1637 s h eq) (add 1011 (c1724 s h eq) (add 939 (c1672 s h eq) (add 1641 (c1734 s h eq) (add 801 (c817 s h eq) (add 1035 (c834 s h eq) (add 0 (c1671 s h eq) (nil (present s))))))))))) (by decide +kernel)
include s h eq in
private theorem c1736 : Cut (present s) (2^845 ||| 2^1569) (2^849) := propagate (add 1011 (c1724 s h eq) (add 843 (c266 s h eq) (add 1035 (c659 s h eq) (add 0 (c1460 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1737 : Cut (present s) (2^701 ||| 2^845 ||| 2^1557 ||| 2^1744) 0 := propagate (add 682 (c1361 s h eq) (add 508 (c1732 s h eq) (add 677 (c1615 s h eq) (add 628 (c1630 s h eq) (add 688 (c1376 s h eq) (add 676 (c1182 s h eq) (add 0 (c1600 s h eq) (nil (present s))))))))) (by decide +kernel)
include s h eq in
private theorem c1738 : Cut (present s) (2^845 ||| 2^1744) (2^849) := propagate (add 1569 (c1736 s h eq) (add 1557 (c1735 s h eq) (add 508 (c1732 s h eq) (add 1581 (c1637 s h eq) (add 939 (c1672 s h eq) (add 1011 (c1724 s h eq) (add 831 (c1687 s h eq) (add 1035 (c383 s h eq) (add 801 (c1671 s h eq) (add 491 (c1250 s h eq) (add 509 (c987 s h eq) (add 677 (c1615 s h eq) (add 628 (c1630 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 593 (c631 s h eq) (add 629 (c683 s h eq) (add 682 (c1361 s h eq) (add 701 (c1737 s h eq) (add 725 (c1698 s h eq) (add 688 (c1377 s h eq) (add 676 (c1227 s h eq) (add 0 (c1600 s h eq) (nil (present s))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1739 : Cut (present s) (2^845) (2^1606 ||| 2^1600 ||| 2^849) := propagate (add 700 (c1717 s h eq) (add 724 (c1718 s h eq) (add 1654 (c1733 s h eq) (add 508 (c1732 s h eq) (add 677 (c1615 s h eq) (add 628 (c1630 s h eq) (add 592 (c1690 s h eq) (add 831 (c1687 s h eq) (add 1581 (c1637 s h eq) (add 1011 (c1724 s h eq) (add 1569 (c1736 s h eq) (add 939 (c1672 s h eq) (add 1557 (c1735 s h eq) (add 1558 (c198 s h eq) (add 1035 (c383 s h eq) (add 405 (c385 s h eq) (add 459 (c386 s h eq) (add 531 (c387 s h eq) (add 603 (c388 s h eq) (add 1750 (c1103 s h eq) (add 801 (c1671 s h eq) (add 417 (c1020 s h eq) (add 447 (c1021 s h eq) (add 495 (c1251 s h eq) (add 507 (c1252 s h eq) (add 585 (c1253 s h eq) (add 681 (c1267 s h eq) (add 490 (c380 s h eq) (add 1744 (c1738 s h eq) (add 1582 (c1621 s h eq) (add 629 (c680 s h eq) (add 489 (c1045 s h eq) (add 676 (c1142 s h eq) (add 682 (c1340 s h eq) (add 688 (c1697 s h eq) (add 593 (c1372 s h eq) (add 701 (c1376 s h eq) (add 591 (c1386 s h eq) (add 627 (c1387 s h eq) (add 687 (c1390 s h eq) (add 723 (c1391 s h eq) (add 699 (c1409 s h eq) (add 0 (c1706 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1740 : Cut (present s) (2^845 ||| 2^849 ||| 2^1582) 0 := propagate (add 700 (c1717 s h eq) (add 724 (c1718 s h eq) (add 676 (c1248 s h eq) (add 593 (c663 s h eq) (add 701 (c802 s h eq) (add 508 (c1732 s h eq) (add 677 (c1615 s h eq) (add 628 (c1630 s h eq) (add 592 (c1690 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 490 (c185 s h eq) (add 491 (c493 s h eq) (add 629 (c680 s h eq) (add 725 (c743 s h eq) (add 682 (c1340 s h eq) (add 509 (c1698 s h eq) (add 688 (c1697 s h eq) (add 0 (c1371 s h eq) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1741 : Cut (present s) (2^688 ||| 2^845 ||| 2^849 ||| 2^1557) (2^629) := propagate (add 603 (c388 s h eq) (add 531 (c387 s h eq) (add 405 (c385 s h eq) (add 593 (c663 s h eq) (add 447 (c1369 s h eq) (add 459 (c1350 s h eq) (add 701 (c802 s h eq) (add 508 (c1732 s h eq) (add 677 (c1615 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 509 (c1371 s h eq) (add 725 (c1377 s h eq) (add 495 (c1384 s h eq) (add 507 (c1385 s h eq) (add 591 (c1386 s h eq) (add 627 (c1387 s h eq) (add 687 (c1390 s h eq) (add 723 (c1391 s h eq) (add 585 (c1406 s h eq) (add 681 (c1408 s h eq) (add 699 (c1409 s h eq) (add 417 (c1410 s h eq) (add 491 (c1698 s h eq) (add 489 (c1706 s h eq) (add 0 (c497 s h eq) (nil (present s)))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1742 : Cut (present s) (2^845 ||| 2^1557) (2^1606 ||| 2^1600 ||| 2^629) := propagate (add 700 (c1717 s h eq) (add 724 (c1718 s h eq) (add 1750 (c1103 s h eq) (add 1558 (c198 s h eq) (add 849 (c1739 s h eq) (add 1582 (c1740 s h eq) (add 676 (c1248 s h eq) (add 593 (c663 s h eq) (add 701 (c802 s h eq) (add 1654 (c1733 s h eq) (add 508 (c1732 s h eq) (add 677 (c1615 s h eq) (add 628 (c1630 s h eq) (add 592 (c1690 s h eq) (add 682 (c1679 s h eq) (add 688 (c1741 s h eq) (add 1744 (c1600 s h eq) (add 490 (c1697 s h eq) (add 1642 (c1609 s h eq) (add 1570 (c1703 s h eq) (add 0 (c184 s h eq) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1743 : Cut (present s) (2^845 ||| 2^1557) (2^1606 ||| 2^1600) := propagate (add 700 (c1717 s h eq) (add 724 (c1718 s h eq) (add 849 (c1739 s h eq) (add 1582 (c1740 s h eq) (add 676 (c1248 s h eq) (add 1654 (c1733 s h eq) (add 508 (c1732 s h eq) (add 677 (c1615 s h eq) (add 628 (c1630 s h eq) (add 592 (c1690 s h eq) (add 1558 (c198 s h eq) (add 1750 (c1103 s h eq) (add 629 (c1742 s h eq) (add 1744 (c683 s h eq) (add 682 (c1329 s h eq) (add 688 (c1373 s h eq) (add 490 (c1697 s h eq) (add 1642 (c1609 s h eq) (add 1570 (c184 s h eq) (add 0 (c1703 s h eq) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1744 : Cut (present s) (2^490 ||| 2^845) (2^1743 ||| 2^1605 ||| 2^1557) := propagate (add 508 (c1732 s h eq) (add 1569 (c182 s h eq) (add 1641 (c183 s h eq) (add 0 (c1658 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1745 : Cut (present s) (2^682 ||| 2^845 ||| 2^849) 0 := propagate (add 593 (c663 s h eq) (add 701 (c802 s h eq) (add 508 (c1732 s h eq) (add 677 (c1615 s h eq) (add 629 (c1329 s h eq) (add 0 (c1679 s h eq) (nil (present s)))))))) (by decide +kernel)
include s h eq in
private theorem c1746 : Cut (present s) (2^845) (2^1606 ||| 2^1600) := propagate (add 700 (c1717 s h eq) (add 724 (c1718 s h eq) (add 508 (c1732 s h eq) (add 677 (c1615 s h eq) (add 628 (c1630 s h eq) (add 592 (c1690 s h eq) (add 1599 (c1659 s h eq) (add 1581 (c1637 s h eq) (add 1749 (c688 s h eq) (add 1653 (c687 s h eq) (add 849 (c1739 s h eq) (add 1605 (c283 s h eq) (add 701 (c802 s h eq) (add 1743 (c342 s h eq) (add 593 (c663 s h eq) (add 676 (c1248 s h eq) (add 1557 (c1743 s h eq) (add 490 (c1744 s h eq) (add 682 (c1745 s h eq) (add 688 (c1697 s h eq) (add 725 (c1377 s h eq) (add 1641 (c1398 s h eq) (add 1569 (c1644 s h eq) (add 0 (c1702 s h eq) (nil (present s)))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1747 : Cut (present s) (2^688 ||| 2^845 ||| 2^1600) 0 := propagate (add 849 (c363 s h eq) (add 1569 (c1736 s h eq) (add 1557 (c1735 s h eq) (add 508 (c1732 s h eq) (add 1035 (c1119 s h eq) (add 1011 (c1724 s h eq) (add 831 (c1687 s h eq) (add 1581 (c1637 s h eq) (add 939 (c1672 s h eq) (add 801 (c1671 s h eq) (add 491 (c1250 s h eq) (add 509 (c987 s h eq) (add 629 (c681 s h eq) (add 593 (c361 s h eq) (add 677 (c1615 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 701 (c1376 s h eq) (add 725 (c1377 s h eq) (add 0 (c1698 s h eq) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1748 : Cut (present s) (2^845 ||| 2^1600) (2^701) := propagate (add 700 (c1717 s h eq) (add 724 (c1718 s h eq) (add 688 (c1747 s h eq) (add 849 (c363 s h eq) (add 1569 (c1736 s h eq) (add 1557 (c1735 s h eq) (add 508 (c1732 s h eq) (add 1035 (c1119 s h eq) (add 1011 (c1724 s h eq) (add 831 (c1687 s h eq) (add 1581 (c1637 s h eq) (add 939 (c1672 s h eq) (add 801 (c1671 s h eq) (add 491 (c1250 s h eq) (add 490 (c380 s h eq) (add 509 (c987 s h eq) (add 629 (c681 s h eq) (add 593 (c361 s h eq) (add 677 (c1615 s h eq) (add 628 (c1630 s h eq) (add 592 (c1690 s h eq) (add 689 (c341 s h eq) (add 683 (c340 s h eq) (add 682 (c1679 s h eq) (add 725 (c1698 s h eq) (add 676 (c1697 s h eq) (add 0 (c1227 s h eq) (nil (present s))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1749 : Cut (present s) (2^845 ||| 2^1600) 0 := propagate (add 700 (c1717 s h eq) (add 724 (c1718 s h eq) (add 508 (c1732 s h eq) (add 677 (c1615 s h eq) (add 628 (c1630 s h eq) (add 592 (c1690 s h eq) (add 831 (c1687 s h eq) (add 1581 (c1637 s h eq) (add 1011 (c1724 s h eq) (add 849 (c363 s h eq) (add 1035 (c1119 s h eq) (add 1569 (c1736 s h eq) (add 939 (c1672 s h eq) (add 1557 (c1735 s h eq) (add 801 (c1671 s h eq) (add 490 (c380 s h eq) (add 688 (c1747 s h eq) (add 701 (c1748 s h eq) (add 682 (c1332 s h eq) (add 676 (c1182 s h eq) (add 0 (c1697 s h eq) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1750 : Cut (present s) (2^845) (2^508) := propagate (add 724 (c1718 s h eq) (add 700 (c1717 s h eq) (add 677 (c1615 s h eq) (add 592 (c1690 s h eq) (add 628 (c1630 s h eq) (add 1600 (c1749 s h eq) (add 1606 (c1746 s h eq) (add 490 (c186 s h eq) (add 593 (c630 s h eq) (add 676 (c1143 s h eq) (add 701 (c1187 s h eq) (add 688 (c1382 s h eq) (add 682 (c1697 s h eq) (add 629 (c1329 s h eq) (add 0 (c1679 s h eq) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1751 : Cut (present s) (2^845) 0 := propagate (add 508 (c1732 s h eq) (add 0 (c1750 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1752 : Cut (present s) (2^1606) 0 := propagate (add 700 (c1717 s h eq) (add 724 (c1718 s h eq) (add 490 (c186 s h eq) (add 508 (c470 s h eq) (add 593 (c630 s h eq) (add 677 (c692 s h eq) (add 592 (c767 s h eq) (add 628 (c928 s h eq) (add 509 (c995 s h eq) (add 676 (c1143 s h eq) (add 701 (c1187 s h eq) (add 688 (c1382 s h eq) (add 682 (c1697 s h eq) (add 491 (c1327 s h eq) (add 629 (c1329 s h eq) (add 683 (c1330 s h eq) (add 689 (c1331 s h eq) (add 725 (c1333 s h eq) (add 0 (c1698 s h eq) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1753 : Cut (present s) (2^677 ||| 2^682 ||| 2^1557) (2^849 ||| 2^801) := propagate (add 603 (c1365 s h eq) (add 591 (c1364 s h eq) (add 531 (c1363 s h eq) (add 855 (c1355 s h eq) (add 843 (c1354 s h eq) (add 831 (c1353 s h eq) (add 675 (c419 s h eq) (add 723 (c1368 s h eq) (add 687 (c1367 s h eq) (add 639 (c1366 s h eq) (add 495 (c1362 s h eq) (add 699 (c1349 s h eq) (add 681 (c1348 s h eq) (add 627 (c1346 s h eq) (add 585 (c1345 s h eq) (add 513 (c1344 s h eq) (add 507 (c1343 s h eq) (add 489 (c1342 s h eq) (add 939 (c1336 s h eq) (add 417 (c1335 s h eq) (add 405 (c1334 s h eq) (add 1035 (c383 s h eq) (add 459 (c386 s h eq) (add 447 (c1696 s h eq) (add 1011 (c566 s h eq) (add 891 (c1028 s h eq) (add 0 (c1699 s h eq) (nil (present s))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1754 : Cut (present s) (2^677 ||| 2^682 ||| 2^891) 0 := propagate (add 603 (c1365 s h eq) (add 591 (c1364 s h eq) (add 531 (c1363 s h eq) (add 675 (c419 s h eq) (add 723 (c1368 s h eq) (add 687 (c1367 s h eq) (add 639 (c1366 s h eq) (add 495 (c1362 s h eq) (add 699 (c1349 s h eq) (add 681 (c1348 s h eq) (add 627 (c1346 s h eq) (add 585 (c1345 s h eq) (add 513 (c1344 s h eq) (add 507 (c1343 s h eq) (add 489 (c1342 s h eq) (add 417 (c1335 s h eq) (add 405 (c1334 s h eq) (add 447 (c1028 s h eq) (add 459 (c1029 s h eq) (add 0 (c1696 s h eq) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1755 : Cut (present s) (2^677 ||| 2^682) (2^1011 ||| 2^849 ||| 2^801) := propagate (add 1557 (c1753 s h eq) (add 891 (c1754 s h eq) (add 1641 (c1359 s h eq) (add 1599 (c1358 s h eq) (add 855 (c1355 s h eq) (add 843 (c1354 s h eq) (add 831 (c1353 s h eq) (add 1749 (c1339 s h eq) (add 1581 (c1338 s h eq) (add 939 (c1336 s h eq) (add 1653 (c1509 s h eq) (add 1035 (c1699 s h eq) (add 1743 (c343 s h eq) (add 1569 (c659 s h eq) (add 1605 (c814 s h eq) (add 0 (c1702 s h eq) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1756 : Cut (present s) (2^677 ||| 2^682 ||| 2^1011) 0 := propagate (add 603 (c1365 s h eq) (add 591 (c1364 s h eq) (add 531 (c1363 s h eq) (add 675 (c419 s h eq) (add 723 (c1368 s h eq) (add 687 (c1367 s h eq) (add 639 (c1366 s h eq) (add 495 (c1362 s h eq) (add 699 (c1349 s h eq) (add 681 (c1348 s h eq) (add 627 (c1346 s h eq) (add 585 (c1345 s h eq) (add 513 (c1344 s h eq) (add 507 (c1343 s h eq) (add 489 (c1342 s h eq) (add 417 (c1335 s h eq) (add 405 (c1334 s h eq) (add 447 (c566 s h eq) (add 459 (c567 s h eq) (add 0 (c1696 s h eq) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1757 : Cut (present s) (2^849) (2^941 ||| 2^857 ||| 2^851 ||| 2^833) := propagate (add 845 (c1751 s h eq) (add 1013 (c594 s h eq) (add 803 (c803 s h eq) (add 893 (c806 s h eq) (add 1037 (c807 s h eq) (add 0 (c1701 s h eq) (nil (present s)))))))) (by decide +kernel)
include s h eq in
private theorem c1758 : Cut (present s) (2^677 ||| 2^682) 0 := propagate (add 723 (c1368 s h eq) (add 687 (c1367 s h eq) (add 639 (c1366 s h eq) (add 495 (c1362 s h eq) (add 699 (c1349 s h eq) (add 681 (c1348 s h eq) (add 627 (c1346 s h eq) (add 585 (c1345 s h eq) (add 513 (c1344 s h eq) (add 507 (c1343 s h eq) (add 489 (c1342 s h eq) (add 941 (c1337 s h eq) (add 417 (c1335 s h eq) (add 405 (c1334 s h eq) (add 675 (c419 s h eq) (add 851 (c689 s h eq) (add 857 (c690 s h eq) (add 833 (c1356 s h eq) (add 531 (c1363 s h eq) (add 591 (c1364 s h eq) (add 603 (c1365 s h eq) (add 1011 (c1756 s h eq) (add 849 (c1757 s h eq) (add 801 (c1755 s h eq) (add 447 (c1021 s h eq) (add 459 (c1022 s h eq) (add 0 (c1696 s h eq) (nil (present s))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1759 : Cut (present s) (2^682) (2^701) := propagate (add 491 (c1327 s h eq) (add 509 (c1328 s h eq) (add 629 (c1329 s h eq) (add 683 (c1330 s h eq) (add 689 (c1331 s h eq) (add 725 (c1333 s h eq) (add 405 (c1334 s h eq) (add 417 (c1335 s h eq) (add 939 (c1336 s h eq) (add 489 (c1342 s h eq) (add 507 (c1343 s h eq) (add 513 (c1344 s h eq) (add 585 (c1345 s h eq) (add 627 (c1346 s h eq) (add 681 (c1348 s h eq) (add 699 (c1349 s h eq) (add 495 (c1362 s h eq) (add 639 (c1366 s h eq) (add 687 (c1367 s h eq) (add 723 (c1368 s h eq) (add 677 (c1758 s h eq) (add 593 (c1698 s h eq) (add 1011 (c350 s h eq) (add 447 (c633 s h eq) (add 531 (c635 s h eq) (add 591 (c636 s h eq) (add 603 (c637 s h eq) (add 675 (c1347 s h eq) (add 459 (c1696 s h eq) (add 831 (c554 s h eq) (add 843 (c699 s h eq) (add 801 (c1022 s h eq) (add 891 (c1029 s h eq) (add 849 (c1350 s h eq) (add 855 (c1351 s h eq) (add 1035 (c1352 s h eq) (add 0 (c1699 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1760 : Cut (present s) (2^593) (2^1600 ||| 2^1011 ||| 2^849 ||| 2^801 ||| 2^688 ||| 2^682 ||| 2^676 ||| 2^628 ||| 2^508) := propagate (add 700 (c1717 s h eq) (add 724 (c1718 s h eq) (add 1606 (c1752 s h eq) (add 845 (c1751 s h eq) (add 1642 (c1609 s h eq) (add 1013 (c355 s h eq) (add 1654 (c431 s h eq) (add 851 (c628 s h eq) (add 857 (c629 s h eq) (add 1744 (c631 s h eq) (add 592 (c759 s h eq) (add 490 (c1697 s h eq) (add 893 (c181 s h eq) (add 1570 (c184 s h eq) (add 1582 (c185 s h eq) (add 1750 (c189 s h eq) (add 1558 (c1703 s h eq) (add 939 (c196 s h eq) (add 1035 (c525 s h eq) (add 803 (c197 s h eq) (add 831 (c667 s h eq) (add 833 (c644 s h eq) (add 1037 (c269 s h eq) (add 941 (c1701 s h eq) (add 843 (c267 s h eq) (add 0 (c1528 s h eq) (nil (present s)))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1761 : Cut (present s) (2^803 ||| 2^1558) (2^1743 ||| 2^1599 ||| 2^1569 ||| 2^1011) := propagate (add 1641 (c818 s h eq) (add 1605 (c284 s h eq) (add 1749 (c1510 s h eq) (add 1653 (c1509 s h eq) (add 1557 (c198 s h eq) (add 1581 (c809 s h eq) (add 0 (c1702 s h eq) (nil (present s))))))))) (by decide +kernel)
include s h eq in
private theorem c1762 : Cut (present s) (2^1037) 44462416477094044620016814065517364315819234512137839319418223093753683069769152238984782576173969417485953521141049383745107056455283979316385016701612810119562585078620784144306669996918164755472032745473116619103061794940554017603803569810311796795332421676021213765222194435200714894238387979539952222733356221498616077566059412214689867427695062249358209962749319281022881717668363600473900367198213343430845031010321541553042408428737585253926969143622069726652144137386590208 := propagate (add 700 (c1717 s h eq) (add 724 (c1718 s h eq) (add 1606 (c1752 s h eq) (add 1570 (c1524 s h eq) (add 940 (c1619 s h eq) (add 1642 (c1609 s h eq) (add 855 (c278 s h eq) (add 802 (c1063 s h eq) (add 832 (c1064 s h eq) (add 850 (c1066 s h eq) (add 856 (c1067 s h eq) (add 898 (c1068 s h eq) (add 916 (c1069 s h eq) (add 976 (c1071 s h eq) (add 988 (c1072 s h eq) (add 1012 (c1073 s h eq) (add 1024 (c1074 s h eq) (add 1036 (c1075 s h eq) (add 1060 (c1076 s h eq) (add 891 (c1699 s h eq) (add 490 (c195 s h eq) (add 808 (c1096 s h eq) (add 826 (c1097 s h eq) (add 874 (c1106 s h eq) (add 892 (c1107 s h eq) (add 844 (c1325 s h eq) (add 592 (c1697 s h eq) (add 790 (c1700 s h eq) (add 1582 (c765 s h eq) (add 1654 (c769 s h eq) (add 1744 (c770 s h eq) (add 1558 (c202 s h eq) (add 1750 (c902 s h eq) (add 0 (c1703 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1763 : Cut (present s) (2^592 ||| 2^803) (2^1600 ||| 2^1569 ||| 2^1011) := propagate (add 1606 (c1752 s h eq) (add 1642 (c949 s h eq) (add 1570 (c842 s h eq) (add 1641 (c818 s h eq) (add 1605 (c284 s h eq) (add 1749 (c1510 s h eq) (add 1653 (c1509 s h eq) (add 1599 (c764 s h eq) (add 1582 (c765 s h eq) (add 1654 (c769 s h eq) (add 1744 (c770 s h eq) (add 1743 (c777 s h eq) (add 1558 (c1761 s h eq) (add 1750 (c1703 s h eq) (add 1581 (c1500 s h eq) (add 1557 (c895 s h eq) (add 0 (c1702 s h eq) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1764 : Cut (present s) (2^803 ||| 2^1750) (2^1035 ||| 2^1011 ||| 2^849 ||| 2^843 ||| 2^592) := propagate (add 700 (c1717 s h eq) (add 724 (c1718 s h eq) (add 509 (c989 s h eq) (add 939 (c945 s h eq) (add 801 (c944 s h eq) (add 683 (c887 s h eq) (add 1641 (c818 s h eq) (add 508 (c466 s h eq) (add 689 (c424 s h eq) (add 1605 (c284 s h eq) (add 1569 (c1460 s h eq) (add 1749 (c1510 s h eq) (add 1653 (c1509 s h eq) (add 490 (c189 s h eq) (add 491 (c513 s h eq) (add 725 (c894 s h eq) (add 1581 (c896 s h eq) (add 1599 (c897 s h eq) (add 1743 (c899 s h eq) (add 855 (c1001 s h eq) (add 682 (c1341 s h eq) (add 1557 (c1702 s h eq) (add 891 (c1101 s h eq) (add 593 (c1003 s h eq) (add 831 (c1699 s h eq) (add 629 (c673 s h eq) (add 628 (c922 s h eq) (add 701 (c1676 s h eq) (add 677 (c1698 s h eq) (add 676 (c1139 s h eq) (add 688 (c1395 s h eq) (add 0 (c1697 s h eq) (nil (present s)))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1765 : Cut (present s) (2^628 ||| 2^803 ||| 2^1599) (2^1035 ||| 2^1011 ||| 2^849 ||| 2^843 ||| 2^701 ||| 2^491) := propagate (add 723 (c1158 s h eq) (add 531 (c1151 s h eq) (add 591 (c605 s h eq) (add 495 (c254 s h eq) (add 447 (c253 s h eq) (add 405 (c251 s h eq) (add 831 (c244 s h eq) (add 593 (c242 s h eq) (add 509 (c989 s h eq) (add 603 (c954 s h eq) (add 585 (c953 s h eq) (add 507 (c952 s h eq) (add 459 (c951 s h eq) (add 417 (c950 s h eq) (add 939 (c945 s h eq) (add 801 (c944 s h eq) (add 683 (c887 s h eq) (add 689 (c424 s h eq) (add 629 (c918 s h eq) (add 725 (c921 s h eq) (add 627 (c942 s h eq) (add 639 (c943 s h eq) (add 687 (c1115 s h eq) (add 677 (c1698 s h eq) (add 675 (c419 s h eq) (add 699 (c1094 s h eq) (add 855 (c1078 s h eq) (add 891 (c1699 s h eq) (add 681 (c1092 s h eq) (add 489 (c1084 s h eq) (add 513 (c1098 s h eq) (add 0 (c1696 s h eq) (nil (present s)))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1766 : Cut (present s) (2^676 ||| 2^803 ||| 2^1558 ||| 2^1599) (2^1035 ||| 2^1011 ||| 2^849 ||| 2^843 ||| 2^701) := propagate (add 723 (c1158 s h eq) (add 531 (c1151 s h eq) (add 591 (c605 s h eq) (add 495 (c254 s h eq) (add 447 (c253 s h eq) (add 405 (c251 s h eq) (add 831 (c244 s h eq) (add 593 (c242 s h eq) (add 491 (c948 s h eq) (add 509 (c989 s h eq) (add 603 (c954 s h eq) (add 585 (c953 s h eq) (add 507 (c952 s h eq) (add 459 (c951 s h eq) (add 417 (c950 s h eq) (add 939 (c945 s h eq) (add 801 (c944 s h eq) (add 683 (c887 s h eq) (add 689 (c424 s h eq) (add 677 (c1139 s h eq) (add 675 (c1156 s h eq) (add 725 (c1231 s h eq) (add 629 (c1698 s h eq) (add 639 (c1174 s h eq) (add 699 (c1175 s h eq) (add 855 (c1163 s h eq) (add 891 (c1699 s h eq) (add 627 (c1091 s h eq) (add 681 (c1092 s h eq) (add 687 (c1093 s h eq) (add 489 (c1171 s h eq) (add 513 (c1177 s h eq) (add 0 (c1696 s h eq) (nil (present s))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1767 : Cut (present s) (2^803 ||| 2^1558 ||| 2^1599) (2^1035 ||| 2^1011 ||| 2^849 ||| 2^843 ||| 2^701 ||| 2^682 ||| 2^592) := propagate (add 700 (c1717 s h eq) (add 724 (c1718 s h eq) (add 593 (c242 s h eq) (add 491 (c948 s h eq) (add 490 (c197 s h eq) (add 509 (c989 s h eq) (add 683 (c887 s h eq) (add 508 (c466 s h eq) (add 689 (c424 s h eq) (add 628 (c1765 s h eq) (add 676 (c1766 s h eq) (add 688 (c1697 s h eq) (add 629 (c1373 s h eq) (add 725 (c1377 s h eq) (add 677 (c1395 s h eq) (add 0 (c1698 s h eq) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1768 : Cut (present s) (2^803 ||| 2^1558 ||| 2^1599) (2^1035 ||| 2^1011 ||| 2^849 ||| 2^843 ||| 2^682 ||| 2^592) := propagate (add 700 (c1717 s h eq) (add 724 (c1718 s h eq) (add 723 (c1158 s h eq) (add 531 (c1151 s h eq) (add 591 (c605 s h eq) (add 495 (c254 s h eq) (add 447 (c253 s h eq) (add 405 (c251 s h eq) (add 490 (c197 s h eq) (add 603 (c954 s h eq) (add 585 (c953 s h eq) (add 507 (c952 s h eq) (add 459 (c951 s h eq) (add 417 (c950 s h eq) (add 508 (c466 s h eq) (add 701 (c1767 s h eq) (add 489 (c1126 s h eq) (add 513 (c1128 s h eq) (add 639 (c1132 s h eq) (add 681 (c1134 s h eq) (add 687 (c1135 s h eq) (add 699 (c1136 s h eq) (add 688 (c1376 s h eq) (add 676 (c1183 s h eq) (add 628 (c1697 s h eq) (add 627 (c942 s h eq) (add 675 (c1133 s h eq) (add 0 (c1696 s h eq) (nil (present s)))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1769 : Cut (present s) (2^682) 0 := propagate (add 701 (c1332 s h eq) (add 0 (c1759 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1770 : Cut (present s) (2^628 ||| 2^803) (2^1750 ||| 2^1654 ||| 2^1600 ||| 2^1558) := propagate (add 1606 (c1752 s h eq) (add 1642 (c949 s h eq) (add 1570 (c842 s h eq) (add 1582 (c927 s h eq) (add 1744 (c970 s h eq) (add 0 (c1703 s h eq) (nil (present s)))))))) (by decide +kernel)
include s h eq in
private theorem c1771 : Cut (present s) (2^490 ||| 2^803) (2^1750 ||| 2^1654 ||| 2^1600 ||| 2^1558) := propagate (add 1606 (c1752 s h eq) (add 1642 (c949 s h eq) (add 1570 (c842 s h eq) (add 1582 (c185 s h eq) (add 1744 (c188 s h eq) (add 0 (c1703 s h eq) (nil (present s)))))))) (by decide +kernel)
include s h eq in
private theorem c1772 : Cut (present s) (2^676 ||| 2^803) (2^1750 ||| 2^1654 ||| 2^1600 ||| 2^1558 ||| 2^1035 ||| 2^1011 ||| 2^849 ||| 2^843 ||| 2^831 ||| 2^701 ||| 2^593) := propagate (add 1606 (c1752 s h eq) (add 509 (c989 s h eq) (add 1642 (c949 s h eq) (add 939 (c945 s h eq) (add 801 (c944 s h eq) (add 683 (c887 s h eq) (add 1570 (c842 s h eq) (add 689 (c424 s h eq) (add 677 (c1139 s h eq) (add 1582 (c1142 s h eq) (add 725 (c1147 s h eq) (add 1744 (c1703 s h eq) (add 629 (c683 s h eq) (add 491 (c1698 s h eq) (add 891 (c485 s h eq) (add 855 (c1148 s h eq) (add 0 (c1699 s h eq) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1773 : Cut (present s) (2^803 ||| 2^1599) (2^1035 ||| 2^1011 ||| 2^849 ||| 2^843 ||| 2^701 ||| 2^592) := propagate (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 1750 (c1764 s h eq) (add 1600 (c367 s h eq) (add 1654 (c437 s h eq) (add 1558 (c1768 s h eq) (add 490 (c1771 s h eq) (add 628 (c1770 s h eq) (add 723 (c1158 s h eq) (add 531 (c1151 s h eq) (add 591 (c605 s h eq) (add 495 (c254 s h eq) (add 447 (c253 s h eq) (add 405 (c251 s h eq) (add 831 (c244 s h eq) (add 593 (c242 s h eq) (add 509 (c989 s h eq) (add 603 (c954 s h eq) (add 585 (c953 s h eq) (add 507 (c952 s h eq) (add 459 (c951 s h eq) (add 417 (c950 s h eq) (add 683 (c887 s h eq) (add 508 (c466 s h eq) (add 689 (c424 s h eq) (add 676 (c1772 s h eq) (add 688 (c1697 s h eq) (add 629 (c1373 s h eq) (add 725 (c1377 s h eq) (add 627 (c1387 s h eq) (add 639 (c1388 s h eq) (add 687 (c1390 s h eq) (add 513 (c1404 s h eq) (add 681 (c1408 s h eq) (add 699 (c1409 s h eq) (add 677 (c1395 s h eq) (add 491 (c1698 s h eq) (add 489 (c497 s h eq) (add 675 (c1389 s h eq) (add 0 (c1696 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1774 : Cut (present s) (2^803 ||| 2^1599) (2^1035 ||| 2^1011 ||| 2^849 ||| 2^843 ||| 2^592) := propagate (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 1750 (c1764 s h eq) (add 508 (c466 s h eq) (add 1600 (c367 s h eq) (add 1654 (c437 s h eq) (add 1558 (c1768 s h eq) (add 628 (c1770 s h eq) (add 490 (c1771 s h eq) (add 701 (c1773 s h eq) (add 688 (c1376 s h eq) (add 676 (c1183 s h eq) (add 0 (c1697 s h eq) (nil (present s)))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1775 : Cut (present s) (2^676 ||| 2^803) (2^1654 ||| 2^1600 ||| 2^1558 ||| 2^1035 ||| 2^1011 ||| 2^849 ||| 2^843 ||| 2^592) := propagate (add 1606 (c1752 s h eq) (add 1570 (c842 s h eq) (add 1642 (c949 s h eq) (add 1750 (c1764 s h eq) (add 1743 (c1654 s h eq) (add 1599 (c1774 s h eq) (add 1641 (c818 s h eq) (add 1605 (c284 s h eq) (add 1569 (c1460 s h eq) (add 1749 (c1510 s h eq) (add 1653 (c1509 s h eq) (add 1582 (c1142 s h eq) (add 1744 (c1703 s h eq) (add 1581 (c1500 s h eq) (add 831 (c559 s h eq) (add 593 (c631 s h eq) (add 1557 (c1702 s h eq) (add 701 (c1772 s h eq) (add 0 (c1182 s h eq) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1776 : Cut (present s) (2^688 ||| 2^803) 0 := propagate (add 509 (c989 s h eq) (add 603 (c954 s h eq) (add 585 (c953 s h eq) (add 507 (c952 s h eq) (add 459 (c951 s h eq) (add 417 (c950 s h eq) (add 683 (c887 s h eq) (add 689 (c424 s h eq) (add 593 (c1372 s h eq) (add 629 (c1373 s h eq) (add 701 (c1376 s h eq) (add 725 (c1377 s h eq) (add 405 (c1378 s h eq) (add 447 (c1379 s h eq) (add 495 (c1384 s h eq) (add 591 (c1386 s h eq) (add 627 (c1387 s h eq) (add 639 (c1388 s h eq) (add 687 (c1390 s h eq) (add 723 (c1391 s h eq) (add 513 (c1404 s h eq) (add 681 (c1408 s h eq) (add 699 (c1409 s h eq) (add 677 (c1395 s h eq) (add 491 (c1698 s h eq) (add 489 (c497 s h eq) (add 531 (c499 s h eq) (add 675 (c1389 s h eq) (add 0 (c1696 s h eq) (nil (present s))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1777 : Cut (present s) (2^490 ||| 2^629 ||| 2^803) (2^1599 ||| 2^1035 ||| 2^1011 ||| 2^849 ||| 2^843) := propagate (add 1557 (c384 s h eq) (add 891 (c195 s h eq) (add 939 (c945 s h eq) (add 801 (c944 s h eq) (add 1641 (c818 s h eq) (add 1605 (c284 s h eq) (add 1569 (c1460 s h eq) (add 1749 (c1510 s h eq) (add 1653 (c1509 s h eq) (add 1743 (c309 s h eq) (add 831 (c673 s h eq) (add 1581 (c1702 s h eq) (add 855 (c1699 s h eq) (add 0 (c210 s h eq) (nil (present s)))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1778 : Cut (present s) (2^803 ||| 2^831) (2^1599 ||| 2^1569 ||| 2^1557 ||| 2^1011) := propagate (add 1641 (c818 s h eq) (add 1605 (c284 s h eq) (add 1749 (c1510 s h eq) (add 1653 (c1509 s h eq) (add 1581 (c209 s h eq) (add 1743 (c311 s h eq) (add 0 (c1702 s h eq) (nil (present s))))))))) (by decide +kernel)
include s h eq in
private theorem c1779 : Cut (present s) (2^490 ||| 2^803) (2^1599 ||| 2^1035 ||| 2^1011 ||| 2^849 ||| 2^843) := propagate (add 509 (c989 s h eq) (add 939 (c945 s h eq) (add 801 (c944 s h eq) (add 683 (c887 s h eq) (add 1641 (c818 s h eq) (add 689 (c424 s h eq) (add 1605 (c284 s h eq) (add 1569 (c1460 s h eq) (add 1749 (c1510 s h eq) (add 1653 (c1509 s h eq) (add 491 (c177 s h eq) (add 701 (c178 s h eq) (add 725 (c179 s h eq) (add 891 (c195 s h eq) (add 1557 (c384 s h eq) (add 629 (c1777 s h eq) (add 831 (c1778 s h eq) (add 855 (c1699 s h eq) (add 1581 (c210 s h eq) (add 677 (c270 s h eq) (add 1743 (c1702 s h eq) (add 593 (c1698 s h eq) (add 0 (c308 s h eq) (nil (present s))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1780 : Cut (present s) (2^629 ||| 2^676 ||| 2^803 ||| 2^891) (2^1750 ||| 2^1558) := propagate (add 1606 (c1752 s h eq) (add 489 (c1171 s h eq) (add 675 (c1156 s h eq) (add 1582 (c1142 s h eq) (add 687 (c1093 s h eq) (add 681 (c1092 s h eq) (add 627 (c1091 s h eq) (add 495 (c1085 s h eq) (add 447 (c1028 s h eq) (add 405 (c728 s h eq) (add 603 (c954 s h eq) (add 585 (c953 s h eq) (add 507 (c952 s h eq) (add 459 (c951 s h eq) (add 417 (c950 s h eq) (add 1642 (c949 s h eq) (add 1570 (c842 s h eq) (add 1744 (c683 s h eq) (add 531 (c1172 s h eq) (add 639 (c1174 s h eq) (add 723 (c1176 s h eq) (add 699 (c1175 s h eq) (add 591 (c1173 s h eq) (add 513 (c1696 s h eq) (add 1600 (c1178 s h eq) (add 1654 (c1179 s h eq) (add 0 (c1703 s h eq) (nil (present s))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1781 : Cut (present s) (2^803 ||| 2^891) (2^1750 ||| 2^1558 ||| 2^628 ||| 2^592 ||| 2^490) := propagate (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 700 (c1717 s h eq) (add 1606 (c1752 s h eq) (add 725 (c738 s h eq) (add 491 (c485 s h eq) (add 688 (c1776 s h eq) (add 509 (c989 s h eq) (add 1642 (c949 s h eq) (add 683 (c887 s h eq) (add 1570 (c842 s h eq) (add 508 (c466 s h eq) (add 689 (c424 s h eq) (add 676 (c1697 s h eq) (add 701 (c1660 s h eq) (add 677 (c1139 s h eq) (add 1582 (c1142 s h eq) (add 629 (c1780 s h eq) (add 593 (c1698 s h eq) (add 1600 (c361 s h eq) (add 1654 (c431 s h eq) (add 1744 (c631 s h eq) (add 0 (c1703 s h eq) (nil (present s))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1782 : Cut (present s) (2^491 ||| 2^628 ||| 2^803) (2^675) := propagate (add 687 (c1115 s h eq) (add 723 (c1095 s h eq) (add 531 (c1087 s h eq) (add 639 (c943 s h eq) (add 627 (c942 s h eq) (add 1595 (c939 s h eq) (add 495 (c931 s h eq) (add 447 (c929 s h eq) (add 1781 (c963 s h eq) (add 1751 (c962 s h eq) (add 1739 (c960 s h eq) (add 1661 (c959 s h eq) (add 1655 (c958 s h eq) (add 1649 (c957 s h eq) (add 1577 (c956 s h eq) (add 603 (c954 s h eq) (add 585 (c953 s h eq) (add 507 (c952 s h eq) (add 459 (c951 s h eq) (add 417 (c950 s h eq) (add 1601 (c875 s h eq) (add 1571 (c411 s h eq) (add 1613 (c335 s h eq) (add 405 (c495 s h eq) (add 489 (c497 s h eq) (add 513 (c498 s h eq) (add 1583 (c505 s h eq) (add 1607 (c506 s h eq) (add 1643 (c507 s h eq) (add 681 (c600 s h eq) (add 699 (c602 s h eq) (add 1745 (c961 s h eq) (add 1559 (c955 s h eq) (add 1793 (c964 s h eq) (add 591 (c1696 s h eq) (add 1667 (c1704 s h eq) (add 0 (c967 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1783 : Cut (present s) (2^405 ||| 2^628 ||| 2^803) 0 := propagate (add 1011 (c941 s h eq) (add 1749 (c1510 s h eq) (add 1743 (c966 s h eq) (add 1653 (c1000 s h eq) (add 1641 (c818 s h eq) (add 1569 (c782 s h eq) (add 1605 (c284 s h eq) (add 1581 (c215 s h eq) (add 1599 (c251 s h eq) (add 1557 (c385 s h eq) (add 0 (c1702 s h eq) (nil (present s))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1784 : Cut (present s) (2^628 ||| 2^803 ||| 2^1581) (2^1558) := propagate (add 1606 (c1752 s h eq) (add 1595 (c939 s h eq) (add 1582 (c927 s h eq) (add 1781 (c963 s h eq) (add 1751 (c962 s h eq) (add 1739 (c960 s h eq) (add 1661 (c959 s h eq) (add 1655 (c958 s h eq) (add 1649 (c957 s h eq) (add 1577 (c956 s h eq) (add 1601 (c875 s h eq) (add 1571 (c411 s h eq) (add 1613 (c335 s h eq) (add 1583 (c226 s h eq) (add 1607 (c229 s h eq) (add 1643 (c230 s h eq) (add 1667 (c233 s h eq) (add 1745 (c235 s h eq) (add 1793 (c237 s h eq) (add 1654 (c436 s h eq) (add 1600 (c1500 s h eq) (add 1559 (c1704 s h eq) (add 0 (c402 s h eq) (nil (present s))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1785 : Cut (present s) (2^628 ||| 2^677 ||| 2^803 ||| 2^1600) (2^849 ||| 2^675) := propagate (add 843 (c1081 s h eq) (add 591 (c373 s h eq) (add 405 (c1783 s h eq) (add 687 (c1115 s h eq) (add 723 (c1095 s h eq) (add 531 (c1087 s h eq) (add 639 (c943 s h eq) (add 627 (c942 s h eq) (add 1011 (c941 s h eq) (add 495 (c931 s h eq) (add 447 (c929 s h eq) (add 831 (c922 s h eq) (add 603 (c954 s h eq) (add 585 (c953 s h eq) (add 507 (c952 s h eq) (add 459 (c951 s h eq) (add 417 (c950 s h eq) (add 1035 (c946 s h eq) (add 939 (c945 s h eq) (add 801 (c944 s h eq) (add 699 (c1094 s h eq) (add 855 (c1078 s h eq) (add 891 (c1699 s h eq) (add 681 (c1092 s h eq) (add 513 (c1099 s h eq) (add 489 (c1084 s h eq) (add 0 (c1696 s h eq) (nil (present s))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1786 : Cut (present s) (2^628 ||| 2^803 ||| 2^1600) (2^849 ||| 2^675 ||| 2^593) := propagate (add 491 (c1782 s h eq) (add 405 (c1783 s h eq) (add 687 (c1115 s h eq) (add 723 (c1095 s h eq) (add 531 (c1087 s h eq) (add 639 (c943 s h eq) (add 627 (c942 s h eq) (add 495 (c931 s h eq) (add 447 (c929 s h eq) (add 725 (c921 s h eq) (add 629 (c918 s h eq) (add 509 (c989 s h eq) (add 603 (c954 s h eq) (add 585 (c953 s h eq) (add 507 (c952 s h eq) (add 459 (c951 s h eq) (add 417 (c950 s h eq) (add 683 (c887 s h eq) (add 689 (c424 s h eq) (add 591 (c373 s h eq) (add 677 (c1785 s h eq) (add 701 (c1698 s h eq) (add 489 (c1126 s h eq) (add 513 (c1128 s h eq) (add 681 (c1134 s h eq) (add 699 (c1136 s h eq) (add 0 (c1696 s h eq) (nil (present s))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1787 : Cut (present s) (2^628 ||| 2^701 ||| 2^803) (2^675) := propagate (add 405 (c1783 s h eq) (add 687 (c1115 s h eq) (add 723 (c1095 s h eq) (add 531 (c1087 s h eq) (add 639 (c943 s h eq) (add 627 (c942 s h eq) (add 495 (c931 s h eq) (add 447 (c929 s h eq) (add 603 (c954 s h eq) (add 585 (c953 s h eq) (add 507 (c952 s h eq) (add 459 (c951 s h eq) (add 417 (c950 s h eq) (add 489 (c1126 s h eq) (add 513 (c1128 s h eq) (add 591 (c1130 s h eq) (add 681 (c1134 s h eq) (add 699 (c1136 s h eq) (add 0 (c1696 s h eq) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1788 : Cut (present s) (2^628 ||| 2^803) (2^1654 ||| 2^1600 ||| 2^849 ||| 2^843) := propagate (add 1011 (c941 s h eq) (add 1569 (c782 s h eq) (add 592 (c1763 s h eq) (add 1743 (c966 s h eq) (add 1035 (c946 s h eq) (add 1750 (c1764 s h eq) (add 1599 (c1774 s h eq) (add 1558 (c1770 s h eq) (add 0 (c1761 s h eq) (nil (present s))))))))))) (by decide +kernel)
include s h eq in
private theorem c1789 : Cut (present s) (2^628 ||| 2^803) (2^1654 ||| 2^1600 ||| 2^1581 ||| 2^849) := propagate (add 1606 (c1752 s h eq) (add 1011 (c941 s h eq) (add 1749 (c1510 s h eq) (add 1744 (c970 s h eq) (add 1743 (c966 s h eq) (add 1582 (c927 s h eq) (add 1653 (c1000 s h eq) (add 1642 (c949 s h eq) (add 1570 (c842 s h eq) (add 1641 (c818 s h eq) (add 1569 (c782 s h eq) (add 1605 (c284 s h eq) (add 843 (c1788 s h eq) (add 1599 (c968 s h eq) (add 1558 (c1761 s h eq) (add 1557 (c1702 s h eq) (add 1750 (c1703 s h eq) (add 0 (c1083 s h eq) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1790 : Cut (present s) (2^628 ||| 2^803) (2^849 ||| 2^675 ||| 2^593) := propagate (add 701 (c1787 s h eq) (add 491 (c1782 s h eq) (add 405 (c1783 s h eq) (add 687 (c1115 s h eq) (add 723 (c1095 s h eq) (add 531 (c1087 s h eq) (add 639 (c943 s h eq) (add 627 (c942 s h eq) (add 1011 (c941 s h eq) (add 495 (c931 s h eq) (add 447 (c929 s h eq) (add 831 (c922 s h eq) (add 725 (c921 s h eq) (add 629 (c918 s h eq) (add 509 (c989 s h eq) (add 603 (c954 s h eq) (add 585 (c953 s h eq) (add 507 (c952 s h eq) (add 459 (c951 s h eq) (add 417 (c950 s h eq) (add 1035 (c946 s h eq) (add 939 (c945 s h eq) (add 801 (c944 s h eq) (add 683 (c887 s h eq) (add 689 (c424 s h eq) (add 1600 (c1786 s h eq) (add 677 (c1698 s h eq) (add 699 (c1094 s h eq) (add 855 (c1078 s h eq) (add 1581 (c1077 s h eq) (add 591 (c1089 s h eq) (add 1654 (c1789 s h eq) (add 843 (c1082 s h eq) (add 513 (c1100 s h eq) (add 891 (c1699 s h eq) (add 681 (c1092 s h eq) (add 489 (c1084 s h eq) (add 0 (c1696 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1791 : Cut (present s) (2^593 ||| 2^628 ||| 2^803) (2^849) := propagate (add 1743 (c966 s h eq) (add 1011 (c941 s h eq) (add 1569 (c782 s h eq) (add 1599 (c242 s h eq) (add 1600 (c361 s h eq) (add 1654 (c431 s h eq) (add 1558 (c1761 s h eq) (add 1581 (c1789 s h eq) (add 0 (c1784 s h eq) (nil (present s))))))))))) (by decide +kernel)
include s h eq in
private theorem c1792 : Cut (present s) (2^628 ||| 2^803) (2^849) := propagate (add 1653 (c1000 s h eq) (add 509 (c989 s h eq) (add 1781 (c963 s h eq) (add 1751 (c962 s h eq) (add 1739 (c960 s h eq) (add 1661 (c959 s h eq) (add 1655 (c958 s h eq) (add 1649 (c957 s h eq) (add 1577 (c956 s h eq) (add 683 (c887 s h eq) (add 1601 (c875 s h eq) (add 1641 (c818 s h eq) (add 1569 (c782 s h eq) (add 689 (c424 s h eq) (add 1571 (c411 s h eq) (add 1613 (c335 s h eq) (add 1605 (c284 s h eq) (add 629 (c918 s h eq) (add 725 (c921 s h eq) (add 1595 (c939 s h eq) (add 1011 (c941 s h eq) (add 1743 (c966 s h eq) (add 1749 (c1510 s h eq) (add 593 (c1791 s h eq) (add 675 (c1790 s h eq) (add 677 (c419 s h eq) (add 701 (c1133 s h eq) (add 491 (c1698 s h eq) (add 1583 (c505 s h eq) (add 1607 (c506 s h eq) (add 1643 (c507 s h eq) (add 1745 (c961 s h eq) (add 1557 (c947 s h eq) (add 1559 (c955 s h eq) (add 1793 (c964 s h eq) (add 1558 (c948 s h eq) (add 1667 (c1704 s h eq) (add 1581 (c1784 s h eq) (add 1654 (c459 s h eq) (add 1599 (c1702 s h eq) (add 1600 (c1789 s h eq) (add 0 (c367 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1793 : Cut (present s) (2^675 ||| 2^803 ||| 2^1600) (2^849 ||| 2^593) := propagate (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 676 (c1156 s h eq) (add 677 (c419 s h eq) (add 628 (c1792 s h eq) (add 688 (c1776 s h eq) (add 509 (c989 s h eq) (add 1035 (c946 s h eq) (add 683 (c887 s h eq) (add 508 (c466 s h eq) (add 689 (c424 s h eq) (add 1599 (c367 s h eq) (add 1011 (c382 s h eq) (add 592 (c766 s h eq) (add 490 (c1697 s h eq) (add 491 (c177 s h eq) (add 701 (c178 s h eq) (add 725 (c179 s h eq) (add 843 (c1779 s h eq) (add 629 (c1698 s h eq) (add 0 (c399 s h eq) (nil (present s)))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1794 : Cut (present s) (2^675 ||| 2^803) (2^1600 ||| 2^1011 ||| 2^628 ||| 2^593) := propagate (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 676 (c1156 s h eq) (add 677 (c419 s h eq) (add 688 (c1776 s h eq) (add 1653 (c1000 s h eq) (add 509 (c989 s h eq) (add 683 (c887 s h eq) (add 1641 (c818 s h eq) (add 1569 (c782 s h eq) (add 508 (c466 s h eq) (add 689 (c424 s h eq) (add 1605 (c284 s h eq) (add 1749 (c1510 s h eq) (add 592 (c1763 s h eq) (add 490 (c1697 s h eq) (add 491 (c177 s h eq) (add 701 (c178 s h eq) (add 725 (c179 s h eq) (add 1750 (c189 s h eq) (add 1558 (c197 s h eq) (add 1557 (c384 s h eq) (add 1654 (c1771 s h eq) (add 629 (c1698 s h eq) (add 1581 (c436 s h eq) (add 1599 (c437 s h eq) (add 1743 (c309 s h eq) (add 0 (c1702 s h eq) (nil (present s))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1795 : Cut (present s) (2^675 ||| 2^803) (2^849 ||| 2^593) := propagate (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 676 (c1156 s h eq) (add 677 (c419 s h eq) (add 628 (c1792 s h eq) (add 688 (c1776 s h eq) (add 509 (c989 s h eq) (add 683 (c887 s h eq) (add 508 (c466 s h eq) (add 689 (c424 s h eq) (add 1600 (c1793 s h eq) (add 1011 (c1794 s h eq) (add 629 (c351 s h eq) (add 701 (c353 s h eq) (add 592 (c781 s h eq) (add 490 (c1697 s h eq) (add 491 (c177 s h eq) (add 725 (c179 s h eq) (add 0 (c1698 s h eq) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1796 : Cut (present s) (2^675 ||| 2^803) (2^849) := propagate (add 682 (c1769 s h eq) (add 628 (c1792 s h eq) (add 688 (c1776 s h eq) (add 801 (c944 s h eq) (add 508 (c466 s h eq) (add 676 (c1156 s h eq) (add 593 (c1795 s h eq) (add 1011 (c350 s h eq) (add 1600 (c361 s h eq) (add 0 (c1760 s h eq) (nil (present s)))))))))))) (by decide +kernel)
include s h eq in
private theorem c1797 : Cut (present s) (2^593 ||| 2^803) (2^849) := propagate (add 682 (c1769 s h eq) (add 1606 (c1752 s h eq) (add 628 (c1792 s h eq) (add 688 (c1776 s h eq) (add 1653 (c1000 s h eq) (add 1642 (c949 s h eq) (add 1035 (c946 s h eq) (add 801 (c944 s h eq) (add 1570 (c842 s h eq) (add 1641 (c818 s h eq) (add 1569 (c782 s h eq) (add 508 (c466 s h eq) (add 1605 (c284 s h eq) (add 1599 (c242 s h eq) (add 1743 (c308 s h eq) (add 1011 (c350 s h eq) (add 1600 (c361 s h eq) (add 1654 (c431 s h eq) (add 1744 (c631 s h eq) (add 592 (c759 s h eq) (add 1558 (c1761 s h eq) (add 1749 (c1510 s h eq) (add 676 (c1760 s h eq) (add 1582 (c1142 s h eq) (add 843 (c1775 s h eq) (add 1750 (c1703 s h eq) (add 1581 (c1500 s h eq) (add 1557 (c1083 s h eq) (add 0 (c1702 s h eq) (nil (present s))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1798 : Cut (present s) (2^676 ||| 2^803) (2^1743 ||| 2^1654 ||| 2^1600 ||| 2^1599 ||| 2^1581 ||| 2^1011 ||| 2^849) := propagate (add 1606 (c1752 s h eq) (add 725 (c1147 s h eq) (add 1582 (c1142 s h eq) (add 677 (c1139 s h eq) (add 1569 (c782 s h eq) (add 592 (c1763 s h eq) (add 1749 (c1510 s h eq) (add 593 (c1797 s h eq) (add 1653 (c1000 s h eq) (add 509 (c989 s h eq) (add 1642 (c949 s h eq) (add 1035 (c946 s h eq) (add 683 (c887 s h eq) (add 1570 (c842 s h eq) (add 1641 (c818 s h eq) (add 689 (c424 s h eq) (add 1605 (c284 s h eq) (add 1558 (c1761 s h eq) (add 1557 (c1702 s h eq) (add 843 (c1775 s h eq) (add 491 (c947 s h eq) (add 701 (c1182 s h eq) (add 1750 (c1083 s h eq) (add 629 (c1698 s h eq) (add 1744 (c1703 s h eq) (add 0 (c683 s h eq) (nil (present s)))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1799 : Cut (present s) (2^676 ||| 2^803 ||| 2^1743) (2^1654 ||| 2^1600 ||| 2^593) := propagate (add 1606 (c1752 s h eq) (add 725 (c1147 s h eq) (add 677 (c1139 s h eq) (add 509 (c989 s h eq) (add 1642 (c949 s h eq) (add 683 (c887 s h eq) (add 1570 (c842 s h eq) (add 689 (c424 s h eq) (add 629 (c309 s h eq) (add 1750 (c899 s h eq) (add 1558 (c1654 s h eq) (add 491 (c948 s h eq) (add 701 (c1185 s h eq) (add 0 (c1698 s h eq) (nil (present s)))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1800 : Cut (present s) (2^676 ||| 2^803) (2^1654 ||| 2^1600 ||| 2^1599 ||| 2^1011 ||| 2^849) := propagate (add 1606 (c1752 s h eq) (add 1582 (c1142 s h eq) (add 593 (c1797 s h eq) (add 1569 (c782 s h eq) (add 1743 (c1799 s h eq) (add 1558 (c1761 s h eq) (add 1581 (c1798 s h eq) (add 0 (c1500 s h eq) (nil (present s)))))))))) (by decide +kernel)
include s h eq in
private theorem c1801 : Cut (present s) (2^676 ||| 2^803 ||| 2^1654) (2^1743 ||| 2^1599 ||| 2^1011 ||| 2^849 ||| 2^592) := propagate (add 1581 (c436 s h eq) (add 701 (c433 s h eq) (add 725 (c1147 s h eq) (add 677 (c1139 s h eq) (add 1749 (c1510 s h eq) (add 593 (c1797 s h eq) (add 1653 (c1000 s h eq) (add 509 (c989 s h eq) (add 1035 (c946 s h eq) (add 939 (c945 s h eq) (add 801 (c944 s h eq) (add 683 (c887 s h eq) (add 1641 (c818 s h eq) (add 1569 (c782 s h eq) (add 689 (c424 s h eq) (add 1605 (c284 s h eq) (add 1558 (c1761 s h eq) (add 1557 (c1702 s h eq) (add 491 (c947 s h eq) (add 843 (c703 s h eq) (add 629 (c1698 s h eq) (add 1750 (c1764 s h eq) (add 831 (c673 s h eq) (add 855 (c1163 s h eq) (add 891 (c1780 s h eq) (add 0 (c1699 s h eq) (nil (present s)))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1802 : Cut (present s) (2^676 ||| 2^803) (2^1600 ||| 2^1599 ||| 2^1011 ||| 2^849) := propagate (add 725 (c1147 s h eq) (add 677 (c1139 s h eq) (add 1569 (c782 s h eq) (add 592 (c1763 s h eq) (add 593 (c1797 s h eq) (add 509 (c989 s h eq) (add 1781 (c963 s h eq) (add 1751 (c962 s h eq) (add 1739 (c960 s h eq) (add 1661 (c959 s h eq) (add 1655 (c958 s h eq) (add 1649 (c957 s h eq) (add 1577 (c956 s h eq) (add 683 (c887 s h eq) (add 1601 (c875 s h eq) (add 689 (c424 s h eq) (add 1571 (c411 s h eq) (add 1613 (c335 s h eq) (add 1654 (c1800 s h eq) (add 701 (c433 s h eq) (add 1583 (c453 s h eq) (add 1643 (c455 s h eq) (add 1667 (c459 s h eq) (add 1743 (c1801 s h eq) (add 629 (c309 s h eq) (add 1595 (c325 s h eq) (add 1607 (c326 s h eq) (add 1745 (c328 s h eq) (add 1793 (c331 s h eq) (add 491 (c1698 s h eq) (add 1559 (c1704 s h eq) (add 0 (c955 s h eq) (nil (present s)))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1803 : Cut (present s) (2^676 ||| 2^803) (2^1600 ||| 2^1011 ||| 2^849) := propagate (add 1569 (c782 s h eq) (add 592 (c1763 s h eq) (add 593 (c1797 s h eq) (add 675 (c1796 s h eq) (add 509 (c989 s h eq) (add 1781 (c963 s h eq) (add 1751 (c962 s h eq) (add 1739 (c960 s h eq) (add 1661 (c959 s h eq) (add 1655 (c958 s h eq) (add 1649 (c957 s h eq) (add 1577 (c956 s h eq) (add 603 (c954 s h eq) (add 585 (c953 s h eq) (add 507 (c952 s h eq) (add 459 (c951 s h eq) (add 417 (c950 s h eq) (add 1035 (c946 s h eq) (add 683 (c887 s h eq) (add 1601 (c875 s h eq) (add 689 (c424 s h eq) (add 1571 (c411 s h eq) (add 1613 (c335 s h eq) (add 677 (c1139 s h eq) (add 725 (c1147 s h eq) (add 1599 (c1802 s h eq) (add 405 (c251 s h eq) (add 447 (c253 s h eq) (add 495 (c254 s h eq) (add 1595 (c258 s h eq) (add 1607 (c259 s h eq) (add 1793 (c262 s h eq) (add 591 (c605 s h eq) (add 531 (c1151 s h eq) (add 723 (c1158 s h eq) (add 843 (c1774 s h eq) (add 701 (c1183 s h eq) (add 629 (c263 s h eq) (add 627 (c1154 s h eq) (add 491 (c1698 s h eq) (add 489 (c497 s h eq) (add 513 (c498 s h eq) (add 1583 (c505 s h eq) (add 1643 (c507 s h eq) (add 681 (c600 s h eq) (add 699 (c602 s h eq) (add 1745 (c961 s h eq) (add 1559 (c955 s h eq) (add 687 (c1157 s h eq) (add 639 (c1696 s h eq) (add 1667 (c1704 s h eq) (add 0 (c1155 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1804 : Cut (present s) (2^803) (2^1600 ||| 2^1011 ||| 2^849) := propagate (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 628 (c1792 s h eq) (add 688 (c1776 s h eq) (add 1653 (c1000 s h eq) (add 1781 (c963 s h eq) (add 1751 (c962 s h eq) (add 1739 (c960 s h eq) (add 1661 (c959 s h eq) (add 1655 (c958 s h eq) (add 1649 (c957 s h eq) (add 1577 (c956 s h eq) (add 1601 (c875 s h eq) (add 1641 (c818 s h eq) (add 1569 (c782 s h eq) (add 508 (c466 s h eq) (add 1571 (c411 s h eq) (add 1613 (c335 s h eq) (add 1605 (c284 s h eq) (add 1749 (c1510 s h eq) (add 592 (c1763 s h eq) (add 676 (c1803 s h eq) (add 490 (c1697 s h eq) (add 1750 (c189 s h eq) (add 1583 (c205 s h eq) (add 1595 (c206 s h eq) (add 1643 (c260 s h eq) (add 1558 (c197 s h eq) (add 1557 (c384 s h eq) (add 1654 (c1771 s h eq) (add 1581 (c436 s h eq) (add 1599 (c437 s h eq) (add 1667 (c459 s h eq) (add 1559 (c446 s h eq) (add 1743 (c1702 s h eq) (add 1607 (c326 s h eq) (add 1745 (c328 s h eq) (add 1793 (c331 s h eq) (add 0 (c1704 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1805 : Cut (present s) (2^490 ||| 2^803 ||| 2^1011) (2^593) := propagate (add 1749 (c563 s h eq) (add 701 (c353 s h eq) (add 629 (c351 s h eq) (add 1599 (c247 s h eq) (add 1653 (c1000 s h eq) (add 509 (c989 s h eq) (add 683 (c887 s h eq) (add 1641 (c818 s h eq) (add 1569 (c782 s h eq) (add 689 (c424 s h eq) (add 1605 (c284 s h eq) (add 491 (c177 s h eq) (add 725 (c179 s h eq) (add 1557 (c384 s h eq) (add 677 (c1698 s h eq) (add 1581 (c718 s h eq) (add 1743 (c352 s h eq) (add 0 (c1702 s h eq) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1806 : Cut (present s) (2^803 ||| 2^1011) (2^628 ||| 2^593) := propagate (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 688 (c1776 s h eq) (add 1653 (c1000 s h eq) (add 509 (c989 s h eq) (add 683 (c887 s h eq) (add 1641 (c818 s h eq) (add 1569 (c782 s h eq) (add 508 (c466 s h eq) (add 689 (c424 s h eq) (add 1605 (c284 s h eq) (add 1599 (c247 s h eq) (add 629 (c351 s h eq) (add 701 (c353 s h eq) (add 1749 (c563 s h eq) (add 592 (c781 s h eq) (add 490 (c1805 s h eq) (add 676 (c1697 s h eq) (add 677 (c1139 s h eq) (add 1581 (c1274 s h eq) (add 1743 (c1159 s h eq) (add 725 (c1228 s h eq) (add 491 (c1698 s h eq) (add 1557 (c1702 s h eq) (add 0 (c947 s h eq) (nil (present s)))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1807 : Cut (present s) (2^676 ||| 2^803 ||| 2^1557) (2^1558 ||| 2^849) := propagate (add 628 (c1792 s h eq) (add 593 (c1797 s h eq) (add 1011 (c1806 s h eq) (add 1600 (c1804 s h eq) (add 701 (c1186 s h eq) (add 725 (c1147 s h eq) (add 677 (c1139 s h eq) (add 592 (c766 s h eq) (add 831 (c362 s h eq) (add 509 (c989 s h eq) (add 1035 (c946 s h eq) (add 939 (c945 s h eq) (add 801 (c944 s h eq) (add 683 (c887 s h eq) (add 689 (c424 s h eq) (add 490 (c384 s h eq) (add 491 (c947 s h eq) (add 629 (c1698 s h eq) (add 855 (c1163 s h eq) (add 843 (c399 s h eq) (add 1750 (c1764 s h eq) (add 891 (c1699 s h eq) (add 0 (c1781 s h eq) (nil (present s))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1808 : Cut (present s) (2^1581 ||| 2^1600) (2^1781 ||| 2^1751 ||| 2^1739 ||| 2^1661 ||| 2^1655 ||| 2^1649 ||| 2^1613 ||| 2^1601 ||| 2^1577 ||| 2^1571) := propagate (add 1793 (c398 s h eq) (add 1607 (c392 s h eq) (add 1595 (c390 s h eq) (add 1583 (c226 s h eq) (add 1643 (c230 s h eq) (add 1667 (c233 s h eq) (add 1745 (c235 s h eq) (add 1559 (c402 s h eq) (add 0 (c1704 s h eq) (nil (present s))))))))))) (by decide +kernel)
include s h eq in
private theorem c1809 : Cut (present s) (2^803) (2^1743) := propagate (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 1613 (c335 s h eq) (add 1571 (c411 s h eq) (add 1601 (c875 s h eq) (add 1577 (c956 s h eq) (add 1649 (c957 s h eq) (add 1655 (c958 s h eq) (add 1661 (c959 s h eq) (add 1739 (c960 s h eq) (add 1751 (c962 s h eq) (add 1781 (c963 s h eq) (add 849 (c803 s h eq) (add 628 (c1792 s h eq) (add 593 (c1797 s h eq) (add 1011 (c1806 s h eq) (add 1600 (c1804 s h eq) (add 1581 (c1808 s h eq) (add 592 (c766 s h eq) (add 1599 (c367 s h eq) (add 1749 (c1510 s h eq) (add 688 (c1776 s h eq) (add 1653 (c1000 s h eq) (add 1641 (c818 s h eq) (add 1569 (c782 s h eq) (add 508 (c466 s h eq) (add 1605 (c284 s h eq) (add 1558 (c1761 s h eq) (add 1557 (c1702 s h eq) (add 490 (c384 s h eq) (add 676 (c1807 s h eq) (add 0 (c1697 s h eq) (nil (present s))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1810 : Cut (present s) (2^490 ||| 2^803) 0 := propagate (add 849 (c803 s h eq) (add 628 (c1792 s h eq) (add 593 (c1797 s h eq) (add 1011 (c1806 s h eq) (add 1600 (c1804 s h eq) (add 1743 (c1809 s h eq) (add 1559 (c406 s h eq) (add 723 (c422 s h eq) (add 699 (c421 s h eq) (add 1745 (c328 s h eq) (add 489 (c317 s h eq) (add 629 (c309 s h eq) (add 1793 (c398 s h eq) (add 1607 (c392 s h eq) (add 1595 (c390 s h eq) (add 591 (c373 s h eq) (add 531 (c372 s h eq) (add 495 (c371 s h eq) (add 447 (c370 s h eq) (add 405 (c369 s h eq) (add 675 (c1796 s h eq) (add 509 (c989 s h eq) (add 1781 (c963 s h eq) (add 1751 (c962 s h eq) (add 1739 (c960 s h eq) (add 1661 (c959 s h eq) (add 1655 (c958 s h eq) (add 1649 (c957 s h eq) (add 1577 (c956 s h eq) (add 603 (c954 s h eq) (add 585 (c953 s h eq) (add 507 (c952 s h eq) (add 459 (c951 s h eq) (add 417 (c950 s h eq) (add 683 (c887 s h eq) (add 1601 (c875 s h eq) (add 689 (c424 s h eq) (add 1571 (c411 s h eq) (add 1613 (c335 s h eq) (add 491 (c177 s h eq) (add 701 (c178 s h eq) (add 725 (c179 s h eq) (add 513 (c199 s h eq) (add 1583 (c205 s h eq) (add 1643 (c260 s h eq) (add 681 (c416 s h eq) (add 677 (c1698 s h eq) (add 1667 (c1704 s h eq) (add 687 (c420 s h eq) (add 627 (c418 s h eq) (add 639 (c1155 s h eq) (add 0 (c1696 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1811 : Cut (present s) (2^803) 0 := propagate (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 1613 (c335 s h eq) (add 1571 (c411 s h eq) (add 689 (c424 s h eq) (add 508 (c466 s h eq) (add 849 (c803 s h eq) (add 1601 (c875 s h eq) (add 683 (c887 s h eq) (add 417 (c950 s h eq) (add 459 (c951 s h eq) (add 507 (c952 s h eq) (add 585 (c953 s h eq) (add 603 (c954 s h eq) (add 1577 (c956 s h eq) (add 1649 (c957 s h eq) (add 1655 (c958 s h eq) (add 1661 (c959 s h eq) (add 1739 (c960 s h eq) (add 1751 (c962 s h eq) (add 1781 (c963 s h eq) (add 509 (c989 s h eq) (add 688 (c1776 s h eq) (add 628 (c1792 s h eq) (add 675 (c1796 s h eq) (add 593 (c1797 s h eq) (add 1011 (c1806 s h eq) (add 1600 (c1804 s h eq) (add 405 (c369 s h eq) (add 447 (c370 s h eq) (add 495 (c371 s h eq) (add 531 (c372 s h eq) (add 591 (c373 s h eq) (add 1595 (c390 s h eq) (add 1607 (c392 s h eq) (add 1793 (c398 s h eq) (add 592 (c766 s h eq) (add 1743 (c1809 s h eq) (add 629 (c309 s h eq) (add 489 (c317 s h eq) (add 1745 (c328 s h eq) (add 699 (c421 s h eq) (add 723 (c422 s h eq) (add 1559 (c406 s h eq) (add 490 (c1810 s h eq) (add 676 (c1697 s h eq) (add 677 (c1139 s h eq) (add 725 (c1147 s h eq) (add 701 (c1186 s h eq) (add 627 (c1161 s h eq) (add 491 (c1698 s h eq) (add 513 (c498 s h eq) (add 1583 (c505 s h eq) (add 1643 (c507 s h eq) (add 681 (c600 s h eq) (add 687 (c1157 s h eq) (add 1667 (c1704 s h eq) (add 639 (c1696 s h eq) (add 0 (c1155 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1812 : Cut (present s) (2^676 ||| 2^689 ||| 2^1743) 0 := propagate (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 1013 (c1316 s h eq) (add 833 (c312 s h eq) (add 857 (c1141 s h eq) (add 851 (c1140 s h eq) (add 893 (c428 s h eq) (add 941 (c429 s h eq) (add 1037 (c430 s h eq) (add 0 (c1701 s h eq) (nil (present s)))))))))))) (by decide +kernel)
include s h eq in
private theorem c1813 : Cut (present s) (2^509 ||| 2^676 ||| 2^1743) (2^849) := propagate (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 1013 (c1316 s h eq) (add 1011 (c1159 s h eq) (add 1035 (c343 s h eq) (add 939 (c339 s h eq) (add 833 (c312 s h eq) (add 831 (c311 s h eq) (add 857 (c1141 s h eq) (add 851 (c1140 s h eq) (add 893 (c839 s h eq) (add 801 (c987 s h eq) (add 1037 (c992 s h eq) (add 941 (c1701 s h eq) (add 843 (c1528 s h eq) (add 0 (c1297 s h eq) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1814 : Cut (present s) (2^676 ||| 2^725 ||| 2^1743) (2^849) := propagate (add 627 (c1161 s h eq) (add 1011 (c1159 s h eq) (add 723 (c422 s h eq) (add 699 (c421 s h eq) (add 1035 (c343 s h eq) (add 939 (c339 s h eq) (add 603 (c321 s h eq) (add 591 (c320 s h eq) (add 531 (c319 s h eq) (add 495 (c318 s h eq) (add 489 (c317 s h eq) (add 459 (c316 s h eq) (add 447 (c315 s h eq) (add 417 (c314 s h eq) (add 405 (c313 s h eq) (add 831 (c311 s h eq) (add 675 (c1156 s h eq) (add 855 (c271 s h eq) (add 891 (c738 s h eq) (add 513 (c747 s h eq) (add 639 (c752 s h eq) (add 681 (c754 s h eq) (add 687 (c755 s h eq) (add 801 (c1227 s h eq) (add 507 (c1233 s h eq) (add 843 (c1699 s h eq) (add 585 (c1696 s h eq) (add 0 (c701 s h eq) (nil (present s)))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1815 : Cut (present s) (2^676 ||| 2^701 ||| 2^1743) 0 := propagate (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 1606 (c1752 s h eq) (add 627 (c1161 s h eq) (add 1013 (c1316 s h eq) (add 1011 (c1159 s h eq) (add 1744 (c1264 s h eq) (add 1750 (c899 s h eq) (add 723 (c422 s h eq) (add 699 (c421 s h eq) (add 1035 (c343 s h eq) (add 939 (c339 s h eq) (add 603 (c321 s h eq) (add 591 (c320 s h eq) (add 531 (c319 s h eq) (add 495 (c318 s h eq) (add 489 (c317 s h eq) (add 459 (c316 s h eq) (add 447 (c315 s h eq) (add 417 (c314 s h eq) (add 405 (c313 s h eq) (add 833 (c312 s h eq) (add 831 (c311 s h eq) (add 675 (c1156 s h eq) (add 1582 (c1142 s h eq) (add 857 (c1141 s h eq) (add 851 (c1140 s h eq) (add 1654 (c433 s h eq) (add 849 (c802 s h eq) (add 1037 (c1123 s h eq) (add 507 (c1127 s h eq) (add 513 (c1128 s h eq) (add 639 (c1132 s h eq) (add 681 (c1134 s h eq) (add 687 (c1135 s h eq) (add 1600 (c1186 s h eq) (add 1558 (c1185 s h eq) (add 893 (c1291 s h eq) (add 941 (c1701 s h eq) (add 585 (c1696 s h eq) (add 801 (c1621 s h eq) (add 843 (c1528 s h eq) (add 0 (c701 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1816 : Cut (present s) (2^491 ||| 2^1037) (2^1035 ||| 2^1011 ||| 2^939 ||| 2^855 ||| 2^849 ||| 2^831) := propagate (add 891 (c485 s h eq) (add 801 (c981 s h eq) (add 843 (c983 s h eq) (add 0 (c1699 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1817 : Cut (present s) (2^676 ||| 2^1743) (2^849) := propagate (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 701 (c1815 s h eq) (add 689 (c1812 s h eq) (add 1012 (c1265 s h eq) (add 1013 (c1316 s h eq) (add 1011 (c1159 s h eq) (add 988 (c348 s h eq) (add 976 (c347 s h eq) (add 1035 (c343 s h eq) (add 939 (c339 s h eq) (add 832 (c323 s h eq) (add 833 (c312 s h eq) (add 831 (c311 s h eq) (add 683 (c310 s h eq) (add 629 (c309 s h eq) (add 593 (c308 s h eq) (add 826 (c1146 s h eq) (add 808 (c1145 s h eq) (add 790 (c1144 s h eq) (add 857 (c1141 s h eq) (add 851 (c1140 s h eq) (add 677 (c1139 s h eq) (add 509 (c1813 s h eq) (add 725 (c1814 s h eq) (add 491 (c1698 s h eq) (add 893 (c489 s h eq) (add 874 (c503 s h eq) (add 892 (c504 s h eq) (add 916 (c534 s h eq) (add 1060 (c540 s h eq) (add 855 (c1148 s h eq) (add 856 (c1149 s h eq) (add 1037 (c1816 s h eq) (add 941 (c1701 s h eq) (add 801 (c573 s h eq) (add 802 (c580 s h eq) (add 850 (c583 s h eq) (add 898 (c587 s h eq) (add 940 (c589 s h eq) (add 1024 (c591 s h eq) (add 1036 (c592 s h eq) (add 843 (c1528 s h eq) (add 844 (c1700 s h eq) (add 0 (c617 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1818 : Cut (present s) (2^676 ||| 2^1743) 0 := propagate (add 857 (c1141 s h eq) (add 851 (c1140 s h eq) (add 833 (c312 s h eq) (add 849 (c1817 s h eq) (add 941 (c576 s h eq) (add 0 (c1757 s h eq) (nil (present s)))))))) (by decide +kernel)
include s h eq in
private theorem c1819 : Cut (present s) (2^676 ||| 2^843 ||| 2^1037) 0 := propagate (add 1606 (c1752 s h eq) (add 1060 (c1076 s h eq) (add 1036 (c1075 s h eq) (add 1024 (c1074 s h eq) (add 1012 (c1073 s h eq) (add 988 (c1072 s h eq) (add 976 (c1071 s h eq) (add 940 (c1070 s h eq) (add 916 (c1069 s h eq) (add 898 (c1068 s h eq) (add 856 (c1067 s h eq) (add 850 (c1066 s h eq) (add 832 (c1064 s h eq) (add 802 (c1063 s h eq) (add 826 (c1146 s h eq) (add 808 (c1145 s h eq) (add 790 (c1144 s h eq) (add 1582 (c1142 s h eq) (add 844 (c617 s h eq) (add 1558 (c800 s h eq) (add 1654 (c1322 s h eq) (add 892 (c1319 s h eq) (add 874 (c1700 s h eq) (add 1600 (c379 s h eq) (add 1570 (c854 s h eq) (add 1642 (c1321 s h eq) (add 1744 (c1323 s h eq) (add 1750 (c1324 s h eq) (add 0 (c1703 s h eq) (nil (present s))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1820 : Cut (present s) (2^676 ||| 2^1037) (2^849) := propagate (add 826 (c1146 s h eq) (add 808 (c1145 s h eq) (add 790 (c1144 s h eq) (add 855 (c278 s h eq) (add 801 (c981 s h eq) (add 831 (c982 s h eq) (add 939 (c984 s h eq) (add 1011 (c985 s h eq) (add 1035 (c986 s h eq) (add 802 (c1063 s h eq) (add 832 (c1064 s h eq) (add 850 (c1066 s h eq) (add 856 (c1067 s h eq) (add 898 (c1068 s h eq) (add 916 (c1069 s h eq) (add 940 (c1070 s h eq) (add 976 (c1071 s h eq) (add 988 (c1072 s h eq) (add 1012 (c1073 s h eq) (add 1024 (c1074 s h eq) (add 1036 (c1075 s h eq) (add 1060 (c1076 s h eq) (add 843 (c1819 s h eq) (add 891 (c1699 s h eq) (add 874 (c1106 s h eq) (add 892 (c1107 s h eq) (add 844 (c1325 s h eq) (add 0 (c1700 s h eq) (nil (present s)))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1821 : Cut (present s) (2^676 ||| 2^893 ||| 2^1558) 0 := propagate (add 677 (c1139 s h eq) (add 509 (c839 s h eq) (add 683 (c841 s h eq) (add 689 (c428 s h eq) (add 701 (c1291 s h eq) (add 725 (c741 s h eq) (add 491 (c489 s h eq) (add 629 (c678 s h eq) (add 593 (c1698 s h eq) (add 1653 (c1044 s h eq) (add 1599 (c242 s h eq) (add 1641 (c1293 s h eq) (add 1605 (c1292 s h eq) (add 1749 (c1116 s h eq) (add 1569 (c784 s h eq) (add 1743 (c1818 s h eq) (add 1557 (c198 s h eq) (add 1581 (c1162 s h eq) (add 0 (c1702 s h eq) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1822 : Cut (present s) (2^676 ||| 2^893) 0 := propagate (add 1606 (c1752 s h eq) (add 1743 (c1818 s h eq) (add 1582 (c1142 s h eq) (add 677 (c1139 s h eq) (add 689 (c428 s h eq) (add 491 (c489 s h eq) (add 629 (c678 s h eq) (add 725 (c741 s h eq) (add 1569 (c784 s h eq) (add 509 (c839 s h eq) (add 683 (c841 s h eq) (add 1570 (c844 s h eq) (add 1749 (c1116 s h eq) (add 701 (c1291 s h eq) (add 1605 (c1292 s h eq) (add 1642 (c1294 s h eq) (add 1641 (c1293 s h eq) (add 593 (c1698 s h eq) (add 1599 (c242 s h eq) (add 1600 (c361 s h eq) (add 1654 (c431 s h eq) (add 1744 (c631 s h eq) (add 1653 (c1044 s h eq) (add 1558 (c1821 s h eq) (add 1750 (c1703 s h eq) (add 1581 (c1500 s h eq) (add 1557 (c1117 s h eq) (add 0 (c1702 s h eq) (nil (present s)))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1823 : Cut (present s) (2^1013 ||| 2^1654) (2^1743 ||| 2^1641 ||| 2^1569) := propagate (add 1011 (c595 s h eq) (add 1749 (c1510 s h eq) (add 1581 (c1535 s h eq) (add 1653 (c725 s h eq) (add 1599 (c268 s h eq) (add 1605 (c438 s h eq) (add 1557 (c731 s h eq) (add 0 (c1702 s h eq) (nil (present s)))))))))) (by decide +kernel)
include s h eq in
private theorem c1824 : Cut (present s) (2^676 ||| 2^1013) 0 := propagate (add 1606 (c1752 s h eq) (add 1743 (c1818 s h eq) (add 1582 (c1142 s h eq) (add 677 (c1139 s h eq) (add 1599 (c268 s h eq) (add 509 (c354 s h eq) (add 593 (c355 s h eq) (add 629 (c356 s h eq) (add 683 (c358 s h eq) (add 689 (c359 s h eq) (add 701 (c360 s h eq) (add 1600 (c366 s h eq) (add 1011 (c595 s h eq) (add 1653 (c725 s h eq) (add 1581 (c1535 s h eq) (add 725 (c1314 s h eq) (add 1744 (c1317 s h eq) (add 491 (c1698 s h eq) (add 1749 (c1510 s h eq) (add 1569 (c491 s h eq) (add 1641 (c511 s h eq) (add 1750 (c513 s h eq) (add 1654 (c1823 s h eq) (add 1558 (c1712 s h eq) (add 1557 (c198 s h eq) (add 1605 (c1199 s h eq) (add 0 (c1702 s h eq) (nil (present s))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1825 : Cut (present s) (2^676 ||| 2^1037) 0 := propagate (add 849 (c807 s h eq) (add 0 (c1820 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1826 : Cut (present s) (2^1653) 0 := propagate (add 1011 (c561 s h eq) (add 0 (c1509 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1827 : Cut (present s) (2^1641) (2^725 ||| 2^701 ||| 2^689 ||| 2^683 ||| 2^677 ||| 2^629 ||| 2^593) := propagate (add 491 (c511 s h eq) (add 509 (c816 s h eq) (add 0 (c1698 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c1828 : Cut (present s) (2^676 ||| 2^833 ||| 2^1558) (2^849) := propagate (add 1653 (c1826 s h eq) (add 701 (c1198 s h eq) (add 683 (c888 s h eq) (add 629 (c675 s h eq) (add 1749 (c527 s h eq) (add 627 (c518 s h eq) (add 531 (c517 s h eq) (add 495 (c516 s h eq) (add 459 (c515 s h eq) (add 447 (c514 s h eq) (add 1035 (c510 s h eq) (add 689 (c425 s h eq) (add 1599 (c249 s h eq) (add 1581 (c214 s h eq) (add 1743 (c1818 s h eq) (add 675 (c1156 s h eq) (add 677 (c1139 s h eq) (add 1557 (c198 s h eq) (add 1605 (c1199 s h eq) (add 593 (c644 s h eq) (add 725 (c1231 s h eq) (add 1641 (c1827 s h eq) (add 1569 (c1702 s h eq) (add 491 (c491 s h eq) (add 405 (c729 s h eq) (add 417 (c785 s h eq) (add 489 (c787 s h eq) (add 603 (c1222 s h eq) (add 699 (c1224 s h eq) (add 509 (c1698 s h eq) (add 507 (c1203 s h eq) (add 513 (c1204 s h eq) (add 585 (c1205 s h eq) (add 843 (c799 s h eq) (add 723 (c1212 s h eq) (add 1011 (c1460 s h eq) (add 681 (c707 s h eq) (add 687 (c708 s h eq) (add 591 (c1210 s h eq) (add 639 (c1213 s h eq) (add 0 (c1696 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1829 : Cut (present s) (2^676 ||| 2^833 ||| 2^1569) (2^849) := propagate (add 1606 (c1752 s h eq) (add 1558 (c1828 s h eq) (add 701 (c1198 s h eq) (add 683 (c888 s h eq) (add 629 (c675 s h eq) (add 1781 (c652 s h eq) (add 1751 (c651 s h eq) (add 1739 (c649 s h eq) (add 1661 (c524 s h eq) (add 1655 (c523 s h eq) (add 1649 (c522 s h eq) (add 1601 (c521 s h eq) (add 1595 (c520 s h eq) (add 627 (c518 s h eq) (add 531 (c517 s h eq) (add 495 (c516 s h eq) (add 459 (c515 s h eq) (add 447 (c514 s h eq) (add 1744 (c512 s h eq) (add 1035 (c510 s h eq) (add 689 (c425 s h eq) (add 1571 (c412 s h eq) (add 1600 (c364 s h eq) (add 1613 (c336 s h eq) (add 675 (c1156 s h eq) (add 1582 (c1142 s h eq) (add 677 (c1139 s h eq) (add 1654 (c435 s h eq) (add 491 (c491 s h eq) (add 1570 (c660 s h eq) (add 1750 (c662 s h eq) (add 405 (c729 s h eq) (add 417 (c785 s h eq) (add 489 (c787 s h eq) (add 1577 (c792 s h eq) (add 1583 (c793 s h eq) (add 1667 (c794 s h eq) (add 603 (c1222 s h eq) (add 699 (c1224 s h eq) (add 725 (c1230 s h eq) (add 1642 (c1703 s h eq) (add 509 (c996 s h eq) (add 593 (c1698 s h eq) (add 1011 (c350 s h eq) (add 591 (c636 s h eq) (add 639 (c638 s h eq) (add 1607 (c646 s h eq) (add 1643 (c647 s h eq) (add 1745 (c650 s h eq) (add 687 (c1040 s h eq) (add 723 (c1042 s h eq) (add 585 (c1295 s h eq) (add 681 (c1223 s h eq) (add 1559 (c645 s h eq) (add 843 (c1460 s h eq) (add 1793 (c1704 s h eq) (add 507 (c1219 s h eq) (add 513 (c1220 s h eq) (add 0 (c1696 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1830 : Cut (present s) (2^593 ||| 2^676 ||| 2^833) (2^1569 ||| 2^1557) := propagate (add 1653 (c1826 s h eq) (add 1781 (c652 s h eq) (add 1751 (c651 s h eq) (add 1739 (c649 s h eq) (add 1749 (c527 s h eq) (add 1661 (c524 s h eq) (add 1655 (c523 s h eq) (add 1649 (c522 s h eq) (add 1601 (c521 s h eq) (add 1595 (c520 s h eq) (add 627 (c518 s h eq) (add 531 (c517 s h eq) (add 495 (c516 s h eq) (add 459 (c515 s h eq) (add 447 (c514 s h eq) (add 1571 (c412 s h eq) (add 1613 (c336 s h eq) (add 1599 (c249 s h eq) (add 1581 (c214 s h eq) (add 1743 (c1818 s h eq) (add 675 (c1156 s h eq) (add 405 (c632 s h eq) (add 591 (c636 s h eq) (add 603 (c637 s h eq) (add 639 (c638 s h eq) (add 1577 (c640 s h eq) (add 1583 (c641 s h eq) (add 1607 (c646 s h eq) (add 1643 (c647 s h eq) (add 1745 (c650 s h eq) (add 687 (c1040 s h eq) (add 723 (c1042 s h eq) (add 585 (c1295 s h eq) (add 681 (c1223 s h eq) (add 699 (c1296 s h eq) (add 1559 (c645 s h eq) (add 1667 (c648 s h eq) (add 1793 (c1704 s h eq) (add 1605 (c307 s h eq) (add 513 (c1220 s h eq) (add 1641 (c1702 s h eq) (add 417 (c819 s h eq) (add 489 (c821 s h eq) (add 507 (c1226 s h eq) (add 0 (c1696 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1831 : Cut (present s) (2^676) (2^1749 ||| 2^1599 ||| 2^1581 ||| 2^1569 ||| 2^1557 ||| 2^725 ||| 2^701 ||| 2^689 ||| 2^683 ||| 2^629 ||| 2^593 ||| 2^491) := propagate (add 1653 (c1826 s h eq) (add 1743 (c1818 s h eq) (add 677 (c1139 s h eq) (add 509 (c1698 s h eq) (add 1641 (c1827 s h eq) (add 1605 (c1209 s h eq) (add 0 (c1702 s h eq) (nil (present s))))))))) (by decide +kernel)
include s h eq in
private theorem c1832 : Cut (present s) (2^417) (2^1749 ||| 2^1743 ||| 2^1599 ||| 2^1581 ||| 2^1569 ||| 2^1557) := propagate (add 1653 (c1826 s h eq) (add 1605 (c288 s h eq) (add 1641 (c819 s h eq) (add 0 (c1702 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1833 : Cut (present s) (2^676 ||| 2^725 ||| 2^833) (2^849 ||| 2^417) := propagate (add 627 (c518 s h eq) (add 531 (c517 s h eq) (add 495 (c516 s h eq) (add 459 (c515 s h eq) (add 447 (c514 s h eq) (add 1035 (c510 s h eq) (add 939 (c509 s h eq) (add 831 (c508 s h eq) (add 855 (c272 s h eq) (add 675 (c1156 s h eq) (add 891 (c738 s h eq) (add 639 (c752 s h eq) (add 681 (c754 s h eq) (add 801 (c1227 s h eq) (add 1011 (c1228 s h eq) (add 687 (c755 s h eq) (add 699 (c756 s h eq) (add 843 (c1699 s h eq) (add 723 (c757 s h eq) (add 507 (c1233 s h eq) (add 489 (c746 s h eq) (add 405 (c698 s h eq) (add 603 (c750 s h eq) (add 585 (c701 s h eq) (add 591 (c749 s h eq) (add 513 (c1696 s h eq) (add 0 (c747 s h eq) (nil (present s))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1834 : Cut (present s) (2^676 ||| 2^833) (2^1557 ||| 2^849) := propagate (add 1653 (c1826 s h eq) (add 1606 (c1752 s h eq) (add 1569 (c1829 s h eq) (add 1558 (c1828 s h eq) (add 701 (c1198 s h eq) (add 683 (c888 s h eq) (add 629 (c675 s h eq) (add 1749 (c527 s h eq) (add 1744 (c512 s h eq) (add 689 (c425 s h eq) (add 1600 (c364 s h eq) (add 1599 (c249 s h eq) (add 1581 (c214 s h eq) (add 1743 (c1818 s h eq) (add 1582 (c1142 s h eq) (add 677 (c1139 s h eq) (add 593 (c1830 s h eq) (add 417 (c1832 s h eq) (add 725 (c1833 s h eq) (add 1641 (c1827 s h eq) (add 491 (c1831 s h eq) (add 1605 (c1702 s h eq) (add 1570 (c492 s h eq) (add 1642 (c494 s h eq) (add 1750 (c513 s h eq) (add 1654 (c438 s h eq) (add 0 (c1703 s h eq) (nil (present s))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1835 : Cut (present s) (2^491 ||| 2^1557) (2^1744 ||| 2^1600 ||| 2^1582 ||| 2^1558) := propagate (add 1606 (c1752 s h eq) (add 1570 (c492 s h eq) (add 1642 (c494 s h eq) (add 1750 (c513 s h eq) (add 1654 (c530 s h eq) (add 0 (c1703 s h eq) (nil (present s)))))))) (by decide +kernel)
include s h eq in
private theorem c1836 : Cut (present s) (2^676 ||| 2^833 ||| 2^1570) (2^849 ||| 2^417) := propagate (add 677 (c1139 s h eq) (add 1557 (c1834 s h eq) (add 725 (c1229 s h eq) (add 683 (c888 s h eq) (add 689 (c425 s h eq) (add 701 (c1198 s h eq) (add 593 (c643 s h eq) (add 629 (c675 s h eq) (add 1582 (c1142 s h eq) (add 1600 (c364 s h eq) (add 1744 (c512 s h eq) (add 1558 (c1828 s h eq) (add 491 (c1835 s h eq) (add 509 (c1698 s h eq) (add 489 (c1202 s h eq) (add 723 (c1212 s h eq) (add 699 (c1211 s h eq) (add 585 (c1205 s h eq) (add 513 (c1204 s h eq) (add 507 (c1203 s h eq) (add 801 (c987 s h eq) (add 603 (c388 s h eq) (add 405 (c385 s h eq) (add 627 (c518 s h eq) (add 531 (c517 s h eq) (add 495 (c516 s h eq) (add 459 (c515 s h eq) (add 447 (c514 s h eq) (add 1035 (c510 s h eq) (add 939 (c509 s h eq) (add 831 (c508 s h eq) (add 675 (c1156 s h eq) (add 843 (c867 s h eq) (add 1011 (c1524 s h eq) (add 681 (c707 s h eq) (add 687 (c708 s h eq) (add 591 (c1210 s h eq) (add 639 (c1214 s h eq) (add 0 (c1696 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1837 : Cut (present s) (2^1557 ||| 2^1654) (2^1035 ||| 2^939 ||| 2^891 ||| 2^855 ||| 2^849 ||| 2^831 ||| 2^801) := propagate (add 1011 (c713 s h eq) (add 843 (c703 s h eq) (add 0 (c1699 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c1838 : Cut (present s) (2^676 ||| 2^833) (2^849 ||| 2^417) := propagate (add 1606 (c1752 s h eq) (add 855 (c272 s h eq) (add 831 (c508 s h eq) (add 939 (c509 s h eq) (add 1035 (c510 s h eq) (add 1557 (c1834 s h eq) (add 677 (c1139 s h eq) (add 725 (c1229 s h eq) (add 683 (c888 s h eq) (add 689 (c425 s h eq) (add 701 (c1198 s h eq) (add 593 (c643 s h eq) (add 629 (c675 s h eq) (add 1582 (c1142 s h eq) (add 1600 (c364 s h eq) (add 1744 (c512 s h eq) (add 1558 (c1828 s h eq) (add 491 (c1835 s h eq) (add 509 (c1698 s h eq) (add 891 (c835 s h eq) (add 801 (c987 s h eq) (add 1654 (c1837 s h eq) (add 489 (c1202 s h eq) (add 723 (c1212 s h eq) (add 699 (c1211 s h eq) (add 585 (c1205 s h eq) (add 513 (c1204 s h eq) (add 507 (c1203 s h eq) (add 1642 (c996 s h eq) (add 603 (c388 s h eq) (add 405 (c385 s h eq) (add 627 (c518 s h eq) (add 531 (c517 s h eq) (add 495 (c516 s h eq) (add 459 (c515 s h eq) (add 447 (c514 s h eq) (add 675 (c1156 s h eq) (add 1570 (c1836 s h eq) (add 1750 (c1703 s h eq) (add 843 (c1083 s h eq) (add 639 (c1215 s h eq) (add 1011 (c1699 s h eq) (add 681 (c707 s h eq) (add 687 (c708 s h eq) (add 591 (c1210 s h eq) (add 0 (c1696 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1839 : Cut (present s) (2^676 ||| 2^833) (2^849) := propagate (add 1582 (c1142 s h eq) (add 677 (c1139 s h eq) (add 1600 (c364 s h eq) (add 689 (c425 s h eq) (add 1744 (c512 s h eq) (add 629 (c675 s h eq) (add 683 (c888 s h eq) (add 701 (c1198 s h eq) (add 1558 (c1828 s h eq) (add 1557 (c1834 s h eq) (add 593 (c643 s h eq) (add 725 (c1229 s h eq) (add 491 (c1835 s h eq) (add 509 (c1698 s h eq) (add 417 (c1838 s h eq) (add 0 (c1201 s h eq) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1840 : Cut (present s) (2^676 ||| 2^941 ||| 2^1011) 0 := propagate (add 1060 (c593 s h eq) (add 1036 (c592 s h eq) (add 1024 (c591 s h eq) (add 988 (c590 s h eq) (add 940 (c589 s h eq) (add 916 (c588 s h eq) (add 898 (c587 s h eq) (add 892 (c586 s h eq) (add 874 (c585 s h eq) (add 856 (c584 s h eq) (add 850 (c583 s h eq) (add 832 (c581 s h eq) (add 802 (c580 s h eq) (add 826 (c1146 s h eq) (add 808 (c1145 s h eq) (add 790 (c1144 s h eq) (add 976 (c1309 s h eq) (add 1012 (c1311 s h eq) (add 844 (c1308 s h eq) (add 0 (c1700 s h eq) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1841 : Cut (present s) (2^676) (2^849) := propagate (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 1606 (c1752 s h eq) (add 1037 (c1825 s h eq) (add 1013 (c1824 s h eq) (add 893 (c1822 s h eq) (add 826 (c1146 s h eq) (add 808 (c1145 s h eq) (add 790 (c1144 s h eq) (add 1582 (c1142 s h eq) (add 857 (c1141 s h eq) (add 851 (c1140 s h eq) (add 833 (c1839 s h eq) (add 941 (c1701 s h eq) (add 855 (c276 s h eq) (add 801 (c573 s h eq) (add 831 (c574 s h eq) (add 891 (c577 s h eq) (add 939 (c578 s h eq) (add 1035 (c579 s h eq) (add 802 (c580 s h eq) (add 832 (c581 s h eq) (add 850 (c583 s h eq) (add 856 (c584 s h eq) (add 874 (c585 s h eq) (add 892 (c586 s h eq) (add 898 (c587 s h eq) (add 916 (c588 s h eq) (add 940 (c589 s h eq) (add 988 (c590 s h eq) (add 1024 (c591 s h eq) (add 1036 (c592 s h eq) (add 1060 (c593 s h eq) (add 1011 (c1840 s h eq) (add 843 (c1699 s h eq) (add 844 (c617 s h eq) (add 1750 (c1307 s h eq) (add 1012 (c1300 s h eq) (add 976 (c1700 s h eq) (add 1570 (c1302 s h eq) (add 1642 (c1304 s h eq) (add 1654 (c1305 s h eq) (add 1744 (c1306 s h eq) (add 1600 (c1303 s h eq) (add 1558 (c1703 s h eq) (add 0 (c267 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1842 : Cut (present s) (2^676) (2^725) := propagate (add 1653 (c1826 s h eq) (add 1606 (c1752 s h eq) (add 849 (c1841 s h eq) (add 941 (c576 s h eq) (add 851 (c1140 s h eq) (add 857 (c1141 s h eq) (add 833 (c1757 s h eq) (add 683 (c888 s h eq) (add 629 (c675 s h eq) (add 1744 (c512 s h eq) (add 1581 (c214 s h eq) (add 509 (c1200 s h eq) (add 593 (c1216 s h eq) (add 1749 (c980 s h eq) (add 701 (c802 s h eq) (add 1654 (c528 s h eq) (add 689 (c423 s h eq) (add 1600 (c363 s h eq) (add 1605 (c283 s h eq) (add 1599 (c245 s h eq) (add 1743 (c1818 s h eq) (add 1582 (c1142 s h eq) (add 677 (c1139 s h eq) (add 1641 (c1827 s h eq) (add 491 (c1698 s h eq) (add 1569 (c491 s h eq) (add 1570 (c492 s h eq) (add 1642 (c494 s h eq) (add 1750 (c513 s h eq) (add 1557 (c1702 s h eq) (add 1558 (c1703 s h eq) (add 0 (c198 s h eq) (nil (present s)))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1843 : Cut (present s) (2^676) 0 := propagate (add 851 (c1140 s h eq) (add 857 (c1141 s h eq) (add 790 (c1144 s h eq) (add 808 (c1145 s h eq) (add 826 (c1146 s h eq) (add 849 (c1841 s h eq) (add 898 (c545 s h eq) (add 941 (c576 s h eq) (add 802 (c1012 s h eq) (add 1024 (c1015 s h eq) (add 850 (c1237 s h eq) (add 856 (c1238 s h eq) (add 874 (c1239 s h eq) (add 892 (c1240 s h eq) (add 940 (c1242 s h eq) (add 1012 (c1245 s h eq) (add 1036 (c1246 s h eq) (add 844 (c1236 s h eq) (add 833 (c1757 s h eq) (add 832 (c519 s h eq) (add 976 (c1243 s h eq) (add 725 (c1842 s h eq) (add 916 (c1241 s h eq) (add 988 (c1244 s h eq) (add 1060 (c1700 s h eq) (add 0 (c1247 s h eq) (nil (present s)))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1844 : Cut (present s) (2^725 ||| 2^1570) 0 := propagate (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 585 (c1285 s h eq) (add 417 (c848 s h eq) (add 405 (c847 s h eq) (add 490 (c184 s h eq) (add 447 (c744 s h eq) (add 459 (c745 s h eq) (add 531 (c748 s h eq) (add 627 (c751 s h eq) (add 681 (c754 s h eq) (add 687 (c755 s h eq) (add 592 (c762 s h eq) (add 628 (c921 s h eq) (add 688 (c1377 s h eq) (add 508 (c1697 s h eq) (add 495 (c473 s h eq) (add 507 (c474 s h eq) (add 0 (c1722 s h eq) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1845 : Cut (present s) (2^508 ||| 2^1570 ||| 2^1599) (2^801) := propagate (add 843 (c702 s h eq) (add 1035 (c486 s h eq) (add 939 (c737 s h eq) (add 831 (c244 s h eq) (add 849 (c245 s h eq) (add 1011 (c247 s h eq) (add 0 (c1524 s h eq) (nil (present s))))))))) (by decide +kernel)
include s h eq in
private theorem c1846 : Cut (present s) (2^508 ||| 2^1570) (2^1581 ||| 2^1557 ||| 2^801 ||| 2^701 ||| 2^629 ||| 2^593 ||| 2^509 ||| 2^491) := propagate (add 1653 (c1826 s h eq) (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 725 (c1844 s h eq) (add 1749 (c846 s h eq) (add 893 (c844 s h eq) (add 857 (c843 s h eq) (add 939 (c737 s h eq) (add 891 (c736 s h eq) (add 855 (c735 s h eq) (add 1569 (c660 s h eq) (add 683 (c461 s h eq) (add 689 (c462 s h eq) (add 851 (c467 s h eq) (add 1035 (c486 s h eq) (add 1037 (c490 s h eq) (add 1641 (c654 s h eq) (add 843 (c702 s h eq) (add 677 (c1698 s h eq) (add 1605 (c697 s h eq) (add 1599 (c1845 s h eq) (add 1743 (c1702 s h eq) (add 831 (c311 s h eq) (add 833 (c312 s h eq) (add 1011 (c352 s h eq) (add 1013 (c357 s h eq) (add 941 (c1701 s h eq) (add 849 (c1699 s h eq) (add 0 (c576 s h eq) (nil (present s))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1847 : Cut (present s) (2^688 ||| 2^1570) (2^701 ||| 2^629 ||| 2^593 ||| 2^509 ||| 2^491) := propagate (add 725 (c1844 s h eq) (add 683 (c1374 s h eq) (add 689 (c1375 s h eq) (add 677 (c1400 s h eq) (add 0 (c1698 s h eq) (nil (present s))))))) (by decide +kernel)
include s h eq in
private theorem c1848 : Cut (present s) (2^628 ||| 2^1570) (2^701 ||| 2^629 ||| 2^593 ||| 2^509 ||| 2^491) := propagate (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 725 (c1844 s h eq) (add 893 (c844 s h eq) (add 857 (c843 s h eq) (add 683 (c919 s h eq) (add 689 (c920 s h eq) (add 833 (c923 s h eq) (add 941 (c925 s h eq) (add 1013 (c926 s h eq) (add 1037 (c1445 s h eq) (add 677 (c1698 s h eq) (add 851 (c1701 s h eq) (add 0 (c689 s h eq) (nil (present s)))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1849 : Cut (present s) (2^592 ||| 2^677 ||| 2^1570) (2^1581 ||| 2^1557 ||| 2^687 ||| 2^681 ||| 2^627 ||| 2^531 ||| 2^507 ||| 2^495 ||| 2^459 ||| 2^447) := propagate (add 1653 (c1826 s h eq) (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 639 (c879 s h eq) (add 1781 (c797 s h eq) (add 1745 (c795 s h eq) (add 1011 (c781 s h eq) (add 1607 (c780 s h eq) (add 1743 (c777 s h eq) (add 1013 (c776 s h eq) (add 1599 (c764 s h eq) (add 851 (c763 s h eq) (add 603 (c1286 s h eq) (add 585 (c1285 s h eq) (add 1739 (c866 s h eq) (add 1667 (c865 s h eq) (add 1661 (c864 s h eq) (add 1655 (c863 s h eq) (add 1649 (c862 s h eq) (add 1613 (c861 s h eq) (add 1583 (c857 s h eq) (add 1577 (c856 s h eq) (add 1571 (c855 s h eq) (add 489 (c849 s h eq) (add 417 (c848 s h eq) (add 405 (c847 s h eq) (add 1749 (c846 s h eq) (add 893 (c844 s h eq) (add 857 (c843 s h eq) (add 939 (c737 s h eq) (add 855 (c735 s h eq) (add 1569 (c660 s h eq) (add 675 (c419 s h eq) (add 1595 (c695 s h eq) (add 1605 (c869 s h eq) (add 849 (c801 s h eq) (add 1641 (c1702 s h eq) (add 591 (c606 s h eq) (add 1643 (c826 s h eq) (add 1035 (c834 s h eq) (add 699 (c884 s h eq) (add 723 (c885 s h eq) (add 1559 (c871 s h eq) (add 1751 (c872 s h eq) (add 513 (c1696 s h eq) (add 1793 (c878 s h eq) (add 1601 (c1704 s h eq) (add 833 (c521 s h eq) (add 831 (c873 s h eq) (add 1037 (c877 s h eq) (add 941 (c1701 s h eq) (add 843 (c1613 s h eq) (add 0 (c876 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1850 : Cut (present s) (2^592 ||| 2^683 ||| 2^1570) 0 := propagate (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 1013 (c776 s h eq) (add 851 (c763 s h eq) (add 893 (c844 s h eq) (add 857 (c843 s h eq) (add 833 (c888 s h eq) (add 941 (c891 s h eq) (add 1037 (c892 s h eq) (add 0 (c1701 s h eq) (nil (present s)))))))))))) (by decide +kernel)
include s h eq in
private theorem c1851 : Cut (present s) (2^1570) (2^1581 ||| 2^1557 ||| 2^801 ||| 2^701 ||| 2^629 ||| 2^593 ||| 2^509 ||| 2^491) := propagate (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 1653 (c1826 s h eq) (add 725 (c1844 s h eq) (add 1749 (c846 s h eq) (add 1569 (c660 s h eq) (add 490 (c184 s h eq) (add 508 (c1846 s h eq) (add 688 (c1847 s h eq) (add 628 (c1848 s h eq) (add 592 (c1697 s h eq) (add 689 (c760 s h eq) (add 1599 (c764 s h eq) (add 1743 (c777 s h eq) (add 683 (c1850 s h eq) (add 447 (c771 s h eq) (add 677 (c1698 s h eq) (add 681 (c882 s h eq) (add 687 (c883 s h eq) (add 1605 (c869 s h eq) (add 1641 (c1702 s h eq) (add 459 (c820 s h eq) (add 507 (c880 s h eq) (add 627 (c881 s h eq) (add 495 (c778 s h eq) (add 531 (c1849 s h eq) (add 0 (c822 s h eq) (nil (present s))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1852 : Cut (present s) (2^629 ||| 2^1570) (2^1600 ||| 2^801) := propagate (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 682 (c1769 s h eq) (add 676 (c1843 s h eq) (add 893 (c844 s h eq) (add 857 (c843 s h eq) (add 939 (c737 s h eq) (add 1011 (c351 s h eq) (add 1013 (c356 s h eq) (add 831 (c673 s h eq) (add 833 (c675 s h eq) (add 851 (c676 s h eq) (add 941 (c679 s h eq) (add 628 (c918 s h eq) (add 688 (c1373 s h eq) (add 1037 (c1701 s h eq) (add 849 (c1757 s h eq) (add 508 (c490 s h eq) (add 1035 (c986 s h eq) (add 843 (c1762 s h eq) (add 0 (c1318 s h eq) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1853 : Cut (present s) (2^701 ||| 2^1570) 0 := propagate (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 893 (c844 s h eq) (add 857 (c843 s h eq) (add 490 (c184 s h eq) (add 1013 (c360 s h eq) (add 508 (c463 s h eq) (add 592 (c761 s h eq) (add 851 (c1121 s h eq) (add 1037 (c1123 s h eq) (add 688 (c1376 s h eq) (add 628 (c1697 s h eq) (add 833 (c923 s h eq) (add 941 (c925 s h eq) (add 0 (c1701 s h eq) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1854 : Cut (present s) (2^593 ||| 2^628 ||| 2^1570) 0 := propagate (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 851 (c628 s h eq) (add 1013 (c355 s h eq) (add 893 (c844 s h eq) (add 857 (c843 s h eq) (add 833 (c923 s h eq) (add 941 (c925 s h eq) (add 1037 (c1445 s h eq) (add 0 (c1701 s h eq) (nil (present s)))))))))))) (by decide +kernel)
include s h eq in
private theorem c1855 : Cut (present s) (2^1570) (2^1581 ||| 2^1557 ||| 2^801 ||| 2^629 ||| 2^509 ||| 2^491) := propagate (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 1653 (c1826 s h eq) (add 701 (c1853 s h eq) (add 1739 (c866 s h eq) (add 1667 (c865 s h eq) (add 1661 (c864 s h eq) (add 1655 (c863 s h eq) (add 1649 (c862 s h eq) (add 1613 (c861 s h eq) (add 1583 (c857 s h eq) (add 1577 (c856 s h eq) (add 1571 (c855 s h eq) (add 1749 (c846 s h eq) (add 1569 (c660 s h eq) (add 490 (c184 s h eq) (add 593 (c1851 s h eq) (add 1781 (c240 s h eq) (add 1599 (c242 s h eq) (add 1743 (c308 s h eq) (add 1595 (c642 s h eq) (add 1607 (c646 s h eq) (add 1643 (c647 s h eq) (add 1745 (c650 s h eq) (add 592 (c759 s h eq) (add 688 (c1372 s h eq) (add 628 (c1854 s h eq) (add 508 (c1697 s h eq) (add 1641 (c654 s h eq) (add 1605 (c1702 s h eq) (add 1601 (c299 s h eq) (add 1751 (c305 s h eq) (add 1793 (c307 s h eq) (add 1559 (c870 s h eq) (add 0 (c1704 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1856 : Cut (present s) (2^593 ||| 2^1557 ||| 2^1570) (2^801 ||| 2^628) := propagate (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 1035 (c383 s h eq) (add 893 (c844 s h eq) (add 857 (c843 s h eq) (add 939 (c737 s h eq) (add 891 (c736 s h eq) (add 490 (c184 s h eq) (add 1011 (c350 s h eq) (add 1013 (c355 s h eq) (add 851 (c628 s h eq) (add 592 (c759 s h eq) (add 688 (c1372 s h eq) (add 833 (c643 s h eq) (add 831 (c1277 s h eq) (add 1037 (c1439 s h eq) (add 508 (c1697 s h eq) (add 941 (c1701 s h eq) (add 843 (c702 s h eq) (add 849 (c576 s h eq) (add 0 (c1528 s h eq) (nil (present s))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1857 : Cut (present s) (2^508 ||| 2^941 ||| 2^1570) (2^988) := propagate (add 1012 (c538 s h eq) (add 916 (c484 s h eq) (add 892 (c483 s h eq) (add 856 (c481 s h eq) (add 850 (c480 s h eq) (add 808 (c478 s h eq) (add 976 (c1302 s h eq) (add 874 (c854 s h eq) (add 832 (c853 s h eq) (add 826 (c852 s h eq) (add 802 (c851 s h eq) (add 790 (c850 s h eq) (add 898 (c587 s h eq) (add 940 (c589 s h eq) (add 1024 (c591 s h eq) (add 1036 (c592 s h eq) (add 1060 (c593 s h eq) (add 844 (c582 s h eq) (add 0 (c1700 s h eq) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1858 : Cut (present s) (2^508 ||| 2^677 ||| 2^1557 ||| 2^1570) (2^941 ||| 2^833 ||| 2^801) := propagate (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 723 (c710 s h eq) (add 675 (c419 s h eq) (add 843 (c702 s h eq) (add 681 (c727 s h eq) (add 699 (c709 s h eq) (add 1037 (c490 s h eq) (add 513 (c475 s h eq) (add 507 (c474 s h eq) (add 495 (c473 s h eq) (add 851 (c467 s h eq) (add 531 (c387 s h eq) (add 459 (c386 s h eq) (add 1035 (c383 s h eq) (add 603 (c1286 s h eq) (add 585 (c1285 s h eq) (add 489 (c849 s h eq) (add 417 (c848 s h eq) (add 405 (c847 s h eq) (add 893 (c844 s h eq) (add 857 (c843 s h eq) (add 939 (c737 s h eq) (add 1013 (c1701 s h eq) (add 849 (c1757 s h eq) (add 1011 (c595 s h eq) (add 447 (c596 s h eq) (add 627 (c598 s h eq) (add 687 (c601 s h eq) (add 591 (c726 s h eq) (add 831 (c1524 s h eq) (add 639 (c1696 s h eq) (add 0 (c734 s h eq) (nil (present s))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1859 : Cut (present s) (2^508 ||| 2^1557 ||| 2^1570) (2^988 ||| 2^801 ||| 2^629 ||| 2^593 ||| 2^509 ||| 2^491) := propagate (add 531 (c387 s h eq) (add 459 (c386 s h eq) (add 1035 (c383 s h eq) (add 701 (c1853 s h eq) (add 725 (c1844 s h eq) (add 603 (c1286 s h eq) (add 585 (c1285 s h eq) (add 489 (c849 s h eq) (add 417 (c848 s h eq) (add 405 (c847 s h eq) (add 939 (c737 s h eq) (add 891 (c736 s h eq) (add 855 (c735 s h eq) (add 683 (c461 s h eq) (add 689 (c462 s h eq) (add 495 (c473 s h eq) (add 507 (c474 s h eq) (add 513 (c475 s h eq) (add 699 (c709 s h eq) (add 681 (c727 s h eq) (add 843 (c702 s h eq) (add 677 (c1698 s h eq) (add 675 (c419 s h eq) (add 723 (c710 s h eq) (add 941 (c1857 s h eq) (add 833 (c1858 s h eq) (add 831 (c508 s h eq) (add 447 (c514 s h eq) (add 627 (c518 s h eq) (add 849 (c696 s h eq) (add 1011 (c1699 s h eq) (add 687 (c708 s h eq) (add 639 (c712 s h eq) (add 591 (c705 s h eq) (add 0 (c1696 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1860 : Cut (present s) (2^592 ||| 2^1557 ||| 2^1570) (2^801) := propagate (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 893 (c844 s h eq) (add 857 (c843 s h eq) (add 891 (c736 s h eq) (add 851 (c763 s h eq) (add 1013 (c776 s h eq) (add 1011 (c781 s h eq) (add 833 (c859 s h eq) (add 941 (c860 s h eq) (add 831 (c858 s h eq) (add 1037 (c1439 s h eq) (add 0 (c1701 s h eq) (nil (present s))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1861 : Cut (present s) (2^1557 ||| 2^1570) (2^801 ||| 2^629 ||| 2^628 ||| 2^509 ||| 2^508 ||| 2^491) := propagate (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 592 (c1860 s h eq) (add 701 (c1853 s h eq) (add 490 (c184 s h eq) (add 593 (c1856 s h eq) (add 688 (c1697 s h eq) (add 0 (c1847 s h eq) (nil (present s)))))))))))) (by decide +kernel)
include s h eq in
private theorem c1862 : Cut (present s) (2^628 ||| 2^1570) (2^701 ||| 2^629 ||| 2^509 ||| 2^491) := propagate (add 593 (c1848 s h eq) (add 0 (c1854 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1863 : Cut (present s) (2^1570) (2^1581 ||| 2^988 ||| 2^801 ||| 2^629 ||| 2^509 ||| 2^491) := propagate (add 701 (c1853 s h eq) (add 1557 (c1855 s h eq) (add 628 (c1862 s h eq) (add 593 (c1856 s h eq) (add 508 (c1861 s h eq) (add 0 (c1859 s h eq) (nil (present s)))))))) (by decide +kernel)
include s h eq in
private theorem c1864 : Cut (present s) (2^592 ||| 2^1570) (2^1781 ||| 2^1643 ||| 2^1641 ||| 2^1595 ||| 2^1581 ||| 2^801) := propagate (add 1653 (c1826 s h eq) (add 1739 (c866 s h eq) (add 1667 (c865 s h eq) (add 1661 (c864 s h eq) (add 1655 (c863 s h eq) (add 1649 (c862 s h eq) (add 1613 (c861 s h eq) (add 1583 (c857 s h eq) (add 1577 (c856 s h eq) (add 1571 (c855 s h eq) (add 1749 (c846 s h eq) (add 1569 (c660 s h eq) (add 1599 (c764 s h eq) (add 1743 (c777 s h eq) (add 1607 (c780 s h eq) (add 1745 (c795 s h eq) (add 1557 (c1860 s h eq) (add 1605 (c1702 s h eq) (add 1601 (c299 s h eq) (add 1751 (c305 s h eq) (add 1793 (c307 s h eq) (add 1559 (c870 s h eq) (add 0 (c1704 s h eq) (nil (present s))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1865 : Cut (present s) (2^1570) (2^1600 ||| 2^1581 ||| 2^988 ||| 2^801 ||| 2^491) := propagate (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 490 (c184 s h eq) (add 857 (c843 s h eq) (add 893 (c844 s h eq) (add 629 (c1852 s h eq) (add 509 (c1863 s h eq) (add 1781 (c239 s h eq) (add 1013 (c354 s h eq) (add 508 (c460 s h eq) (add 1641 (c816 s h eq) (add 851 (c990 s h eq) (add 1037 (c992 s h eq) (add 1595 (c1207 s h eq) (add 1643 (c1208 s h eq) (add 688 (c1371 s h eq) (add 592 (c1864 s h eq) (add 628 (c1697 s h eq) (add 833 (c923 s h eq) (add 941 (c925 s h eq) (add 0 (c1701 s h eq) (nil (present s))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1866 : Cut (present s) (2^628 ||| 2^1599) (2^851 ||| 2^801) := propagate (add 845 (c1751 s h eq) (add 803 (c1811 s h eq) (add 1037 (c1445 s h eq) (add 941 (c925 s h eq) (add 833 (c923 s h eq) (add 857 (c924 s h eq) (add 1013 (c926 s h eq) (add 893 (c1701 s h eq) (add 891 (c1031 s h eq) (add 855 (c275 s h eq) (add 849 (c1757 s h eq) (add 1011 (c941 s h eq) (add 939 (c940 s h eq) (add 831 (c922 s h eq) (add 1035 (c248 s h eq) (add 843 (c968 s h eq) (add 0 (c1699 s h eq) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1867 : Cut (present s) (2^701 ||| 2^1642) (2^681 ||| 2^603 ||| 2^507 ||| 2^417 ||| 2^405) := propagate (add 724 (c1718 s h eq) (add 682 (c1769 s h eq) (add 700 (c1717 s h eq) (add 676 (c1843 s h eq) (add 490 (c187 s h eq) (add 688 (c1401 s h eq) (add 508 (c471 s h eq) (add 592 (c768 s h eq) (add 628 (c1697 s h eq) (add 687 (c1115 s h eq) (add 723 (c1095 s h eq) (add 531 (c1087 s h eq) (add 585 (c1036 s h eq) (add 639 (c943 s h eq) (add 627 (c942 s h eq) (add 495 (c931 s h eq) (add 459 (c930 s h eq) (add 447 (c929 s h eq) (add 489 (c1046 s h eq) (add 513 (c1128 s h eq) (add 591 (c1130 s h eq) (add 699 (c1136 s h eq) (add 675 (c1133 s h eq) (add 0 (c1696 s h eq) (nil (present s)))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1868 : Cut (present s) (2^1642) (2^1581 ||| 2^988 ||| 2^851 ||| 2^801 ||| 2^491) := propagate (add 724 (c1718 s h eq) (add 682 (c1769 s h eq) (add 700 (c1717 s h eq) (add 676 (c1843 s h eq) (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 1653 (c1826 s h eq) (add 490 (c187 s h eq) (add 688 (c1401 s h eq) (add 508 (c471 s h eq) (add 592 (c768 s h eq) (add 628 (c1697 s h eq) (add 1011 (c941 s h eq) (add 1749 (c1510 s h eq) (add 1037 (c1445 s h eq) (add 687 (c1115 s h eq) (add 723 (c1095 s h eq) (add 531 (c1087 s h eq) (add 1012 (c1080 s h eq) (add 585 (c1036 s h eq) (add 1743 (c966 s h eq) (add 639 (c943 s h eq) (add 627 (c942 s h eq) (add 939 (c940 s h eq) (add 892 (c938 s h eq) (add 856 (c936 s h eq) (add 850 (c935 s h eq) (add 826 (c934 s h eq) (add 808 (c933 s h eq) (add 790 (c932 s h eq) (add 495 (c931 s h eq) (add 459 (c930 s h eq) (add 447 (c929 s h eq) (add 1013 (c926 s h eq) (add 941 (c925 s h eq) (add 857 (c924 s h eq) (add 833 (c923 s h eq) (add 831 (c922 s h eq) (add 725 (c921 s h eq) (add 689 (c920 s h eq) (add 683 (c919 s h eq) (add 629 (c918 s h eq) (add 874 (c1321 s h eq) (add 976 (c1304 s h eq) (add 1641 (c1282 s h eq) (add 1605 (c1272 s h eq) (add 489 (c1046 s h eq) (add 509 (c996 s h eq) (add 893 (c1701 s h eq) (add 849 (c1757 s h eq) (add 855 (c275 s h eq) (add 1569 (c784 s h eq) (add 891 (c1031 s h eq) (add 417 (c1032 s h eq) (add 507 (c1035 s h eq) (add 603 (c1037 s h eq) (add 681 (c1039 s h eq) (add 898 (c1052 s h eq) (add 916 (c1053 s h eq) (add 940 (c1054 s h eq) (add 1060 (c1060 s h eq) (add 677 (c1113 s h eq) (add 1599 (c1866 s h eq) (add 1557 (c1702 s h eq) (add 1035 (c383 s h eq) (add 405 (c385 s h eq) (add 843 (c1699 s h eq) (add 844 (c617 s h eq) (add 832 (c1058 s h eq) (add 1036 (c1059 s h eq) (add 802 (c1057 s h eq) (add 1024 (c1700 s h eq) (add 701 (c1867 s h eq) (add 593 (c1698 s h eq) (add 591 (c636 s h eq) (add 675 (c1038 s h eq) (add 699 (c1041 s h eq) (add 513 (c1055 s h eq) (add 0 (c1696 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1869 : Cut (present s) 0 (2^1750 ||| 2^1744 ||| 2^1654 ||| 2^1600 ||| 2^1582 ||| 2^1558 ||| 2^988) := propagate (add 1606 (c1752 s h eq) (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 1581 (c1500 s h eq) (add 801 (c1621 s h eq) (add 491 (c1712 s h eq) (add 1570 (c1865 s h eq) (add 1642 (c1703 s h eq) (add 490 (c187 s h eq) (add 508 (c471 s h eq) (add 592 (c768 s h eq) (add 509 (c996 s h eq) (add 688 (c1401 s h eq) (add 628 (c1697 s h eq) (add 629 (c918 s h eq) (add 683 (c919 s h eq) (add 689 (c920 s h eq) (add 725 (c921 s h eq) (add 851 (c1868 s h eq) (add 593 (c628 s h eq) (add 677 (c689 s h eq) (add 701 (c1121 s h eq) (add 0 (c1698 s h eq) (nil (present s))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1870 : Cut (present s) (2^628 ||| 2^677 ||| 2^1654) 0 := propagate (add 1653 (c1826 s h eq) (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 1605 (c438 s h eq) (add 1581 (c436 s h eq) (add 1641 (c439 s h eq) (add 1599 (c437 s h eq) (add 1749 (c440 s h eq) (add 1569 (c435 s h eq) (add 1743 (c966 s h eq) (add 1557 (c1702 s h eq) (add 603 (c388 s h eq) (add 513 (c1100 s h eq) (add 1037 (c1445 s h eq) (add 687 (c1115 s h eq) (add 723 (c1095 s h eq) (add 531 (c1087 s h eq) (add 639 (c943 s h eq) (add 627 (c942 s h eq) (add 495 (c931 s h eq) (add 459 (c930 s h eq) (add 447 (c929 s h eq) (add 1013 (c926 s h eq) (add 941 (c925 s h eq) (add 857 (c924 s h eq) (add 833 (c923 s h eq) (add 591 (c607 s h eq) (add 585 (c448 s h eq) (add 405 (c441 s h eq) (add 675 (c419 s h eq) (add 851 (c689 s h eq) (add 699 (c1094 s h eq) (add 893 (c1701 s h eq) (add 417 (c1032 s h eq) (add 507 (c1035 s h eq) (add 681 (c1039 s h eq) (add 489 (c1114 s h eq) (add 0 (c1696 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1871 : Cut (present s) (2^628 ||| 2^1654) (2^1744 ||| 2^1600 ||| 2^1582 ||| 2^1558) := propagate (add 1653 (c1826 s h eq) (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 1749 (c440 s h eq) (add 1641 (c439 s h eq) (add 1605 (c438 s h eq) (add 1599 (c437 s h eq) (add 1581 (c436 s h eq) (add 1569 (c435 s h eq) (add 701 (c433 s h eq) (add 689 (c432 s h eq) (add 593 (c431 s h eq) (add 629 (c918 s h eq) (add 683 (c919 s h eq) (add 725 (c921 s h eq) (add 833 (c923 s h eq) (add 857 (c924 s h eq) (add 941 (c925 s h eq) (add 1013 (c926 s h eq) (add 1743 (c966 s h eq) (add 1037 (c1445 s h eq) (add 1557 (c1702 s h eq) (add 491 (c1835 s h eq) (add 677 (c1870 s h eq) (add 509 (c1698 s h eq) (add 893 (c839 s h eq) (add 851 (c990 s h eq) (add 0 (c1701 s h eq) (nil (present s)))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1872 : Cut (present s) (2^509 ||| 2^1654) (2^628) := propagate (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 1653 (c1826 s h eq) (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 688 (c1383 s h eq) (add 592 (c769 s h eq) (add 1667 (c459 s h eq) (add 1661 (c458 s h eq) (add 1655 (c457 s h eq) (add 1649 (c456 s h eq) (add 1643 (c455 s h eq) (add 1601 (c454 s h eq) (add 1583 (c453 s h eq) (add 1571 (c447 s h eq) (add 1749 (c440 s h eq) (add 1641 (c439 s h eq) (add 1605 (c438 s h eq) (add 1599 (c437 s h eq) (add 1581 (c436 s h eq) (add 1569 (c435 s h eq) (add 1781 (c239 s h eq) (add 1013 (c354 s h eq) (add 508 (c460 s h eq) (add 893 (c839 s h eq) (add 851 (c990 s h eq) (add 857 (c991 s h eq) (add 1037 (c992 s h eq) (add 1577 (c1206 s h eq) (add 1595 (c1207 s h eq) (add 490 (c1697 s h eq) (add 1557 (c434 s h eq) (add 1559 (c446 s h eq) (add 1743 (c1702 s h eq) (add 833 (c312 s h eq) (add 1607 (c326 s h eq) (add 1739 (c327 s h eq) (add 1745 (c328 s h eq) (add 1751 (c329 s h eq) (add 1793 (c331 s h eq) (add 941 (c1701 s h eq) (add 1613 (c1704 s h eq) (add 0 (c338 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1873 : Cut (present s) (2^941 ||| 2^1654) (2^988) := propagate (add 976 (c1305 s h eq) (add 1035 (c529 s h eq) (add 849 (c528 s h eq) (add 940 (c452 s h eq) (add 916 (c451 s h eq) (add 850 (c450 s h eq) (add 844 (c449 s h eq) (add 826 (c445 s h eq) (add 808 (c444 s h eq) (add 802 (c443 s h eq) (add 790 (c442 s h eq) (add 801 (c573 s h eq) (add 831 (c574 s h eq) (add 939 (c578 s h eq) (add 832 (c581 s h eq) (add 856 (c584 s h eq) (add 874 (c585 s h eq) (add 892 (c586 s h eq) (add 898 (c587 s h eq) (add 1024 (c591 s h eq) (add 1036 (c592 s h eq) (add 1060 (c593 s h eq) (add 1012 (c1700 s h eq) (add 1011 (c1311 s h eq) (add 843 (c1300 s h eq) (add 0 (c1528 s h eq) (nil (present s)))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1874 : Cut (present s) 0 44462416477094044620016814065517364315819234512137839319418223093753683069769152238984782576173969417485953521141049383745107056455283979316385016701612810119562585078620784144306669996918164755472051333184472591457383587113754062188505293077857057356317553092500476808618887104898268544207178093646662502532001377022101325282597735247289664251508270540000592744729202023971332905248680914461547870849917627492092583836182835141588469359508403476710432244171156700427478159228665856 := propagate (add 700 (c1717 s h eq) (add 724 (c1718 s h eq) (add 682 (c1769 s h eq) (add 676 (c1843 s h eq) (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 490 (c1697 s h eq) (add 1037 (c1762 s h eq) (add 857 (c180 s h eq) (add 891 (c195 s h eq) (add 855 (c1699 s h eq) (add 833 (c272 s h eq) (add 1013 (c277 s h eq) (add 0 (c1701 s h eq) (nil (present s)))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1875 : Cut (present s) 0 44462416477094044620016814065517364315819234512137839319418223093753683069769152238984782576173969417485953521141049383745107056455283979316385016701612810119562585078620784144306669996918164755472051333184472591457383587113754062188505293077857057356317553092500476808618887104898268544207178093646662502532001377022101325282596897259294042839189547163438204879346234563607545880662573191871315260598038030806042466692547403677357842368371748098532072626495410039805826056165785600 := propagate (add 845 (c1751 s h eq) (add 803 (c1811 s h eq) (add 508 (c1874 s h eq) (add 891 (c465 s h eq) (add 1037 (c490 s h eq) (add 855 (c1699 s h eq) (add 833 (c272 s h eq) (add 857 (c274 s h eq) (add 1013 (c277 s h eq) (add 0 (c1701 s h eq) (nil (present s)))))))))))) (by decide +kernel)
include s h eq in
private theorem c1876 : Cut (present s) (2^939 ||| 2^1654) 0 := propagate (add 1653 (c1826 s h eq) (add 1749 (c440 s h eq) (add 1641 (c439 s h eq) (add 1605 (c438 s h eq) (add 1599 (c437 s h eq) (add 1581 (c436 s h eq) (add 1569 (c435 s h eq) (add 1743 (c339 s h eq) (add 1557 (c381 s h eq) (add 0 (c1702 s h eq) (nil (present s)))))))))))) (by decide +kernel)
include s h eq in
private theorem c1877 : Cut (present s) (2^843 ||| 2^1654) (2^941 ||| 2^893 ||| 2^851 ||| 2^509) := propagate (add 1653 (c1826 s h eq) (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 1749 (c440 s h eq) (add 1641 (c439 s h eq) (add 1605 (c438 s h eq) (add 1599 (c437 s h eq) (add 1581 (c436 s h eq) (add 1569 (c435 s h eq) (add 701 (c433 s h eq) (add 689 (c432 s h eq) (add 593 (c431 s h eq) (add 683 (c264 s h eq) (add 629 (c1170 s h eq) (add 1013 (c614 s h eq) (add 1037 (c1322 s h eq) (add 1557 (c703 s h eq) (add 1743 (c1702 s h eq) (add 833 (c312 s h eq) (add 857 (c1701 s h eq) (add 491 (c488 s h eq) (add 677 (c690 s h eq) (add 725 (c740 s h eq) (add 0 (c1698 s h eq) (nil (present s)))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1878 : Cut (present s) (2^831 ||| 2^1654) (2^1744 ||| 2^1600 ||| 2^1582 ||| 2^1558 ||| 2^941 ||| 2^893 ||| 2^851) := propagate (add 1653 (c1826 s h eq) (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 628 (c1871 s h eq) (add 509 (c1872 s h eq) (add 1749 (c440 s h eq) (add 1641 (c439 s h eq) (add 1605 (c438 s h eq) (add 1599 (c437 s h eq) (add 1581 (c436 s h eq) (add 1569 (c435 s h eq) (add 701 (c433 s h eq) (add 689 (c432 s h eq) (add 593 (c431 s h eq) (add 1743 (c311 s h eq) (add 833 (c508 s h eq) (add 629 (c673 s h eq) (add 683 (c886 s h eq) (add 1037 (c982 s h eq) (add 1557 (c1702 s h eq) (add 1013 (c1823 s h eq) (add 857 (c1701 s h eq) (add 491 (c1835 s h eq) (add 677 (c690 s h eq) (add 725 (c740 s h eq) (add 0 (c1698 s h eq) (nil (present s)))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1879 : Cut (present s) (2^1011 ||| 2^1654) (2^941 ||| 2^893 ||| 2^851 ||| 2^509) := propagate (add 1653 (c1826 s h eq) (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 1749 (c440 s h eq) (add 1641 (c439 s h eq) (add 1605 (c438 s h eq) (add 1599 (c437 s h eq) (add 1581 (c436 s h eq) (add 1569 (c435 s h eq) (add 701 (c433 s h eq) (add 689 (c432 s h eq) (add 593 (c431 s h eq) (add 629 (c351 s h eq) (add 1013 (c595 s h eq) (add 1037 (c985 s h eq) (add 1557 (c713 s h eq) (add 1743 (c1702 s h eq) (add 683 (c310 s h eq) (add 833 (c312 s h eq) (add 677 (c352 s h eq) (add 857 (c1701 s h eq) (add 491 (c488 s h eq) (add 725 (c740 s h eq) (add 0 (c1698 s h eq) (nil (present s)))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1880 : Cut (present s) (2^801 ||| 2^1654) (2^628) := propagate (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 1653 (c1826 s h eq) (add 688 (c1383 s h eq) (add 592 (c769 s h eq) (add 1667 (c459 s h eq) (add 1661 (c458 s h eq) (add 1655 (c457 s h eq) (add 1649 (c456 s h eq) (add 1643 (c455 s h eq) (add 1601 (c454 s h eq) (add 1583 (c453 s h eq) (add 1571 (c447 s h eq) (add 1749 (c440 s h eq) (add 1641 (c439 s h eq) (add 1605 (c438 s h eq) (add 1599 (c437 s h eq) (add 1581 (c436 s h eq) (add 1569 (c435 s h eq) (add 1613 (c334 s h eq) (add 508 (c464 s h eq) (add 1577 (c1255 s h eq) (add 490 (c1697 s h eq) (add 1595 (c206 s h eq) (add 1557 (c380 s h eq) (add 1559 (c446 s h eq) (add 1743 (c1702 s h eq) (add 1607 (c326 s h eq) (add 1739 (c327 s h eq) (add 1745 (c328 s h eq) (add 1751 (c329 s h eq) (add 1781 (c330 s h eq) (add 1793 (c331 s h eq) (add 0 (c1704 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1881 : Cut (present s) (2^893) (2^688 ||| 2^628 ||| 2^592) := propagate (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 490 (c181 s h eq) (add 508 (c468 s h eq) (add 0 (c1697 s h eq) (nil (present s))))))))) (by decide +kernel)
include s h eq in
private theorem c1882 : Cut (present s) (2^1654) (2^1744 ||| 2^1600 ||| 2^1582 ||| 2^1558 ||| 2^941 ||| 2^851) := propagate (add 592 (c769 s h eq) (add 688 (c1383 s h eq) (add 628 (c1871 s h eq) (add 893 (c1881 s h eq) (add 801 (c1880 s h eq) (add 939 (c1876 s h eq) (add 509 (c1872 s h eq) (add 1035 (c529 s h eq) (add 849 (c528 s h eq) (add 843 (c1877 s h eq) (add 831 (c1878 s h eq) (add 1011 (c1879 s h eq) (add 0 (c1875 s h eq) (nil (present s))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1883 : Cut (present s) (2^1654) (2^1744 ||| 2^1600 ||| 2^1582 ||| 2^1558 ||| 2^988) := propagate (add 593 (c431 s h eq) (add 689 (c432 s h eq) (add 701 (c433 s h eq) (add 628 (c1871 s h eq) (add 509 (c1872 s h eq) (add 941 (c1873 s h eq) (add 851 (c1882 s h eq) (add 491 (c487 s h eq) (add 629 (c676 s h eq) (add 677 (c689 s h eq) (add 725 (c739 s h eq) (add 683 (c889 s h eq) (add 0 (c1698 s h eq) (nil (present s))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1884 : Cut (present s) (2^851 ||| 2^1750) 0 := propagate (add 725 (c894 s h eq) (add 683 (c893 s h eq) (add 491 (c513 s h eq) (add 689 (c426 s h eq) (add 593 (c628 s h eq) (add 629 (c676 s h eq) (add 677 (c689 s h eq) (add 509 (c990 s h eq) (add 701 (c1121 s h eq) (add 0 (c1698 s h eq) (nil (present s)))))))))))) (by decide +kernel)
include s h eq in
private theorem c1885 : Cut (present s) (2^677 ||| 2^1750) (2^1581 ||| 2^1035 ||| 2^1011 ||| 2^849 ||| 2^843 ||| 2^831 ||| 2^801) := propagate (add 1653 (c1826 s h eq) (add 939 (c1002 s h eq) (add 855 (c1001 s h eq) (add 1749 (c900 s h eq) (add 1743 (c899 s h eq) (add 1605 (c898 s h eq) (add 1599 (c897 s h eq) (add 1569 (c662 s h eq) (add 1641 (c1613 s h eq) (add 891 (c1699 s h eq) (add 1557 (c1702 s h eq) (add 0 (c1101 s h eq) (nil (present s)))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1886 : Cut (present s) (2^1035) (2^1749 ||| 2^1743 ||| 2^1605 ||| 2^1599 ||| 2^1581 ||| 2^1569) := propagate (add 1653 (c1826 s h eq) (add 1557 (c383 s h eq) (add 1641 (c834 s h eq) (add 0 (c1702 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1887 : Cut (present s) (2^677 ||| 2^843 ||| 2^1750) (2^1581 ||| 2^628) := propagate (add 1653 (c1826 s h eq) (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 1595 (c695 s h eq) (add 1577 (c694 s h eq) (add 1613 (c333 s h eq) (add 1793 (c917 s h eq) (add 1781 (c916 s h eq) (add 1751 (c915 s h eq) (add 1745 (c914 s h eq) (add 1739 (c913 s h eq) (add 1607 (c912 s h eq) (add 1601 (c911 s h eq) (add 1583 (c905 s h eq) (add 1571 (c904 s h eq) (add 1749 (c900 s h eq) (add 1743 (c899 s h eq) (add 1605 (c898 s h eq) (add 1599 (c897 s h eq) (add 1569 (c662 s h eq) (add 490 (c189 s h eq) (add 688 (c1393 s h eq) (add 1557 (c1083 s h eq) (add 508 (c704 s h eq) (add 1641 (c1702 s h eq) (add 592 (c1697 s h eq) (add 1643 (c826 s h eq) (add 1649 (c827 s h eq) (add 1655 (c828 s h eq) (add 1661 (c829 s h eq) (add 1667 (c830 s h eq) (add 1559 (c903 s h eq) (add 0 (c1704 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1888 : Cut (present s) (2^677 ||| 2^849 ||| 2^1750) (2^941 ||| 2^628) := propagate (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 857 (c690 s h eq) (add 851 (c1884 s h eq) (add 490 (c189 s h eq) (add 592 (c801 s h eq) (add 688 (c1394 s h eq) (add 833 (c1757 s h eq) (add 508 (c1697 s h eq) (add 0 (c696 s h eq) (nil (present s)))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1889 : Cut (present s) (2^677 ||| 2^831 ||| 2^1750) (2^941 ||| 2^688 ||| 2^628 ||| 2^592) := propagate (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 687 (c1287 s h eq) (add 627 (c1269 s h eq) (add 603 (c1268 s h eq) (add 1037 (c982 s h eq) (add 585 (c557 s h eq) (add 531 (c556 s h eq) (add 459 (c554 s h eq) (add 447 (c553 s h eq) (add 417 (c552 s h eq) (add 833 (c508 s h eq) (add 857 (c690 s h eq) (add 675 (c419 s h eq) (add 851 (c1884 s h eq) (add 489 (c1047 s h eq) (add 495 (c906 s h eq) (add 405 (c901 s h eq) (add 490 (c189 s h eq) (add 508 (c1697 s h eq) (add 893 (c1881 s h eq) (add 507 (c474 s h eq) (add 513 (c475 s h eq) (add 699 (c709 s h eq) (add 681 (c727 s h eq) (add 639 (c714 s h eq) (add 723 (c710 s h eq) (add 1013 (c1701 s h eq) (add 591 (c1696 s h eq) (add 0 (c726 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1890 : Cut (present s) (2^592 ||| 2^677 ||| 2^831 ||| 2^1750) (2^1581 ||| 2^941) := propagate (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 1653 (c1826 s h eq) (add 1037 (c982 s h eq) (add 833 (c508 s h eq) (add 857 (c690 s h eq) (add 851 (c1884 s h eq) (add 1749 (c900 s h eq) (add 1743 (c899 s h eq) (add 1605 (c898 s h eq) (add 1599 (c897 s h eq) (add 1569 (c662 s h eq) (add 1013 (c776 s h eq) (add 1557 (c895 s h eq) (add 893 (c1701 s h eq) (add 1641 (c1702 s h eq) (add 0 (c840 s h eq) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1891 : Cut (present s) (2^677 ||| 2^831 ||| 2^1750) (2^1581 ||| 2^941 ||| 2^628) := propagate (add 675 (c419 s h eq) (add 489 (c1047 s h eq) (add 495 (c906 s h eq) (add 405 (c901 s h eq) (add 417 (c552 s h eq) (add 447 (c553 s h eq) (add 459 (c554 s h eq) (add 531 (c556 s h eq) (add 585 (c557 s h eq) (add 603 (c1268 s h eq) (add 627 (c1269 s h eq) (add 687 (c1287 s h eq) (add 592 (c1890 s h eq) (add 688 (c1889 s h eq) (add 507 (c1385 s h eq) (add 591 (c1386 s h eq) (add 639 (c1388 s h eq) (add 723 (c1391 s h eq) (add 513 (c1404 s h eq) (add 681 (c1408 s h eq) (add 699 (c1409 s h eq) (add 0 (c1696 s h eq) (nil (present s)))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1892 : Cut (present s) (2^677 ||| 2^688 ||| 2^1011 ||| 2^1750) 0 := propagate (add 591 (c705 s h eq) (add 687 (c708 s h eq) (add 681 (c707 s h eq) (add 627 (c706 s h eq) (add 585 (c571 s h eq) (add 531 (c570 s h eq) (add 507 (c569 s h eq) (add 459 (c567 s h eq) (add 447 (c566 s h eq) (add 417 (c565 s h eq) (add 675 (c419 s h eq) (add 489 (c1047 s h eq) (add 495 (c906 s h eq) (add 405 (c901 s h eq) (add 639 (c1388 s h eq) (add 723 (c1391 s h eq) (add 513 (c1404 s h eq) (add 699 (c1409 s h eq) (add 603 (c1407 s h eq) (add 0 (c1696 s h eq) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1893 : Cut (present s) (2^677 ||| 2^1011 ||| 2^1750) (2^628) := propagate (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 675 (c419 s h eq) (add 489 (c1047 s h eq) (add 495 (c906 s h eq) (add 405 (c901 s h eq) (add 490 (c189 s h eq) (add 417 (c565 s h eq) (add 447 (c566 s h eq) (add 459 (c567 s h eq) (add 507 (c569 s h eq) (add 531 (c570 s h eq) (add 585 (c571 s h eq) (add 627 (c706 s h eq) (add 681 (c707 s h eq) (add 687 (c708 s h eq) (add 592 (c781 s h eq) (add 591 (c705 s h eq) (add 688 (c1892 s h eq) (add 508 (c1697 s h eq) (add 513 (c475 s h eq) (add 603 (c693 s h eq) (add 699 (c709 s h eq) (add 639 (c714 s h eq) (add 723 (c710 s h eq) (add 0 (c1696 s h eq) (nil (present s)))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1894 : Cut (present s) (2^677 ||| 2^1750) (2^1581 ||| 2^941 ||| 2^628) := propagate (add 1653 (c1826 s h eq) (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 1569 (c662 s h eq) (add 1599 (c897 s h eq) (add 1605 (c898 s h eq) (add 1743 (c899 s h eq) (add 1749 (c900 s h eq) (add 1035 (c1886 s h eq) (add 939 (c1002 s h eq) (add 855 (c1001 s h eq) (add 490 (c189 s h eq) (add 843 (c1887 s h eq) (add 849 (c1888 s h eq) (add 831 (c1891 s h eq) (add 1011 (c1893 s h eq) (add 801 (c1885 s h eq) (add 1641 (c1613 s h eq) (add 508 (c464 s h eq) (add 688 (c1392 s h eq) (add 1557 (c1702 s h eq) (add 592 (c1697 s h eq) (add 0 (c895 s h eq) (nil (present s))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1895 : Cut (present s) (2^689) (2^941 ||| 2^851) := propagate (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 1013 (c359 s h eq) (add 833 (c425 s h eq) (add 857 (c427 s h eq) (add 893 (c428 s h eq) (add 1037 (c430 s h eq) (add 0 (c1701 s h eq) (nil (present s)))))))))) (by decide +kernel)
include s h eq in
private theorem c1896 : Cut (present s) (2^701) (2^628 ||| 2^490) := propagate (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 508 (c463 s h eq) (add 592 (c761 s h eq) (add 688 (c1376 s h eq) (add 0 (c1697 s h eq) (nil (present s)))))))))) (by decide +kernel)
include s h eq in
private theorem c1897 : Cut (present s) (2^593 ||| 2^1750) (2^1581 ||| 2^628) := propagate (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 1653 (c1826 s h eq) (add 1749 (c900 s h eq) (add 1743 (c899 s h eq) (add 1605 (c898 s h eq) (add 1599 (c897 s h eq) (add 1569 (c662 s h eq) (add 490 (c189 s h eq) (add 592 (c759 s h eq) (add 688 (c1372 s h eq) (add 1557 (c1003 s h eq) (add 508 (c1697 s h eq) (add 1641 (c1702 s h eq) (add 0 (c654 s h eq) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1898 : Cut (present s) (2^629) (2^1600 ||| 2^1035 ||| 2^941 ||| 2^939 ||| 2^851 ||| 2^628) := propagate (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 682 (c1769 s h eq) (add 676 (c1843 s h eq) (add 1011 (c351 s h eq) (add 1013 (c356 s h eq) (add 831 (c673 s h eq) (add 833 (c675 s h eq) (add 857 (c677 s h eq) (add 893 (c678 s h eq) (add 688 (c1373 s h eq) (add 849 (c1757 s h eq) (add 1037 (c1701 s h eq) (add 508 (c490 s h eq) (add 801 (c981 s h eq) (add 843 (c1318 s h eq) (add 0 (c1762 s h eq) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1899 : Cut (present s) (2^1750) (2^1600 ||| 2^1581 ||| 2^941 ||| 2^628) := propagate (add 1653 (c1826 s h eq) (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 593 (c1897 s h eq) (add 490 (c189 s h eq) (add 701 (c1896 s h eq) (add 1569 (c662 s h eq) (add 1599 (c897 s h eq) (add 1605 (c898 s h eq) (add 1743 (c899 s h eq) (add 1749 (c900 s h eq) (add 1035 (c1886 s h eq) (add 851 (c1884 s h eq) (add 939 (c1002 s h eq) (add 725 (c894 s h eq) (add 683 (c893 s h eq) (add 491 (c513 s h eq) (add 677 (c1894 s h eq) (add 689 (c1895 s h eq) (add 629 (c1898 s h eq) (add 1641 (c1827 s h eq) (add 509 (c1698 s h eq) (add 1557 (c1702 s h eq) (add 508 (c460 s h eq) (add 688 (c1371 s h eq) (add 592 (c895 s h eq) (add 0 (c1697 s h eq) (nil (present s))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1900 : Cut (present s) (2^941 ||| 2^1750) (2^1035 ||| 2^988) := propagate (add 874 (c1324 s h eq) (add 939 (c1002 s h eq) (add 855 (c1001 s h eq) (add 856 (c910 s h eq) (add 844 (c909 s h eq) (add 832 (c908 s h eq) (add 808 (c907 s h eq) (add 790 (c902 s h eq) (add 801 (c573 s h eq) (add 831 (c574 s h eq) (add 849 (c576 s h eq) (add 891 (c577 s h eq) (add 802 (c580 s h eq) (add 850 (c583 s h eq) (add 892 (c586 s h eq) (add 898 (c587 s h eq) (add 916 (c588 s h eq) (add 940 (c589 s h eq) (add 1024 (c591 s h eq) (add 1036 (c592 s h eq) (add 1060 (c593 s h eq) (add 843 (c1307 s h eq) (add 1011 (c1699 s h eq) (add 826 (c720 s h eq) (add 976 (c1309 s h eq) (add 1012 (c1311 s h eq) (add 0 (c1700 s h eq) (nil (present s))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1901 : Cut (present s) 0 (2^1744 ||| 2^1600 ||| 2^1582 ||| 2^1558 ||| 2^988) := propagate (add 1653 (c1826 s h eq) (add 845 (c1751 s h eq) (add 803 (c1811 s h eq) (add 1606 (c1752 s h eq) (add 1654 (c1883 s h eq) (add 1581 (c1500 s h eq) (add 1750 (c1869 s h eq) (add 1569 (c662 s h eq) (add 1599 (c897 s h eq) (add 1605 (c898 s h eq) (add 1743 (c899 s h eq) (add 1749 (c900 s h eq) (add 855 (c1001 s h eq) (add 939 (c1002 s h eq) (add 851 (c1884 s h eq) (add 1035 (c1886 s h eq) (add 941 (c1900 s h eq) (add 628 (c1899 s h eq) (add 831 (c922 s h eq) (add 833 (c923 s h eq) (add 857 (c924 s h eq) (add 1013 (c926 s h eq) (add 1011 (c941 s h eq) (add 1037 (c1445 s h eq) (add 849 (c1757 s h eq) (add 893 (c1701 s h eq) (add 891 (c1031 s h eq) (add 1557 (c1117 s h eq) (add 843 (c1056 s h eq) (add 801 (c1699 s h eq) (add 1641 (c1702 s h eq) (add 0 (c817 s h eq) (nil (present s)))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1902 : Cut (present s) (2^843 ||| 2^941 ||| 2^1744) (2^1749 ||| 2^1599 ||| 2^1569) := propagate (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 1653 (c1826 s h eq) (add 1605 (c1273 s h eq) (add 1743 (c1264 s h eq) (add 1581 (c1261 s h eq) (add 628 (c970 s h eq) (add 592 (c770 s h eq) (add 490 (c188 s h eq) (add 508 (c575 s h eq) (add 1557 (c400 s h eq) (add 688 (c1697 s h eq) (add 1641 (c1702 s h eq) (add 0 (c1398 s h eq) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1903 : Cut (present s) (2^941 ||| 2^1744) (2^1749 ||| 2^1599 ||| 2^1569 ||| 2^988) := propagate (add 1653 (c1826 s h eq) (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 1581 (c1261 s h eq) (add 1605 (c1273 s h eq) (add 1743 (c1264 s h eq) (add 1035 (c1886 s h eq) (add 490 (c188 s h eq) (add 628 (c970 s h eq) (add 701 (c1896 s h eq) (add 874 (c1323 s h eq) (add 976 (c1306 s h eq) (add 592 (c770 s h eq) (add 629 (c683 s h eq) (add 593 (c631 s h eq) (add 591 (c608 s h eq) (add 831 (c559 s h eq) (add 689 (c429 s h eq) (add 801 (c573 s h eq) (add 849 (c576 s h eq) (add 939 (c578 s h eq) (add 802 (c580 s h eq) (add 832 (c581 s h eq) (add 850 (c583 s h eq) (add 856 (c584 s h eq) (add 892 (c586 s h eq) (add 898 (c587 s h eq) (add 916 (c588 s h eq) (add 940 (c589 s h eq) (add 1024 (c591 s h eq) (add 1036 (c592 s h eq) (add 1060 (c593 s h eq) (add 725 (c742 s h eq) (add 683 (c891 s h eq) (add 843 (c1902 s h eq) (add 1011 (c1528 s h eq) (add 405 (c564 s h eq) (add 417 (c565 s h eq) (add 447 (c566 s h eq) (add 459 (c567 s h eq) (add 495 (c568 s h eq) (add 507 (c569 s h eq) (add 531 (c570 s h eq) (add 585 (c571 s h eq) (add 627 (c706 s h eq) (add 681 (c707 s h eq) (add 687 (c708 s h eq) (add 808 (c719 s h eq) (add 826 (c720 s h eq) (add 1012 (c1311 s h eq) (add 844 (c1308 s h eq) (add 677 (c723 s h eq) (add 790 (c1700 s h eq) (add 1641 (c1827 s h eq) (add 508 (c477 s h eq) (add 1557 (c1702 s h eq) (add 688 (c1697 s h eq) (add 603 (c388 s h eq) (add 509 (c1371 s h eq) (add 639 (c1388 s h eq) (add 723 (c1391 s h eq) (add 513 (c1404 s h eq) (add 699 (c1409 s h eq) (add 491 (c1698 s h eq) (add 489 (c497 s h eq) (add 675 (c1389 s h eq) (add 0 (c1696 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1904 : Cut (present s) (2^491 ||| 2^1011) (2^941 ||| 2^833) := propagate (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 1037 (c985 s h eq) (add 1013 (c595 s h eq) (add 851 (c487 s h eq) (add 857 (c488 s h eq) (add 893 (c489 s h eq) (add 0 (c1701 s h eq) (nil (present s)))))))))) (by decide +kernel)
include s h eq in
private theorem c1905 : Cut (present s) (2^683 ||| 2^1744) 0 := propagate (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 628 (c970 s h eq) (add 592 (c770 s h eq) (add 490 (c188 s h eq) (add 508 (c461 s h eq) (add 688 (c1374 s h eq) (add 0 (c1697 s h eq) (nil (present s)))))))))))) (by decide +kernel)
include s h eq in
private theorem c1906 : Cut (present s) (2^725 ||| 2^1011) (2^941 ||| 2^833) := propagate (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 1037 (c985 s h eq) (add 1013 (c595 s h eq) (add 851 (c739 s h eq) (add 857 (c740 s h eq) (add 893 (c741 s h eq) (add 0 (c1701 s h eq) (nil (present s)))))))))) (by decide +kernel)
include s h eq in
private theorem c1907 : Cut (present s) (2^509 ||| 2^1744) 0 := propagate (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 628 (c970 s h eq) (add 592 (c770 s h eq) (add 490 (c188 s h eq) (add 508 (c460 s h eq) (add 688 (c1371 s h eq) (add 0 (c1697 s h eq) (nil (present s)))))))))))) (by decide +kernel)
include s h eq in
private theorem c1908 : Cut (present s) (2^689) (2^941) := propagate (add 851 (c426 s h eq) (add 0 (c1895 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1909 : Cut (present s) (2^725 ||| 2^1744) (2^1600 ||| 2^1035 ||| 2^941 ||| 2^939 ||| 2^801) := propagate (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 628 (c970 s h eq) (add 592 (c770 s h eq) (add 831 (c559 s h eq) (add 833 (c512 s h eq) (add 490 (c188 s h eq) (add 851 (c739 s h eq) (add 857 (c740 s h eq) (add 893 (c741 s h eq) (add 447 (c744 s h eq) (add 459 (c745 s h eq) (add 531 (c748 s h eq) (add 627 (c751 s h eq) (add 681 (c754 s h eq) (add 687 (c755 s h eq) (add 688 (c1377 s h eq) (add 1011 (c1906 s h eq) (add 849 (c1757 s h eq) (add 508 (c1697 s h eq) (add 843 (c1875 s h eq) (add 417 (c472 s h eq) (add 495 (c473 s h eq) (add 507 (c474 s h eq) (add 585 (c476 s h eq) (add 405 (c698 s h eq) (add 0 (c1722 s h eq) (nil (present s))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1910 : Cut (present s) (2^491 ||| 2^508 ||| 2^843 ||| 2^1744) (2^1036 ||| 2^1024 ||| 2^1012 ||| 2^988 ||| 2^856 ||| 2^832 ||| 2^808 ||| 2^687 ||| 2^627 ||| 2^459 ||| 2^447) := propagate (add 495 (c700 s h eq) (add 844 (c617 s h eq) (add 699 (c602 s h eq) (add 681 (c600 s h eq) (add 1060 (c540 s h eq) (add 916 (c534 s h eq) (add 892 (c504 s h eq) (add 826 (c502 s h eq) (add 603 (c501 s h eq) (add 585 (c500 s h eq) (add 531 (c499 s h eq) (add 513 (c498 s h eq) (add 489 (c497 s h eq) (add 417 (c496 s h eq) (add 405 (c495 s h eq) (add 874 (c1323 s h eq) (add 976 (c1306 s h eq) (add 591 (c608 s h eq) (add 507 (c474 s h eq) (add 790 (c477 s h eq) (add 850 (c480 s h eq) (add 940 (c618 s h eq) (add 802 (c615 s h eq) (add 675 (c599 s h eq) (add 723 (c603 s h eq) (add 898 (c1700 s h eq) (add 639 (c1696 s h eq) (add 0 (c611 s h eq) (nil (present s)))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1911 : Cut (present s) (2^1744) (2^1749 ||| 2^1599 ||| 2^1569 ||| 2^988 ||| 2^939 ||| 2^801 ||| 2^725 ||| 2^677) := propagate (add 1653 (c1826 s h eq) (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 941 (c1903 s h eq) (add 689 (c1908 s h eq) (add 1581 (c1261 s h eq) (add 1605 (c1273 s h eq) (add 1743 (c1264 s h eq) (add 1035 (c1886 s h eq) (add 509 (c1907 s h eq) (add 683 (c1905 s h eq) (add 490 (c188 s h eq) (add 628 (c970 s h eq) (add 701 (c1896 s h eq) (add 592 (c770 s h eq) (add 629 (c683 s h eq) (add 593 (c631 s h eq) (add 591 (c608 s h eq) (add 831 (c559 s h eq) (add 833 (c512 s h eq) (add 491 (c1698 s h eq) (add 1641 (c1827 s h eq) (add 891 (c485 s h eq) (add 851 (c487 s h eq) (add 857 (c488 s h eq) (add 893 (c489 s h eq) (add 405 (c495 s h eq) (add 417 (c496 s h eq) (add 489 (c497 s h eq) (add 513 (c498 s h eq) (add 531 (c499 s h eq) (add 585 (c500 s h eq) (add 603 (c501 s h eq) (add 681 (c600 s h eq) (add 699 (c602 s h eq) (add 1011 (c1904 s h eq) (add 1557 (c1702 s h eq) (add 849 (c1757 s h eq) (add 459 (c386 s h eq) (add 1037 (c1439 s h eq) (add 1013 (c1701 s h eq) (add 855 (c277 s h eq) (add 447 (c596 s h eq) (add 627 (c598 s h eq) (add 687 (c601 s h eq) (add 808 (c604 s h eq) (add 856 (c610 s h eq) (add 1012 (c620 s h eq) (add 1024 (c621 s h eq) (add 1036 (c622 s h eq) (add 843 (c1699 s h eq) (add 495 (c700 s h eq) (add 832 (c616 s h eq) (add 508 (c1910 s h eq) (add 688 (c1697 s h eq) (add 507 (c1385 s h eq) (add 639 (c1388 s h eq) (add 723 (c1391 s h eq) (add 675 (c1389 s h eq) (add 0 (c1696 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1912 : Cut (present s) (2^677 ||| 2^1744) (2^941) := propagate (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 628 (c970 s h eq) (add 592 (c770 s h eq) (add 833 (c512 s h eq) (add 490 (c188 s h eq) (add 851 (c689 s h eq) (add 857 (c690 s h eq) (add 1013 (c732 s h eq) (add 688 (c1402 s h eq) (add 893 (c1881 s h eq) (add 508 (c1697 s h eq) (add 1037 (c1701 s h eq) (add 0 (c490 s h eq) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1913 : Cut (present s) (2^1744) (2^1749 ||| 2^1599 ||| 2^1569 ||| 2^988 ||| 2^939 ||| 2^725) := propagate (add 1653 (c1826 s h eq) (add 941 (c1903 s h eq) (add 677 (c1912 s h eq) (add 689 (c1908 s h eq) (add 509 (c1907 s h eq) (add 683 (c1905 s h eq) (add 490 (c188 s h eq) (add 628 (c970 s h eq) (add 701 (c1896 s h eq) (add 1605 (c1273 s h eq) (add 1743 (c1264 s h eq) (add 1581 (c1261 s h eq) (add 629 (c683 s h eq) (add 593 (c631 s h eq) (add 491 (c1698 s h eq) (add 1641 (c1827 s h eq) (add 801 (c1911 s h eq) (add 1557 (c1250 s h eq) (add 0 (c1702 s h eq) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1914 : Cut (present s) (2^1744) (2^1749 ||| 2^1600 ||| 2^1599 ||| 2^1569 ||| 2^988 ||| 2^939) := propagate (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 941 (c1903 s h eq) (add 1581 (c1261 s h eq) (add 1605 (c1273 s h eq) (add 1743 (c1264 s h eq) (add 1035 (c1886 s h eq) (add 628 (c970 s h eq) (add 592 (c770 s h eq) (add 490 (c188 s h eq) (add 725 (c1913 s h eq) (add 688 (c1377 s h eq) (add 801 (c1909 s h eq) (add 508 (c1697 s h eq) (add 0 (c464 s h eq) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1915 : Cut (present s) (2^1744) (2^1749 ||| 2^1600 ||| 2^1599 ||| 2^1569 ||| 2^988) := propagate (add 1653 (c1826 s h eq) (add 1605 (c1273 s h eq) (add 1743 (c1264 s h eq) (add 1581 (c1261 s h eq) (add 939 (c1914 s h eq) (add 1557 (c381 s h eq) (add 1641 (c625 s h eq) (add 0 (c1702 s h eq) (nil (present s)))))))))) (by decide +kernel)
include s h eq in
private theorem c1916 : Cut (present s) (2^1749) 0 := propagate (add 1011 (c563 s h eq) (add 0 (c1510 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1917 : Cut (present s) (2^1599 ||| 2^1744) (2^941 ||| 2^725 ||| 2^688) := propagate (add 724 (c1718 s h eq) (add 682 (c1769 s h eq) (add 700 (c1717 s h eq) (add 676 (c1843 s h eq) (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 592 (c770 s h eq) (add 628 (c970 s h eq) (add 490 (c188 s h eq) (add 508 (c1697 s h eq) (add 1037 (c490 s h eq) (add 689 (c462 s h eq) (add 893 (c1881 s h eq) (add 1013 (c268 s h eq) (add 851 (c250 s h eq) (add 509 (c1907 s h eq) (add 683 (c1905 s h eq) (add 701 (c1896 s h eq) (add 629 (c683 s h eq) (add 593 (c631 s h eq) (add 833 (c512 s h eq) (add 677 (c1912 s h eq) (add 857 (c1701 s h eq) (add 491 (c1698 s h eq) (add 0 (c488 s h eq) (nil (present s))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1918 : Cut (present s) (2^1599 ||| 2^1744) (2^939 ||| 2^725 ||| 2^688) := propagate (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 1035 (c248 s h eq) (add 1011 (c247 s h eq) (add 849 (c245 s h eq) (add 801 (c243 s h eq) (add 628 (c970 s h eq) (add 592 (c770 s h eq) (add 831 (c559 s h eq) (add 490 (c188 s h eq) (add 508 (c1697 s h eq) (add 941 (c1917 s h eq) (add 843 (c1528 s h eq) (add 0 (c575 s h eq) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1919 : Cut (present s) (2^1599 ||| 2^1744) (2^939 ||| 2^725) := propagate (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 723 (c1158 s h eq) (add 603 (c1153 s h eq) (add 585 (c1152 s h eq) (add 531 (c1151 s h eq) (add 1013 (c268 s h eq) (add 495 (c254 s h eq) (add 447 (c253 s h eq) (add 417 (c252 s h eq) (add 405 (c251 s h eq) (add 851 (c250 s h eq) (add 1035 (c248 s h eq) (add 1011 (c247 s h eq) (add 849 (c245 s h eq) (add 801 (c243 s h eq) (add 509 (c1907 s h eq) (add 683 (c1905 s h eq) (add 490 (c188 s h eq) (add 628 (c970 s h eq) (add 701 (c1896 s h eq) (add 629 (c683 s h eq) (add 593 (c631 s h eq) (add 591 (c608 s h eq) (add 831 (c559 s h eq) (add 833 (c512 s h eq) (add 688 (c1918 s h eq) (add 689 (c1375 s h eq) (add 1037 (c1380 s h eq) (add 507 (c1385 s h eq) (add 627 (c1387 s h eq) (add 639 (c1388 s h eq) (add 687 (c1390 s h eq) (add 513 (c1404 s h eq) (add 681 (c1408 s h eq) (add 699 (c1409 s h eq) (add 677 (c1402 s h eq) (add 491 (c1698 s h eq) (add 857 (c488 s h eq) (add 893 (c489 s h eq) (add 489 (c497 s h eq) (add 675 (c1389 s h eq) (add 941 (c1701 s h eq) (add 459 (c1696 s h eq) (add 843 (c1528 s h eq) (add 0 (c699 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1920 : Cut (present s) (2^1599 ||| 2^1744) (2^1600 ||| 2^939) := propagate (add 801 (c243 s h eq) (add 1035 (c248 s h eq) (add 725 (c1919 s h eq) (add 941 (c742 s h eq) (add 0 (c1909 s h eq) (nil (present s))))))) (by decide +kernel)
include s h eq in
private theorem c1921 : Cut (present s) (2^725 ||| 2^1744) (2^1600 ||| 2^1035 ||| 2^939 ||| 2^801) := propagate (add 941 (c742 s h eq) (add 0 (c1909 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1922 : Cut (present s) (2^1744) (2^941 ||| 2^725 ||| 2^491) := propagate (add 509 (c1907 s h eq) (add 683 (c1905 s h eq) (add 490 (c188 s h eq) (add 628 (c970 s h eq) (add 701 (c1896 s h eq) (add 629 (c683 s h eq) (add 593 (c631 s h eq) (add 689 (c1908 s h eq) (add 677 (c1912 s h eq) (add 0 (c1698 s h eq) (nil (present s)))))))))))) (by decide +kernel)
include s h eq in
private theorem c1923 : Cut (present s) (2^1744) (2^1600 ||| 2^988 ||| 2^939) := propagate (add 1749 (c1916 s h eq) (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 509 (c1907 s h eq) (add 683 (c1905 s h eq) (add 490 (c188 s h eq) (add 628 (c970 s h eq) (add 701 (c1896 s h eq) (add 592 (c770 s h eq) (add 629 (c683 s h eq) (add 593 (c631 s h eq) (add 1599 (c1920 s h eq) (add 1569 (c1915 s h eq) (add 491 (c491 s h eq) (add 801 (c655 s h eq) (add 1035 (c659 s h eq) (add 725 (c1921 s h eq) (add 941 (c1922 s h eq) (add 689 (c429 s h eq) (add 849 (c576 s h eq) (add 677 (c1698 s h eq) (add 1011 (c723 s h eq) (add 688 (c1402 s h eq) (add 843 (c1460 s h eq) (add 508 (c1697 s h eq) (add 0 (c575 s h eq) (nil (present s)))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1924 : Cut (present s) (2^1744) (2^1600 ||| 2^988) := propagate (add 1749 (c1916 s h eq) (add 939 (c1923 s h eq) (add 1599 (c246 s h eq) (add 1569 (c623 s h eq) (add 0 (c1915 s h eq) (nil (present s))))))) (by decide +kernel)
include s h eq in
private theorem c1925 : Cut (present s) (2^1582) 0 := propagate (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 490 (c185 s h eq) (add 508 (c469 s h eq) (add 491 (c493 s h eq) (add 629 (c680 s h eq) (add 677 (c691 s h eq) (add 725 (c743 s h eq) (add 592 (c765 s h eq) (add 628 (c927 s h eq) (add 941 (c1299 s h eq) (add 688 (c1697 s h eq) (add 701 (c1896 s h eq) (add 689 (c1908 s h eq) (add 509 (c1371 s h eq) (add 593 (c1372 s h eq) (add 683 (c1374 s h eq) (add 0 (c1698 s h eq) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1926 : Cut (present s) (2^939 ||| 2^1600) (2^1569) := propagate (add 1653 (c1826 s h eq) (add 1749 (c1916 s h eq) (add 1605 (c368 s h eq) (add 1599 (c367 s h eq) (add 1581 (c211 s h eq) (add 1743 (c339 s h eq) (add 1557 (c381 s h eq) (add 1641 (c625 s h eq) (add 0 (c1702 s h eq) (nil (present s))))))))))) (by decide +kernel)
include s h eq in
private theorem c1927 : Cut (present s) (2^1600 ||| 2^1641) (2^939) := propagate (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 1035 (c1119 s h eq) (add 592 (c766 s h eq) (add 1011 (c382 s h eq) (add 1013 (c366 s h eq) (add 851 (c365 s h eq) (add 833 (c364 s h eq) (add 849 (c363 s h eq) (add 831 (c362 s h eq) (add 490 (c183 s h eq) (add 508 (c654 s h eq) (add 801 (c817 s h eq) (add 688 (c1398 s h eq) (add 628 (c1697 s h eq) (add 857 (c924 s h eq) (add 941 (c925 s h eq) (add 1037 (c1445 s h eq) (add 843 (c1081 s h eq) (add 893 (c1701 s h eq) (add 855 (c275 s h eq) (add 891 (c1031 s h eq) (add 0 (c1699 s h eq) (nil (present s))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1928 : Cut (present s) (2^490 ||| 2^1600) (2^941 ||| 2^939 ||| 2^893 ||| 2^843 ||| 2^801) := propagate (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 1035 (c1119 s h eq) (add 1011 (c382 s h eq) (add 1013 (c366 s h eq) (add 851 (c365 s h eq) (add 833 (c364 s h eq) (add 849 (c363 s h eq) (add 831 (c362 s h eq) (add 857 (c180 s h eq) (add 891 (c195 s h eq) (add 1037 (c1701 s h eq) (add 855 (c1699 s h eq) (add 0 (c278 s h eq) (nil (present s)))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1929 : Cut (present s) (2^1600) (2^941 ||| 2^939 ||| 2^843 ||| 2^801 ||| 2^688 ||| 2^628) := propagate (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 592 (c766 s h eq) (add 893 (c1881 s h eq) (add 1035 (c1119 s h eq) (add 1011 (c382 s h eq) (add 1013 (c366 s h eq) (add 851 (c365 s h eq) (add 833 (c364 s h eq) (add 849 (c363 s h eq) (add 831 (c362 s h eq) (add 490 (c1928 s h eq) (add 508 (c1697 s h eq) (add 891 (c465 s h eq) (add 1037 (c490 s h eq) (add 855 (c1699 s h eq) (add 857 (c1701 s h eq) (add 0 (c274 s h eq) (nil (present s)))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1930 : Cut (present s) (2^508 ||| 2^1600 ||| 2^1743) (2^941 ||| 2^893) := propagate (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 689 (c1908 s h eq) (add 683 (c310 s h eq) (add 629 (c309 s h eq) (add 1013 (c366 s h eq) (add 851 (c365 s h eq) (add 833 (c364 s h eq) (add 593 (c361 s h eq) (add 509 (c460 s h eq) (add 701 (c463 s h eq) (add 1037 (c490 s h eq) (add 857 (c1701 s h eq) (add 491 (c488 s h eq) (add 677 (c690 s h eq) (add 725 (c740 s h eq) (add 0 (c1698 s h eq) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1931 : Cut (present s) (2^1600 ||| 2^1743) (2^941 ||| 2^939 ||| 2^801 ||| 2^688) := propagate (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 628 (c966 s h eq) (add 592 (c766 s h eq) (add 1013 (c366 s h eq) (add 851 (c365 s h eq) (add 833 (c364 s h eq) (add 893 (c1881 s h eq) (add 843 (c1929 s h eq) (add 508 (c1930 s h eq) (add 490 (c1697 s h eq) (add 857 (c180 s h eq) (add 1037 (c413 s h eq) (add 0 (c1701 s h eq) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1932 : Cut (present s) (2^688 ||| 2^1600 ||| 2^1743) (2^689) := propagate (add 723 (c422 s h eq) (add 699 (c421 s h eq) (add 603 (c321 s h eq) (add 489 (c317 s h eq) (add 459 (c316 s h eq) (add 417 (c314 s h eq) (add 683 (c310 s h eq) (add 629 (c309 s h eq) (add 591 (c373 s h eq) (add 531 (c372 s h eq) (add 495 (c371 s h eq) (add 447 (c370 s h eq) (add 405 (c369 s h eq) (add 593 (c361 s h eq) (add 509 (c1371 s h eq) (add 701 (c1376 s h eq) (add 725 (c1377 s h eq) (add 507 (c1385 s h eq) (add 627 (c1387 s h eq) (add 639 (c1388 s h eq) (add 687 (c1390 s h eq) (add 513 (c1404 s h eq) (add 585 (c1406 s h eq) (add 681 (c1408 s h eq) (add 677 (c1399 s h eq) (add 675 (c1696 s h eq) (add 491 (c1698 s h eq) (add 0 (c1389 s h eq) (nil (present s)))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1933 : Cut (present s) (2^1600 ||| 2^1743) (2^941 ||| 2^939) := propagate (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 628 (c966 s h eq) (add 592 (c766 s h eq) (add 1013 (c366 s h eq) (add 851 (c365 s h eq) (add 833 (c364 s h eq) (add 689 (c1908 s h eq) (add 688 (c1932 s h eq) (add 893 (c1881 s h eq) (add 801 (c1931 s h eq) (add 508 (c1930 s h eq) (add 1037 (c981 s h eq) (add 490 (c1697 s h eq) (add 857 (c1701 s h eq) (add 0 (c180 s h eq) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1934 : Cut (present s) (2^1600 ||| 2^1743) (2^988 ||| 2^939) := propagate (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 976 (c1303 s h eq) (add 1035 (c1119 s h eq) (add 592 (c766 s h eq) (add 940 (c405 s h eq) (add 916 (c404 s h eq) (add 1011 (c382 s h eq) (add 874 (c379 s h eq) (add 832 (c378 s h eq) (add 808 (c377 s h eq) (add 802 (c376 s h eq) (add 790 (c375 s h eq) (add 849 (c363 s h eq) (add 831 (c362 s h eq) (add 628 (c966 s h eq) (add 898 (c403 s h eq) (add 941 (c1933 s h eq) (add 689 (c429 s h eq) (add 801 (c573 s h eq) (add 850 (c583 s h eq) (add 856 (c584 s h eq) (add 892 (c586 s h eq) (add 1024 (c591 s h eq) (add 1036 (c592 s h eq) (add 1060 (c593 s h eq) (add 843 (c1528 s h eq) (add 688 (c1932 s h eq) (add 844 (c617 s h eq) (add 508 (c575 s h eq) (add 1012 (c1300 s h eq) (add 490 (c1697 s h eq) (add 826 (c1700 s h eq) (add 0 (c193 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1935 : Cut (present s) (2^1581 ||| 2^1600) 0 := propagate (add 1781 (c397 s h eq) (add 1751 (c396 s h eq) (add 1739 (c395 s h eq) (add 1649 (c394 s h eq) (add 1613 (c393 s h eq) (add 1601 (c391 s h eq) (add 1571 (c224 s h eq) (add 1577 (c225 s h eq) (add 1655 (c231 s h eq) (add 1661 (c232 s h eq) (add 0 (c1808 s h eq) (nil (present s))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1936 : Cut (present s) (2^1557 ||| 2^1600) (2^941 ||| 2^939 ||| 2^801 ||| 2^688 ||| 2^628) := propagate (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 689 (c1908 s h eq) (add 592 (c766 s h eq) (add 1013 (c366 s h eq) (add 851 (c365 s h eq) (add 833 (c364 s h eq) (add 593 (c361 s h eq) (add 893 (c1881 s h eq) (add 843 (c1929 s h eq) (add 683 (c264 s h eq) (add 629 (c399 s h eq) (add 1037 (c868 s h eq) (add 857 (c1701 s h eq) (add 491 (c488 s h eq) (add 677 (c690 s h eq) (add 725 (c740 s h eq) (add 509 (c991 s h eq) (add 701 (c1122 s h eq) (add 0 (c1698 s h eq) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1937 : Cut (present s) (2^1557 ||| 2^1600) (2^941 ||| 2^939 ||| 2^801 ||| 2^688) := propagate (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 1035 (c1119 s h eq) (add 1011 (c382 s h eq) (add 1013 (c366 s h eq) (add 851 (c365 s h eq) (add 833 (c364 s h eq) (add 849 (c363 s h eq) (add 831 (c362 s h eq) (add 628 (c1936 s h eq) (add 857 (c924 s h eq) (add 1037 (c1445 s h eq) (add 843 (c1081 s h eq) (add 893 (c1701 s h eq) (add 855 (c275 s h eq) (add 891 (c1031 s h eq) (add 0 (c1699 s h eq) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1938 : Cut (present s) (2^628 ||| 2^701 ||| 2^1557 ||| 2^1600) (2^681 ||| 2^585 ||| 2^513 ||| 2^507 ||| 2^417) := propagate (add 687 (c1115 s h eq) (add 723 (c1095 s h eq) (add 639 (c943 s h eq) (add 627 (c942 s h eq) (add 603 (c388 s h eq) (add 459 (c386 s h eq) (add 591 (c373 s h eq) (add 531 (c372 s h eq) (add 495 (c371 s h eq) (add 447 (c370 s h eq) (add 405 (c369 s h eq) (add 489 (c1126 s h eq) (add 699 (c1136 s h eq) (add 675 (c1133 s h eq) (add 0 (c1696 s h eq) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1939 : Cut (present s) (2^1557 ||| 2^1600) (2^941 ||| 2^939 ||| 2^688) := propagate (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 689 (c1908 s h eq) (add 603 (c388 s h eq) (add 459 (c386 s h eq) (add 592 (c766 s h eq) (add 591 (c373 s h eq) (add 531 (c372 s h eq) (add 495 (c371 s h eq) (add 447 (c370 s h eq) (add 405 (c369 s h eq) (add 1013 (c366 s h eq) (add 851 (c365 s h eq) (add 833 (c364 s h eq) (add 593 (c361 s h eq) (add 801 (c1937 s h eq) (add 508 (c464 s h eq) (add 1037 (c981 s h eq) (add 509 (c987 s h eq) (add 417 (c1020 s h eq) (add 507 (c1252 s h eq) (add 585 (c1253 s h eq) (add 681 (c1267 s h eq) (add 490 (c380 s h eq) (add 491 (c1250 s h eq) (add 628 (c1697 s h eq) (add 629 (c918 s h eq) (add 683 (c919 s h eq) (add 725 (c921 s h eq) (add 857 (c924 s h eq) (add 627 (c942 s h eq) (add 639 (c943 s h eq) (add 723 (c1095 s h eq) (add 687 (c1115 s h eq) (add 893 (c1701 s h eq) (add 513 (c1118 s h eq) (add 701 (c1938 s h eq) (add 677 (c1698 s h eq) (add 675 (c419 s h eq) (add 699 (c1094 s h eq) (add 489 (c1114 s h eq) (add 0 (c1696 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1940 : Cut (present s) (2^491 ||| 2^1600) (2^1037 ||| 2^941) := propagate (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 1013 (c366 s h eq) (add 851 (c365 s h eq) (add 833 (c364 s h eq) (add 857 (c488 s h eq) (add 893 (c489 s h eq) (add 0 (c1701 s h eq) (nil (present s)))))))))) (by decide +kernel)
include s h eq in
private theorem c1941 : Cut (present s) (2^1557 ||| 2^1600) (2^941 ||| 2^939) := propagate (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 603 (c388 s h eq) (add 459 (c386 s h eq) (add 591 (c373 s h eq) (add 531 (c372 s h eq) (add 495 (c371 s h eq) (add 447 (c370 s h eq) (add 405 (c369 s h eq) (add 1013 (c366 s h eq) (add 851 (c365 s h eq) (add 833 (c364 s h eq) (add 593 (c361 s h eq) (add 689 (c1908 s h eq) (add 688 (c1939 s h eq) (add 509 (c1371 s h eq) (add 629 (c1373 s h eq) (add 683 (c1374 s h eq) (add 701 (c1376 s h eq) (add 725 (c1377 s h eq) (add 1037 (c1380 s h eq) (add 507 (c1385 s h eq) (add 627 (c1387 s h eq) (add 639 (c1388 s h eq) (add 687 (c1390 s h eq) (add 723 (c1391 s h eq) (add 513 (c1404 s h eq) (add 585 (c1406 s h eq) (add 681 (c1408 s h eq) (add 699 (c1409 s h eq) (add 491 (c1940 s h eq) (add 677 (c1698 s h eq) (add 675 (c419 s h eq) (add 857 (c690 s h eq) (add 489 (c1403 s h eq) (add 893 (c1701 s h eq) (add 417 (c1696 s h eq) (add 0 (c1032 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1942 : Cut (present s) (2^1600) (2^1569 ||| 2^988) := propagate (add 1653 (c1826 s h eq) (add 1749 (c1916 s h eq) (add 1581 (c1935 s h eq) (add 1035 (c1119 s h eq) (add 1011 (c382 s h eq) (add 1605 (c368 s h eq) (add 1599 (c367 s h eq) (add 849 (c363 s h eq) (add 831 (c362 s h eq) (add 939 (c1926 s h eq) (add 1641 (c1927 s h eq) (add 1743 (c1934 s h eq) (add 1557 (c1702 s h eq) (add 941 (c1941 s h eq) (add 801 (c573 s h eq) (add 843 (c1528 s h eq) (add 0 (c400 s h eq) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1943 : Cut (present s) (2^1600) (2^988) := propagate (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 593 (c361 s h eq) (add 849 (c363 s h eq) (add 1011 (c382 s h eq) (add 592 (c766 s h eq) (add 1035 (c1119 s h eq) (add 1569 (c1942 s h eq) (add 490 (c182 s h eq) (add 491 (c491 s h eq) (add 843 (c1460 s h eq) (add 683 (c264 s h eq) (add 689 (c265 s h eq) (add 629 (c399 s h eq) (add 628 (c1081 s h eq) (add 508 (c656 s h eq) (add 509 (c799 s h eq) (add 701 (c1896 s h eq) (add 688 (c1697 s h eq) (add 725 (c1377 s h eq) (add 677 (c1397 s h eq) (add 0 (c1698 s h eq) (nil (present s)))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1944 : Cut (present s) (2^688 ||| 2^843 ||| 2^1569) 0 := propagate (add 509 (c799 s h eq) (add 689 (c265 s h eq) (add 683 (c264 s h eq) (add 491 (c491 s h eq) (add 593 (c1372 s h eq) (add 629 (c1373 s h eq) (add 701 (c1376 s h eq) (add 725 (c1377 s h eq) (add 677 (c1397 s h eq) (add 0 (c1698 s h eq) (nil (present s)))))))))))) (by decide +kernel)
include s h eq in
private theorem c1945 : Cut (present s) (2^701 ||| 2^1569) (2^1037 ||| 2^941) := propagate (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 893 (c784 s h eq) (add 857 (c783 s h eq) (add 490 (c182 s h eq) (add 1013 (c360 s h eq) (add 851 (c1121 s h eq) (add 628 (c1896 s h eq) (add 833 (c1701 s h eq) (add 0 (c923 s h eq) (nil (present s)))))))))))) (by decide +kernel)
include s h eq in
private theorem c1946 : Cut (present s) (2^593 ||| 2^843 ||| 2^1558 ||| 2^1569) 0 := propagate (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 941 (c267 s h eq) (add 1037 (c800 s h eq) (add 893 (c784 s h eq) (add 857 (c783 s h eq) (add 1013 (c355 s h eq) (add 851 (c628 s h eq) (add 833 (c644 s h eq) (add 0 (c1701 s h eq) (nil (present s)))))))))))) (by decide +kernel)
include s h eq in
private theorem c1947 : Cut (present s) (2^629) (2^988 ||| 2^941) := propagate (add 1582 (c1925 s h eq) (add 1600 (c1943 s h eq) (add 1744 (c1924 s h eq) (add 1558 (c1901 s h eq) (add 1035 (c525 s h eq) (add 939 (c196 s h eq) (add 851 (c676 s h eq) (add 628 (c918 s h eq) (add 0 (c1898 s h eq) (nil (present s))))))))))) (by decide +kernel)
include s h eq in
private theorem c1948 : Cut (present s) (2^592 ||| 2^843 ||| 2^1558 ||| 2^1569) (2^851) := propagate (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 941 (c267 s h eq) (add 1037 (c800 s h eq) (add 893 (c784 s h eq) (add 857 (c783 s h eq) (add 1013 (c776 s h eq) (add 833 (c774 s h eq) (add 0 (c1701 s h eq) (nil (present s))))))))))) (by decide +kernel)
include s h eq in
private theorem c1949 : Cut (present s) (2^843 ||| 2^1558 ||| 2^1569) (2^851) := propagate (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 688 (c1944 s h eq) (add 508 (c656 s h eq) (add 941 (c267 s h eq) (add 1037 (c800 s h eq) (add 893 (c784 s h eq) (add 857 (c783 s h eq) (add 490 (c182 s h eq) (add 592 (c1948 s h eq) (add 628 (c1697 s h eq) (add 833 (c923 s h eq) (add 1013 (c926 s h eq) (add 0 (c1701 s h eq) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1950 : Cut (present s) (2^843 ||| 2^1569) (2^988) := propagate (add 1582 (c1925 s h eq) (add 491 (c491 s h eq) (add 1600 (c1943 s h eq) (add 1744 (c1924 s h eq) (add 1558 (c1901 s h eq) (add 683 (c264 s h eq) (add 689 (c265 s h eq) (add 1037 (c800 s h eq) (add 941 (c267 s h eq) (add 509 (c799 s h eq) (add 701 (c1945 s h eq) (add 593 (c1946 s h eq) (add 629 (c1947 s h eq) (add 851 (c1949 s h eq) (add 677 (c689 s h eq) (add 725 (c739 s h eq) (add 0 (c1698 s h eq) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1951 : Cut (present s) (2^851) (2^689 ||| 2^677 ||| 2^629 ||| 2^491) := propagate (add 593 (c628 s h eq) (add 725 (c739 s h eq) (add 683 (c889 s h eq) (add 509 (c990 s h eq) (add 701 (c1121 s h eq) (add 0 (c1698 s h eq) (nil (present s)))))))) (by decide +kernel)
include s h eq in
private theorem c1952 : Cut (present s) (2^683 ||| 2^1569) (2^941 ||| 2^851) := propagate (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 893 (c784 s h eq) (add 857 (c783 s h eq) (add 1013 (c358 s h eq) (add 833 (c888 s h eq) (add 1037 (c892 s h eq) (add 0 (c1701 s h eq) (nil (present s)))))))))) (by decide +kernel)
include s h eq in
private theorem c1953 : Cut (present s) (2^593 ||| 2^1558 ||| 2^1569) (2^941 ||| 2^851 ||| 2^843) := propagate (add 857 (c783 s h eq) (add 1035 (c525 s h eq) (add 1011 (c350 s h eq) (add 833 (c644 s h eq) (add 849 (c1460 s h eq) (add 0 (c1757 s h eq) (nil (present s)))))))) (by decide +kernel)
include s h eq in
private theorem c1954 : Cut (present s) (2^509 ||| 2^1558 ||| 2^1569) (2^941 ||| 2^851) := propagate (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 893 (c784 s h eq) (add 857 (c783 s h eq) (add 490 (c182 s h eq) (add 1013 (c354 s h eq) (add 508 (c460 s h eq) (add 1037 (c992 s h eq) (add 688 (c1371 s h eq) (add 833 (c1701 s h eq) (add 628 (c923 s h eq) (add 592 (c774 s h eq) (add 0 (c1697 s h eq) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1955 : Cut (present s) (2^725 ||| 2^1569) 0 := propagate (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 459 (c1490 s h eq) (add 531 (c1221 s h eq) (add 495 (c788 s h eq) (add 447 (c786 s h eq) (add 417 (c785 s h eq) (add 405 (c729 s h eq) (add 490 (c182 s h eq) (add 627 (c751 s h eq) (add 681 (c754 s h eq) (add 687 (c755 s h eq) (add 592 (c762 s h eq) (add 628 (c921 s h eq) (add 688 (c1377 s h eq) (add 508 (c1697 s h eq) (add 507 (c474 s h eq) (add 585 (c476 s h eq) (add 0 (c1722 s h eq) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1956 : Cut (present s) (2^683 ||| 2^1569) (2^851) := propagate (add 941 (c891 s h eq) (add 0 (c1952 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1957 : Cut (present s) (2^701 ||| 2^1569) (2^1035 ||| 2^843) := propagate (add 1011 (c353 s h eq) (add 849 (c802 s h eq) (add 0 (c1460 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c1958 : Cut (present s) (2^1558 ||| 2^1569) (2^843 ||| 2^689 ||| 2^677 ||| 2^629 ||| 2^509) := propagate (add 1035 (c525 s h eq) (add 701 (c1957 s h eq) (add 725 (c1955 s h eq) (add 491 (c491 s h eq) (add 851 (c1951 s h eq) (add 683 (c1956 s h eq) (add 593 (c1698 s h eq) (add 1011 (c350 s h eq) (add 941 (c1953 s h eq) (add 849 (c1460 s h eq) (add 0 (c576 s h eq) (nil (present s))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1959 : Cut (present s) (2^629) (2^988) := propagate (add 1582 (c1925 s h eq) (add 1600 (c1943 s h eq) (add 1744 (c1924 s h eq) (add 1558 (c1901 s h eq) (add 1035 (c525 s h eq) (add 939 (c196 s h eq) (add 851 (c676 s h eq) (add 941 (c679 s h eq) (add 628 (c918 s h eq) (add 0 (c1898 s h eq) (nil (present s)))))))))))) (by decide +kernel)
include s h eq in
private theorem c1960 : Cut (present s) (2^1569) (2^988 ||| 2^689 ||| 2^677) := propagate (add 1582 (c1925 s h eq) (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 843 (c1950 s h eq) (add 491 (c491 s h eq) (add 490 (c182 s h eq) (add 629 (c1959 s h eq) (add 1600 (c1943 s h eq) (add 1744 (c1924 s h eq) (add 1558 (c1901 s h eq) (add 851 (c1951 s h eq) (add 509 (c1958 s h eq) (add 508 (c460 s h eq) (add 688 (c1371 s h eq) (add 941 (c1954 s h eq) (add 628 (c925 s h eq) (add 592 (c775 s h eq) (add 0 (c1697 s h eq) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1961 : Cut (present s) (2^689) 0 := propagate (add 941 (c429 s h eq) (add 0 (c1908 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1962 : Cut (present s) (2^941 ||| 2^1569) (2^988) := propagate (add 1582 (c1925 s h eq) (add 843 (c1950 s h eq) (add 874 (c1320 s h eq) (add 826 (c791 s h eq) (add 802 (c790 s h eq) (add 801 (c655 s h eq) (add 831 (c548 s h eq) (add 1600 (c1943 s h eq) (add 1744 (c1924 s h eq) (add 1558 (c1901 s h eq) (add 1035 (c525 s h eq) (add 916 (c345 s h eq) (add 790 (c202 s h eq) (add 939 (c196 s h eq) (add 849 (c576 s h eq) (add 832 (c581 s h eq) (add 850 (c583 s h eq) (add 856 (c584 s h eq) (add 892 (c586 s h eq) (add 898 (c587 s h eq) (add 940 (c589 s h eq) (add 1024 (c591 s h eq) (add 1036 (c592 s h eq) (add 1060 (c593 s h eq) (add 1011 (c1528 s h eq) (add 808 (c719 s h eq) (add 976 (c1309 s h eq) (add 1012 (c1311 s h eq) (add 844 (c1308 s h eq) (add 0 (c1700 s h eq) (nil (present s)))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1963 : Cut (present s) (2^677 ||| 2^1011 ||| 2^1569) (2^941) := propagate (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 688 (c1397 s h eq) (add 851 (c689 s h eq) (add 675 (c419 s h eq) (add 459 (c1490 s h eq) (add 699 (c1224 s h eq) (add 603 (c1222 s h eq) (add 531 (c1221 s h eq) (add 495 (c788 s h eq) (add 489 (c787 s h eq) (add 447 (c786 s h eq) (add 417 (c785 s h eq) (add 893 (c784 s h eq) (add 857 (c783 s h eq) (add 405 (c729 s h eq) (add 490 (c182 s h eq) (add 507 (c569 s h eq) (add 585 (c571 s h eq) (add 1013 (c595 s h eq) (add 627 (c706 s h eq) (add 681 (c707 s h eq) (add 687 (c708 s h eq) (add 592 (c781 s h eq) (add 628 (c941 s h eq) (add 1037 (c985 s h eq) (add 591 (c705 s h eq) (add 508 (c1697 s h eq) (add 833 (c1701 s h eq) (add 513 (c475 s h eq) (add 723 (c710 s h eq) (add 639 (c711 s h eq) (add 0 (c1696 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1964 : Cut (present s) (2^1569) (2^988) := propagate (add 1582 (c1925 s h eq) (add 689 (c1961 s h eq) (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 1600 (c1943 s h eq) (add 1744 (c1924 s h eq) (add 1558 (c1901 s h eq) (add 1035 (c525 s h eq) (add 490 (c182 s h eq) (add 857 (c783 s h eq) (add 843 (c1950 s h eq) (add 677 (c1960 s h eq) (add 851 (c689 s h eq) (add 688 (c1397 s h eq) (add 941 (c1962 s h eq) (add 1011 (c1963 s h eq) (add 849 (c1460 s h eq) (add 592 (c801 s h eq) (add 833 (c1757 s h eq) (add 628 (c923 s h eq) (add 508 (c696 s h eq) (add 0 (c1697 s h eq) (nil (present s)))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1965 : Cut (present s) (2^677 ||| 2^833) (2^1641 ||| 2^988) := propagate (add 1582 (c1925 s h eq) (add 1653 (c1826 s h eq) (add 1749 (c1916 s h eq) (add 1600 (c1943 s h eq) (add 1744 (c1924 s h eq) (add 1558 (c1901 s h eq) (add 1581 (c208 s h eq) (add 1605 (c280 s h eq) (add 1569 (c1964 s h eq) (add 1557 (c198 s h eq) (add 1599 (c249 s h eq) (add 1743 (c312 s h eq) (add 0 (c1702 s h eq) (nil (present s))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1966 : Cut (present s) (2^677) (2^988 ||| 2^941 ||| 2^688 ||| 2^628 ||| 2^592 ||| 2^490) := propagate (add 1582 (c1925 s h eq) (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 1653 (c1826 s h eq) (add 1749 (c1916 s h eq) (add 1600 (c1943 s h eq) (add 1744 (c1924 s h eq) (add 1558 (c1901 s h eq) (add 1581 (c208 s h eq) (add 1605 (c280 s h eq) (add 857 (c690 s h eq) (add 851 (c689 s h eq) (add 1569 (c1964 s h eq) (add 1557 (c198 s h eq) (add 508 (c1697 s h eq) (add 893 (c1881 s h eq) (add 1037 (c490 s h eq) (add 1641 (c654 s h eq) (add 833 (c1965 s h eq) (add 1013 (c1701 s h eq) (add 1599 (c268 s h eq) (add 1743 (c357 s h eq) (add 0 (c1702 s h eq) (nil (present s))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1967 : Cut (present s) (2^592 ||| 2^677) (2^988 ||| 2^941) := propagate (add 1582 (c1925 s h eq) (add 1653 (c1826 s h eq) (add 1749 (c1916 s h eq) (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 1600 (c1943 s h eq) (add 1744 (c1924 s h eq) (add 1558 (c1901 s h eq) (add 1581 (c208 s h eq) (add 1605 (c280 s h eq) (add 857 (c690 s h eq) (add 851 (c689 s h eq) (add 1569 (c1964 s h eq) (add 1557 (c198 s h eq) (add 1599 (c764 s h eq) (add 1013 (c776 s h eq) (add 1743 (c777 s h eq) (add 833 (c774 s h eq) (add 1641 (c1702 s h eq) (add 1037 (c832 s h eq) (add 893 (c840 s h eq) (add 0 (c1701 s h eq) (nil (present s)))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1968 : Cut (present s) (2^677 ||| 2^688) (2^988 ||| 2^941) := propagate (add 1582 (c1925 s h eq) (add 1653 (c1826 s h eq) (add 1749 (c1916 s h eq) (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 1600 (c1943 s h eq) (add 1744 (c1924 s h eq) (add 1558 (c1901 s h eq) (add 1581 (c208 s h eq) (add 1605 (c280 s h eq) (add 857 (c690 s h eq) (add 851 (c689 s h eq) (add 675 (c419 s h eq) (add 1569 (c1964 s h eq) (add 1557 (c198 s h eq) (add 405 (c1378 s h eq) (add 447 (c1379 s h eq) (add 1037 (c1380 s h eq) (add 495 (c1384 s h eq) (add 507 (c1385 s h eq) (add 591 (c1386 s h eq) (add 627 (c1387 s h eq) (add 639 (c1388 s h eq) (add 687 (c1390 s h eq) (add 723 (c1391 s h eq) (add 1641 (c1398 s h eq) (add 513 (c1404 s h eq) (add 585 (c1406 s h eq) (add 681 (c1408 s h eq) (add 699 (c1409 s h eq) (add 531 (c1405 s h eq) (add 603 (c1407 s h eq) (add 1743 (c1399 s h eq) (add 489 (c1403 s h eq) (add 833 (c1965 s h eq) (add 1599 (c1702 s h eq) (add 417 (c252 s h eq) (add 1013 (c268 s h eq) (add 459 (c1696 s h eq) (add 893 (c1701 s h eq) (add 0 (c1033 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1969 : Cut (present s) (2^677) (2^988 ||| 2^941 ||| 2^628) := propagate (add 1582 (c1925 s h eq) (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 1653 (c1826 s h eq) (add 1749 (c1916 s h eq) (add 688 (c1968 s h eq) (add 592 (c1967 s h eq) (add 1600 (c1943 s h eq) (add 1744 (c1924 s h eq) (add 1558 (c1901 s h eq) (add 1581 (c208 s h eq) (add 1605 (c280 s h eq) (add 857 (c690 s h eq) (add 851 (c689 s h eq) (add 1569 (c1964 s h eq) (add 1557 (c198 s h eq) (add 490 (c1966 s h eq) (add 893 (c1881 s h eq) (add 1641 (c183 s h eq) (add 1037 (c269 s h eq) (add 833 (c1965 s h eq) (add 1013 (c1701 s h eq) (add 1599 (c268 s h eq) (add 1743 (c357 s h eq) (add 0 (c1702 s h eq) (nil (present s))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1970 : Cut (present s) (2^677) (2^988 ||| 2^941) := propagate (add 1582 (c1925 s h eq) (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 1653 (c1826 s h eq) (add 1749 (c1916 s h eq) (add 1569 (c1964 s h eq) (add 1600 (c1943 s h eq) (add 1744 (c1924 s h eq) (add 1558 (c1901 s h eq) (add 1557 (c198 s h eq) (add 851 (c689 s h eq) (add 857 (c690 s h eq) (add 1605 (c280 s h eq) (add 1581 (c208 s h eq) (add 628 (c1969 s h eq) (add 833 (c923 s h eq) (add 1013 (c926 s h eq) (add 1743 (c966 s h eq) (add 1037 (c1445 s h eq) (add 893 (c1701 s h eq) (add 1641 (c840 s h eq) (add 1599 (c1702 s h eq) (add 801 (c243 s h eq) (add 0 (c1866 s h eq) (nil (present s)))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1971 : Cut (present s) (2^893 ||| 2^1599) (2^677 ||| 2^629) := propagate (add 689 (c1961 s h eq) (add 851 (c250 s h eq) (add 801 (c243 s h eq) (add 628 (c1866 s h eq) (add 593 (c242 s h eq) (add 490 (c181 s h eq) (add 491 (c489 s h eq) (add 725 (c741 s h eq) (add 509 (c839 s h eq) (add 683 (c841 s h eq) (add 701 (c1896 s h eq) (add 0 (c1698 s h eq) (nil (present s)))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1972 : Cut (present s) (2^1037 ||| 2^1599) (2^1011 ||| 2^988) := propagate (add 1582 (c1925 s h eq) (add 682 (c1769 s h eq) (add 676 (c1843 s h eq) (add 851 (c250 s h eq) (add 801 (c243 s h eq) (add 628 (c1866 s h eq) (add 849 (c245 s h eq) (add 831 (c244 s h eq) (add 1600 (c1943 s h eq) (add 1744 (c1924 s h eq) (add 1558 (c1901 s h eq) (add 1035 (c525 s h eq) (add 939 (c196 s h eq) (add 508 (c490 s h eq) (add 688 (c1380 s h eq) (add 843 (c800 s h eq) (add 0 (c1762 s h eq) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1973 : Cut (present s) (2^1599) (2^1011 ||| 2^988 ||| 2^941 ||| 2^833) := propagate (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 689 (c1961 s h eq) (add 677 (c1970 s h eq) (add 629 (c1959 s h eq) (add 593 (c242 s h eq) (add 851 (c250 s h eq) (add 1013 (c268 s h eq) (add 893 (c1971 s h eq) (add 1037 (c1972 s h eq) (add 857 (c1701 s h eq) (add 491 (c488 s h eq) (add 725 (c740 s h eq) (add 683 (c890 s h eq) (add 509 (c991 s h eq) (add 701 (c1122 s h eq) (add 0 (c1698 s h eq) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1974 : Cut (present s) (2^857) (2^677 ||| 2^629) := propagate (add 689 (c1961 s h eq) (add 491 (c488 s h eq) (add 593 (c629 s h eq) (add 725 (c740 s h eq) (add 683 (c890 s h eq) (add 509 (c991 s h eq) (add 701 (c1122 s h eq) (add 0 (c1698 s h eq) (nil (present s)))))))))) (by decide +kernel)
include s h eq in
private theorem c1975 : Cut (present s) (2^683) (2^941 ||| 2^857 ||| 2^851 ||| 2^833) := propagate (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 1013 (c358 s h eq) (add 893 (c841 s h eq) (add 1037 (c892 s h eq) (add 0 (c1701 s h eq) (nil (present s)))))))) (by decide +kernel)
include s h eq in
private theorem c1976 : Cut (present s) (2^701) (2^1743 ||| 2^1599 ||| 2^988 ||| 2^941 ||| 2^851 ||| 2^833) := propagate (add 1582 (c1925 s h eq) (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 1653 (c1826 s h eq) (add 1749 (c1916 s h eq) (add 629 (c1959 s h eq) (add 677 (c1970 s h eq) (add 857 (c1974 s h eq) (add 1569 (c1964 s h eq) (add 1600 (c1943 s h eq) (add 1744 (c1924 s h eq) (add 1558 (c1901 s h eq) (add 1557 (c198 s h eq) (add 490 (c178 s h eq) (add 1013 (c360 s h eq) (add 1037 (c1123 s h eq) (add 417 (c1124 s h eq) (add 459 (c1125 s h eq) (add 489 (c1126 s h eq) (add 507 (c1127 s h eq) (add 513 (c1128 s h eq) (add 531 (c1129 s h eq) (add 591 (c1130 s h eq) (add 603 (c1131 s h eq) (add 639 (c1132 s h eq) (add 681 (c1134 s h eq) (add 687 (c1135 s h eq) (add 699 (c1136 s h eq) (add 723 (c1137 s h eq) (add 628 (c1896 s h eq) (add 893 (c1701 s h eq) (add 447 (c929 s h eq) (add 495 (c931 s h eq) (add 627 (c942 s h eq) (add 585 (c1036 s h eq) (add 1581 (c975 s h eq) (add 675 (c1133 s h eq) (add 1605 (c1048 s h eq) (add 405 (c1696 s h eq) (add 1641 (c1702 s h eq) (add 0 (c730 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1977 : Cut (present s) (2^593 ||| 2^893) (2^1743 ||| 2^1599 ||| 2^1011 ||| 2^988 ||| 2^849) := propagate (add 1582 (c1925 s h eq) (add 1653 (c1826 s h eq) (add 1749 (c1916 s h eq) (add 1600 (c1943 s h eq) (add 1744 (c1924 s h eq) (add 1558 (c1901 s h eq) (add 831 (c667 s h eq) (add 832 (c668 s h eq) (add 688 (c1372 s h eq) (add 723 (c1042 s h eq) (add 687 (c1040 s h eq) (add 1060 (c1010 s h eq) (add 1012 (c1008 s h eq) (add 976 (c1006 s h eq) (add 592 (c759 s h eq) (add 808 (c639 s h eq) (add 639 (c638 s h eq) (add 603 (c637 s h eq) (add 591 (c636 s h eq) (add 531 (c635 s h eq) (add 495 (c634 s h eq) (add 447 (c633 s h eq) (add 405 (c632 s h eq) (add 1569 (c1964 s h eq) (add 1035 (c525 s h eq) (add 916 (c345 s h eq) (add 790 (c202 s h eq) (add 1557 (c198 s h eq) (add 939 (c196 s h eq) (add 855 (c275 s h eq) (add 891 (c1031 s h eq) (add 417 (c1032 s h eq) (add 459 (c1033 s h eq) (add 507 (c1035 s h eq) (add 681 (c1039 s h eq) (add 826 (c1043 s h eq) (add 850 (c1049 s h eq) (add 874 (c1050 s h eq) (add 892 (c1051 s h eq) (add 898 (c1052 s h eq) (add 940 (c1054 s h eq) (add 1605 (c1048 s h eq) (add 628 (c1881 s h eq) (add 856 (c936 s h eq) (add 627 (c942 s h eq) (add 585 (c1036 s h eq) (add 1581 (c975 s h eq) (add 675 (c1038 s h eq) (add 699 (c1041 s h eq) (add 1641 (c1702 s h eq) (add 801 (c817 s h eq) (add 489 (c821 s h eq) (add 802 (c824 s h eq) (add 843 (c1699 s h eq) (add 513 (c1696 s h eq) (add 844 (c617 s h eq) (add 1036 (c1059 s h eq) (add 1024 (c1055 s h eq) (add 0 (c1700 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1978 : Cut (present s) (2^593) (2^1743 ||| 2^1011 ||| 2^988 ||| 2^941 ||| 2^851 ||| 2^833) := propagate (add 1582 (c1925 s h eq) (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 682 (c1769 s h eq) (add 676 (c1843 s h eq) (add 629 (c1959 s h eq) (add 677 (c1970 s h eq) (add 857 (c1974 s h eq) (add 849 (c1757 s h eq) (add 1599 (c1973 s h eq) (add 1600 (c1943 s h eq) (add 1744 (c1924 s h eq) (add 1558 (c1901 s h eq) (add 1035 (c525 s h eq) (add 939 (c196 s h eq) (add 1013 (c355 s h eq) (add 688 (c1372 s h eq) (add 831 (c667 s h eq) (add 893 (c1977 s h eq) (add 1037 (c1701 s h eq) (add 508 (c490 s h eq) (add 801 (c981 s h eq) (add 628 (c1445 s h eq) (add 843 (c800 s h eq) (add 0 (c1762 s h eq) (nil (present s))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1979 : Cut (present s) (2^725) (2^1743 ||| 2^1599 ||| 2^988) := propagate (add 1582 (c1925 s h eq) (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 1653 (c1826 s h eq) (add 1749 (c1916 s h eq) (add 1569 (c1964 s h eq) (add 1600 (c1943 s h eq) (add 1744 (c1924 s h eq) (add 1558 (c1901 s h eq) (add 1557 (c198 s h eq) (add 490 (c179 s h eq) (add 447 (c744 s h eq) (add 459 (c745 s h eq) (add 531 (c748 s h eq) (add 627 (c751 s h eq) (add 681 (c754 s h eq) (add 687 (c755 s h eq) (add 592 (c762 s h eq) (add 628 (c921 s h eq) (add 688 (c1377 s h eq) (add 508 (c1697 s h eq) (add 417 (c472 s h eq) (add 495 (c473 s h eq) (add 507 (c474 s h eq) (add 585 (c476 s h eq) (add 1641 (c654 s h eq) (add 1605 (c526 s h eq) (add 405 (c1722 s h eq) (add 1581 (c1702 s h eq) (add 0 (c215 s h eq) (nil (present s)))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1980 : Cut (present s) (2^508) (2^1743 ||| 2^1641 ||| 2^1599 ||| 2^988 ||| 2^941 ||| 2^893 ||| 2^851 ||| 2^833) := propagate (add 1582 (c1925 s h eq) (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 1653 (c1826 s h eq) (add 1749 (c1916 s h eq) (add 629 (c1959 s h eq) (add 677 (c1970 s h eq) (add 857 (c1974 s h eq) (add 1569 (c1964 s h eq) (add 1600 (c1943 s h eq) (add 1744 (c1924 s h eq) (add 1558 (c1901 s h eq) (add 1557 (c198 s h eq) (add 1037 (c490 s h eq) (add 1605 (c526 s h eq) (add 1013 (c1701 s h eq) (add 1581 (c1702 s h eq) (add 0 (c1535 s h eq) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1981 : Cut (present s) (2^491 ||| 2^592 ||| 2^1558) (2^1011 ||| 2^941 ||| 2^857 ||| 2^851 ||| 2^833) := propagate (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 893 (c489 s h eq) (add 849 (c1757 s h eq) (add 1035 (c525 s h eq) (add 939 (c196 s h eq) (add 1013 (c776 s h eq) (add 831 (c773 s h eq) (add 1037 (c1701 s h eq) (add 855 (c278 s h eq) (add 0 (c1816 s h eq) (nil (present s))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1982 : Cut (present s) (2^688) (2^1743 ||| 2^1641 ||| 2^1599 ||| 2^988 ||| 2^941 ||| 2^893 ||| 2^851 ||| 2^833) := propagate (add 1582 (c1925 s h eq) (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 1653 (c1826 s h eq) (add 1749 (c1916 s h eq) (add 629 (c1959 s h eq) (add 677 (c1970 s h eq) (add 857 (c1974 s h eq) (add 1569 (c1964 s h eq) (add 1600 (c1943 s h eq) (add 1744 (c1924 s h eq) (add 1558 (c1901 s h eq) (add 1557 (c198 s h eq) (add 1037 (c1380 s h eq) (add 1605 (c1381 s h eq) (add 1013 (c1701 s h eq) (add 1581 (c1702 s h eq) (add 0 (c1535 s h eq) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1983 : Cut (present s) (2^491) (2^1743 ||| 2^1011 ||| 2^988 ||| 2^941 ||| 2^851 ||| 2^833) := propagate (add 1582 (c1925 s h eq) (add 689 (c1961 s h eq) (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 629 (c1959 s h eq) (add 677 (c1970 s h eq) (add 857 (c1974 s h eq) (add 683 (c1975 s h eq) (add 593 (c1978 s h eq) (add 1599 (c1973 s h eq) (add 701 (c1976 s h eq) (add 725 (c1979 s h eq) (add 1641 (c1827 s h eq) (add 1600 (c1943 s h eq) (add 1744 (c1924 s h eq) (add 1558 (c1901 s h eq) (add 490 (c177 s h eq) (add 893 (c489 s h eq) (add 508 (c1980 s h eq) (add 592 (c1981 s h eq) (add 688 (c1982 s h eq) (add 628 (c1697 s h eq) (add 1013 (c926 s h eq) (add 1037 (c1445 s h eq) (add 0 (c1701 s h eq) (nil (present s))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1984 : Cut (present s) 0 (2^1743 ||| 2^1011 ||| 2^988 ||| 2^941 ||| 2^851 ||| 2^833) := propagate (add 689 (c1961 s h eq) (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 1599 (c1973 s h eq) (add 725 (c1979 s h eq) (add 629 (c1959 s h eq) (add 677 (c1970 s h eq) (add 857 (c1974 s h eq) (add 683 (c1975 s h eq) (add 701 (c1976 s h eq) (add 593 (c1978 s h eq) (add 491 (c1983 s h eq) (add 509 (c1698 s h eq) (add 1013 (c354 s h eq) (add 893 (c839 s h eq) (add 1037 (c992 s h eq) (add 0 (c1701 s h eq) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1985 : Cut (present s) (2^851) (2^677 ||| 2^629) := propagate (add 689 (c1961 s h eq) (add 491 (c487 s h eq) (add 0 (c1951 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c1986 : Cut (present s) (2^509) (2^941 ||| 2^857 ||| 2^851 ||| 2^833) := propagate (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 1013 (c354 s h eq) (add 893 (c839 s h eq) (add 1037 (c992 s h eq) (add 0 (c1701 s h eq) (nil (present s)))))))) (by decide +kernel)
include s h eq in
private theorem c1987 : Cut (present s) (2^701) (2^628) := propagate (add 490 (c178 s h eq) (add 0 (c1896 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1988 : Cut (present s) 0 (2^1011 ||| 2^988 ||| 2^941 ||| 2^833 ||| 2^491) := propagate (add 689 (c1961 s h eq) (add 676 (c1843 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 629 (c1959 s h eq) (add 677 (c1970 s h eq) (add 851 (c1985 s h eq) (add 857 (c1974 s h eq) (add 683 (c1975 s h eq) (add 1743 (c1984 s h eq) (add 593 (c308 s h eq) (add 405 (c313 s h eq) (add 417 (c314 s h eq) (add 447 (c315 s h eq) (add 459 (c316 s h eq) (add 495 (c318 s h eq) (add 531 (c319 s h eq) (add 592 (c777 s h eq) (add 628 (c966 s h eq) (add 509 (c1986 s h eq) (add 701 (c1987 s h eq) (add 725 (c1698 s h eq) (add 490 (c179 s h eq) (add 627 (c751 s h eq) (add 681 (c754 s h eq) (add 687 (c755 s h eq) (add 688 (c1377 s h eq) (add 508 (c1697 s h eq) (add 507 (c474 s h eq) (add 585 (c476 s h eq) (add 0 (c1722 s h eq) (nil (present s)))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1989 : Cut (present s) (2^833) (2^988 ||| 2^677) := propagate (add 1582 (c1925 s h eq) (add 1653 (c1826 s h eq) (add 1749 (c1916 s h eq) (add 689 (c1961 s h eq) (add 1569 (c1964 s h eq) (add 629 (c1959 s h eq) (add 1600 (c1943 s h eq) (add 1744 (c1924 s h eq) (add 1558 (c1901 s h eq) (add 1557 (c198 s h eq) (add 1581 (c214 s h eq) (add 1599 (c249 s h eq) (add 1743 (c312 s h eq) (add 683 (c888 s h eq) (add 628 (c923 s h eq) (add 593 (c644 s h eq) (add 1605 (c285 s h eq) (add 725 (c1979 s h eq) (add 701 (c1987 s h eq) (add 1641 (c1702 s h eq) (add 0 (c1827 s h eq) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1990 : Cut (present s) (2^508) (2^1011 ||| 2^988 ||| 2^941) := propagate (add 1582 (c1925 s h eq) (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 1600 (c1943 s h eq) (add 1744 (c1924 s h eq) (add 1558 (c1901 s h eq) (add 677 (c1970 s h eq) (add 833 (c1989 s h eq) (add 491 (c1988 s h eq) (add 802 (c977 s h eq) (add 801 (c974 s h eq) (add 681 (c600 s h eq) (add 1060 (c540 s h eq) (add 892 (c504 s h eq) (add 874 (c503 s h eq) (add 826 (c502 s h eq) (add 585 (c500 s h eq) (add 513 (c498 s h eq) (add 893 (c489 s h eq) (add 891 (c485 s h eq) (add 629 (c1959 s h eq) (add 851 (c1985 s h eq) (add 1743 (c1984 s h eq) (add 940 (c346 s h eq) (add 723 (c422 s h eq) (add 699 (c421 s h eq) (add 976 (c347 s h eq) (add 832 (c323 s h eq) (add 808 (c322 s h eq) (add 603 (c321 s h eq) (add 591 (c320 s h eq) (add 531 (c319 s h eq) (add 495 (c318 s h eq) (add 489 (c317 s h eq) (add 459 (c316 s h eq) (add 447 (c315 s h eq) (add 417 (c314 s h eq) (add 405 (c313 s h eq) (add 831 (c311 s h eq) (add 857 (c1974 s h eq) (add 849 (c1757 s h eq) (add 1035 (c525 s h eq) (add 916 (c345 s h eq) (add 790 (c202 s h eq) (add 939 (c196 s h eq) (add 507 (c474 s h eq) (add 850 (c480 s h eq) (add 856 (c481 s h eq) (add 1037 (c490 s h eq) (add 1012 (c538 s h eq) (add 675 (c599 s h eq) (add 1024 (c539 s h eq) (add 1013 (c1701 s h eq) (add 855 (c277 s h eq) (add 627 (c598 s h eq) (add 687 (c601 s h eq) (add 1036 (c622 s h eq) (add 843 (c1699 s h eq) (add 639 (c1696 s h eq) (add 844 (c617 s h eq) (add 898 (c611 s h eq) (add 0 (c1700 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1991 : Cut (present s) 0 (2^1011 ||| 2^988 ||| 2^941 ||| 2^851 ||| 2^833) := propagate (add 724 (c1718 s h eq) (add 682 (c1769 s h eq) (add 700 (c1717 s h eq) (add 676 (c1843 s h eq) (add 1743 (c1984 s h eq) (add 491 (c1988 s h eq) (add 405 (c313 s h eq) (add 417 (c314 s h eq) (add 447 (c315 s h eq) (add 459 (c316 s h eq) (add 489 (c317 s h eq) (add 495 (c318 s h eq) (add 531 (c319 s h eq) (add 591 (c320 s h eq) (add 603 (c321 s h eq) (add 699 (c421 s h eq) (add 723 (c422 s h eq) (add 592 (c777 s h eq) (add 628 (c966 s h eq) (add 490 (c177 s h eq) (add 513 (c498 s h eq) (add 585 (c500 s h eq) (add 681 (c600 s h eq) (add 508 (c1990 s h eq) (add 688 (c1697 s h eq) (add 507 (c1385 s h eq) (add 627 (c1387 s h eq) (add 639 (c1388 s h eq) (add 687 (c1390 s h eq) (add 675 (c1389 s h eq) (add 0 (c1696 s h eq) (nil (present s))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1992 : Cut (present s) 0 (2^988 ||| 2^941) := propagate (add 689 (c1961 s h eq) (add 629 (c1959 s h eq) (add 677 (c1970 s h eq) (add 857 (c1974 s h eq) (add 851 (c1985 s h eq) (add 833 (c1989 s h eq) (add 683 (c1975 s h eq) (add 509 (c1986 s h eq) (add 1011 (c1991 s h eq) (add 593 (c350 s h eq) (add 701 (c353 s h eq) (add 491 (c1904 s h eq) (add 725 (c1906 s h eq) (add 0 (c1698 s h eq) (nil (present s)))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1993 : Cut (present s) 0 (2^1744 ||| 2^1600 ||| 2^988) := propagate (add 1582 (c1925 s h eq) (add 1558 (c1901 s h eq) (add 939 (c196 s h eq) (add 790 (c202 s h eq) (add 916 (c345 s h eq) (add 1035 (c525 s h eq) (add 941 (c1992 s h eq) (add 855 (c276 s h eq) (add 801 (c573 s h eq) (add 831 (c574 s h eq) (add 849 (c576 s h eq) (add 891 (c577 s h eq) (add 802 (c580 s h eq) (add 832 (c581 s h eq) (add 850 (c583 s h eq) (add 856 (c584 s h eq) (add 874 (c585 s h eq) (add 892 (c586 s h eq) (add 898 (c587 s h eq) (add 940 (c589 s h eq) (add 1024 (c591 s h eq) (add 1036 (c592 s h eq) (add 1060 (c593 s h eq) (add 843 (c267 s h eq) (add 1011 (c1699 s h eq) (add 808 (c719 s h eq) (add 826 (c720 s h eq) (add 976 (c1309 s h eq) (add 1012 (c1311 s h eq) (add 844 (c1308 s h eq) (add 0 (c1700 s h eq) (nil (present s))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1994 : Cut (present s) 0 (2^1600 ||| 2^988) := propagate (add 1744 (c1924 s h eq) (add 0 (c1993 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1995 : Cut (present s) 0 (2^988) := propagate (add 1600 (c1943 s h eq) (add 0 (c1994 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1996 : Cut (present s) (2^1743) 0 := propagate (add 988 (c1995 s h eq) (add 0 (c348 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1997 : Cut (present s) (2^941) 0 := propagate (add 988 (c1995 s h eq) (add 0 (c590 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1998 : Cut (present s) (2^1013) 0 := propagate (add 988 (c1995 s h eq) (add 0 (c619 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1999 : Cut (present s) (2^593) 0 := propagate (add 988 (c1995 s h eq) (add 0 (c1007 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c2000 : Cut (present s) (2^1037) 0 := propagate (add 988 (c1995 s h eq) (add 0 (c1072 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c2001 : Cut (present s) (2^801) 0 := propagate (add 988 (c1995 s h eq) (add 0 (c1102 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c2002 : Cut (present s) (2^628) 0 := propagate (add 988 (c1995 s h eq) (add 0 (c1109 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c2003 : Cut (present s) (2^629) 0 := propagate (add 988 (c1995 s h eq) (add 0 (c1168 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c2004 : Cut (present s) (2^701) 0 := propagate (add 988 (c1995 s h eq) (add 0 (c1195 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c2005 : Cut (present s) (2^725) 0 := propagate (add 988 (c1995 s h eq) (add 0 (c1244 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c2006 : Cut (present s) (2^1011) 0 := propagate (add 988 (c1995 s h eq) (add 0 (c1310 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c2007 : Cut (present s) 0 (2^1744 ||| 2^1600 ||| 2^1035 ||| 2^939 ||| 2^855 ||| 2^849 ||| 2^843 ||| 2^831) := propagate (add 801 (c2001 s h eq) (add 725 (c2005 s h eq) (add 689 (c1961 s h eq) (add 593 (c1999 s h eq) (add 629 (c2003 s h eq) (add 701 (c2004 s h eq) (add 1011 (c2006 s h eq) (add 1013 (c1998 s h eq) (add 803 (c1811 s h eq) (add 845 (c1751 s h eq) (add 1037 (c2000 s h eq) (add 628 (c2002 s h eq) (add 1653 (c1826 s h eq) (add 1743 (c1996 s h eq) (add 1749 (c1916 s h eq) (add 1606 (c1752 s h eq) (add 1582 (c1925 s h eq) (add 941 (c1997 s h eq) (add 1569 (c1460 s h eq) (add 891 (c1699 s h eq) (add 1570 (c1524 s h eq) (add 491 (c485 s h eq) (add 509 (c835 s h eq) (add 683 (c838 s h eq) (add 893 (c1031 s h eq) (add 677 (c1698 s h eq) (add 851 (c689 s h eq) (add 857 (c690 s h eq) (add 1605 (c1614 s h eq) (add 1641 (c1613 s h eq) (add 1642 (c1110 s h eq) (add 833 (c1701 s h eq) (add 1581 (c214 s h eq) (add 1599 (c249 s h eq) (add 1750 (c1899 s h eq) (add 1557 (c1702 s h eq) (add 1558 (c198 s h eq) (add 1654 (c1703 s h eq) (add 0 (c1882 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c2008 : Cut (present s) (2^843 ||| 2^891) 0 := propagate (add 725 (c2005 s h eq) (add 689 (c1961 s h eq) (add 593 (c1999 s h eq) (add 629 (c2003 s h eq) (add 701 (c2004 s h eq) (add 1013 (c1998 s h eq) (add 803 (c1811 s h eq) (add 941 (c1997 s h eq) (add 845 (c1751 s h eq) (add 1037 (c2000 s h eq) (add 676 (c1843 s h eq) (add 628 (c2002 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 1653 (c1826 s h eq) (add 1743 (c1996 s h eq) (add 1749 (c1916 s h eq) (add 683 (c264 s h eq) (add 490 (c195 s h eq) (add 508 (c465 s h eq) (add 491 (c485 s h eq) (add 1569 (c658 s h eq) (add 509 (c835 s h eq) (add 893 (c1031 s h eq) (add 677 (c1698 s h eq) (add 851 (c689 s h eq) (add 857 (c690 s h eq) (add 1641 (c837 s h eq) (add 1605 (c1104 s h eq) (add 688 (c1393 s h eq) (add 833 (c1701 s h eq) (add 592 (c1697 s h eq) (add 1581 (c214 s h eq) (add 1599 (c249 s h eq) (add 1557 (c859 s h eq) (add 0 (c1702 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c2009 : Cut (present s) (2^677 ||| 2^833) (2^1744 ||| 2^1654 ||| 2^1641 ||| 2^1600 ||| 2^1569 ||| 2^1557 ||| 2^509 ||| 2^491) := propagate (add 941 (c1997 s h eq) (add 628 (c2002 s h eq) (add 1653 (c1826 s h eq) (add 1743 (c1996 s h eq) (add 1749 (c1916 s h eq) (add 801 (c2001 s h eq) (add 629 (c2003 s h eq) (add 1582 (c1925 s h eq) (add 1606 (c1752 s h eq) (add 1581 (c214 s h eq) (add 1750 (c1899 s h eq) (add 1599 (c249 s h eq) (add 1605 (c1702 s h eq) (add 1570 (c1855 s h eq) (add 1642 (c1272 s h eq) (add 1558 (c280 s h eq) (add 0 (c1703 s h eq) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c2010 : Cut (present s) (2^833 ||| 2^1605) (2^1577 ||| 2^1559) := propagate (add 1781 (c652 s h eq) (add 1751 (c651 s h eq) (add 1739 (c649 s h eq) (add 1661 (c524 s h eq) (add 1655 (c523 s h eq) (add 1649 (c522 s h eq) (add 1601 (c521 s h eq) (add 1595 (c520 s h eq) (add 1571 (c412 s h eq) (add 1613 (c336 s h eq) (add 1583 (c297 s h eq) (add 1607 (c300 s h eq) (add 1643 (c301 s h eq) (add 1667 (c303 s h eq) (add 1745 (c304 s h eq) (add 1793 (c307 s h eq) (add 0 (c1704 s h eq) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c2011 : Cut (present s) (2^1642) (2^688) := propagate (add 676 (c1843 s h eq) (add 682 (c1769 s h eq) (add 628 (c2002 s h eq) (add 508 (c471 s h eq) (add 0 (c1609 s h eq) (nil (present s))))))) (by decide +kernel)
include s h eq in
private theorem c2012 : Cut (present s) (2^843 ||| 2^1557) (2^1750 ||| 2^1744 ||| 2^1654 ||| 2^1642 ||| 2^1600 ||| 2^509 ||| 2^491) := propagate (add 1582 (c1925 s h eq) (add 1606 (c1752 s h eq) (add 801 (c2001 s h eq) (add 629 (c2003 s h eq) (add 628 (c2002 s h eq) (add 1558 (c198 s h eq) (add 1570 (c1703 s h eq) (add 508 (c702 s h eq) (add 0 (c1861 s h eq) (nil (present s))))))))))) (by decide +kernel)
include s h eq in
private theorem c2013 : Cut (present s) (2^677 ||| 2^833 ||| 2^843) (2^1744 ||| 2^1654 ||| 2^1600 ||| 2^851 ||| 2^509 ||| 2^491) := propagate (add 941 (c1997 s h eq) (add 801 (c2001 s h eq) (add 629 (c2003 s h eq) (add 1582 (c1925 s h eq) (add 1606 (c1752 s h eq) (add 676 (c1843 s h eq) (add 628 (c2002 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 688 (c1393 s h eq) (add 1642 (c2011 s h eq) (add 1581 (c214 s h eq) (add 1750 (c1899 s h eq) (add 1557 (c2012 s h eq) (add 1570 (c1855 s h eq) (add 1558 (c1703 s h eq) (add 1569 (c1949 s h eq) (add 592 (c774 s h eq) (add 1641 (c2009 s h eq) (add 490 (c183 s h eq) (add 508 (c654 s h eq) (add 0 (c1697 s h eq) (nil (present s))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c2014 : Cut (present s) (2^833 ||| 2^1654) (2^1035 ||| 2^939 ||| 2^891 ||| 2^855 ||| 2^849 ||| 2^831) := propagate (add 801 (c2001 s h eq) (add 1653 (c1826 s h eq) (add 1743 (c1996 s h eq) (add 1749 (c1916 s h eq) (add 1599 (c249 s h eq) (add 1581 (c214 s h eq) (add 1569 (c435 s h eq) (add 1605 (c438 s h eq) (add 1641 (c439 s h eq) (add 1557 (c1837 s h eq) (add 0 (c1702 s h eq) (nil (present s))))))))))))) (by decide +kernel)
include s h eq in
private theorem c2015 : Cut (present s) (2^677 ||| 2^833 ||| 2^843) (2^1744 ||| 2^1654 ||| 2^1600 ||| 2^851 ||| 2^491) := propagate (add 941 (c1997 s h eq) (add 628 (c2002 s h eq) (add 1582 (c1925 s h eq) (add 1606 (c1752 s h eq) (add 1653 (c1826 s h eq) (add 1743 (c1996 s h eq) (add 1749 (c1916 s h eq) (add 1581 (c214 s h eq) (add 1750 (c1899 s h eq) (add 1599 (c249 s h eq) (add 688 (c1393 s h eq) (add 1642 (c2011 s h eq) (add 509 (c2013 s h eq) (add 1641 (c816 s h eq) (add 1569 (c799 s h eq) (add 1570 (c867 s h eq) (add 1558 (c1703 s h eq) (add 1557 (c198 s h eq) (add 1605 (c280 s h eq) (add 0 (c1702 s h eq) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c2016 : Cut (present s) (2^833 ||| 2^843) (2^1744 ||| 2^1654 ||| 2^1600 ||| 2^677 ||| 2^491) := propagate (add 941 (c1997 s h eq) (add 628 (c2002 s h eq) (add 725 (c2005 s h eq) (add 689 (c1961 s h eq) (add 593 (c1999 s h eq) (add 629 (c2003 s h eq) (add 701 (c2004 s h eq) (add 1582 (c1925 s h eq) (add 1606 (c1752 s h eq) (add 1653 (c1826 s h eq) (add 1743 (c1996 s h eq) (add 1749 (c1916 s h eq) (add 1581 (c214 s h eq) (add 1750 (c1899 s h eq) (add 1599 (c249 s h eq) (add 683 (c264 s h eq) (add 1641 (c1827 s h eq) (add 509 (c1698 s h eq) (add 1642 (c996 s h eq) (add 1569 (c799 s h eq) (add 1570 (c867 s h eq) (add 1558 (c1703 s h eq) (add 1557 (c198 s h eq) (add 1605 (c285 s h eq) (add 0 (c1702 s h eq) (nil (present s))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c2017 : Cut (present s) (2^833 ||| 2^843) (2^1744 ||| 2^1654 ||| 2^1600 ||| 2^491) := propagate (add 677 (c2016 s h eq) (add 851 (c689 s h eq) (add 0 (c2015 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c2018 : Cut (present s) (2^833) (2^1744 ||| 2^1600 ||| 2^1035 ||| 2^939 ||| 2^855 ||| 2^849 ||| 2^831 ||| 2^491) := propagate (add 843 (c2007 s h eq) (add 891 (c2008 s h eq) (add 1654 (c2014 s h eq) (add 0 (c2017 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c2019 : Cut (present s) (2^677 ||| 2^843) (2^1744 ||| 2^1654 ||| 2^1600 ||| 2^833 ||| 2^491) := propagate (add 1013 (c1998 s h eq) (add 803 (c1811 s h eq) (add 941 (c1997 s h eq) (add 845 (c1751 s h eq) (add 1037 (c2000 s h eq) (add 628 (c2002 s h eq) (add 1582 (c1925 s h eq) (add 1606 (c1752 s h eq) (add 1653 (c1826 s h eq) (add 1743 (c1996 s h eq) (add 1749 (c1916 s h eq) (add 851 (c689 s h eq) (add 857 (c690 s h eq) (add 688 (c1393 s h eq) (add 509 (c1986 s h eq) (add 893 (c1701 s h eq) (add 1642 (c2011 s h eq) (add 1569 (c784 s h eq) (add 1570 (c844 s h eq) (add 1605 (c1112 s h eq) (add 592 (c1881 s h eq) (add 1641 (c840 s h eq) (add 1750 (c1056 s h eq) (add 1558 (c1703 s h eq) (add 1599 (c764 s h eq) (add 1557 (c2012 s h eq) (add 1581 (c208 s h eq) (add 0 (c1702 s h eq) (nil (present s)))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c2020 : Cut (present s) (2^843) (2^1744 ||| 2^1654 ||| 2^1600 ||| 2^833 ||| 2^491) := propagate (add 725 (c2005 s h eq) (add 689 (c1961 s h eq) (add 593 (c1999 s h eq) (add 629 (c2003 s h eq) (add 701 (c2004 s h eq) (add 941 (c1997 s h eq) (add 683 (c264 s h eq) (add 677 (c2019 s h eq) (add 857 (c1974 s h eq) (add 851 (c1985 s h eq) (add 509 (c1698 s h eq) (add 0 (c1986 s h eq) (nil (present s)))))))))))))) (by decide +kernel)
include s h eq in
private theorem c2021 : Cut (present s) (2^491) (2^833) := propagate (add 1013 (c1998 s h eq) (add 803 (c1811 s h eq) (add 941 (c1997 s h eq) (add 845 (c1751 s h eq) (add 1037 (c2000 s h eq) (add 851 (c487 s h eq) (add 857 (c488 s h eq) (add 893 (c489 s h eq) (add 0 (c1701 s h eq) (nil (present s))))))))))) (by decide +kernel)
include s h eq in
private theorem c2022 : Cut (present s) (2^843 ||| 2^1654) 0 := propagate (add 1653 (c1826 s h eq) (add 1743 (c1996 s h eq) (add 1749 (c1916 s h eq) (add 1569 (c435 s h eq) (add 1581 (c436 s h eq) (add 1599 (c437 s h eq) (add 1605 (c438 s h eq) (add 1641 (c439 s h eq) (add 1557 (c703 s h eq) (add 0 (c1702 s h eq) (nil (present s)))))))))))) (by decide +kernel)
include s h eq in
private theorem c2023 : Cut (present s) (2^843 ||| 2^1569) (2^592) := propagate (add 676 (c1843 s h eq) (add 628 (c2002 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 490 (c182 s h eq) (add 508 (c656 s h eq) (add 688 (c1944 s h eq) (add 0 (c1697 s h eq) (nil (present s))))))))))) (by decide +kernel)
include s h eq in
private theorem c2024 : Cut (present s) (2^843 ||| 2^1600) 0 := propagate (add 941 (c1997 s h eq) (add 1653 (c1826 s h eq) (add 1743 (c1996 s h eq) (add 1749 (c1916 s h eq) (add 1599 (c367 s h eq) (add 1605 (c368 s h eq) (add 592 (c766 s h eq) (add 1581 (c1935 s h eq) (add 1569 (c2023 s h eq) (add 939 (c1926 s h eq) (add 1641 (c1927 s h eq) (add 1557 (c1941 s h eq) (add 0 (c1702 s h eq) (nil (present s))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c2025 : Cut (present s) (2^843 ||| 2^1599) 0 := propagate (add 725 (c2005 s h eq) (add 1600 (c2024 s h eq) (add 1654 (c2022 s h eq) (add 939 (c246 s h eq) (add 833 (c249 s h eq) (add 1744 (c1919 s h eq) (add 491 (c2021 s h eq) (add 0 (c2020 s h eq) (nil (present s)))))))))) (by decide +kernel)
include s h eq in
private theorem c2026 : Cut (present s) (2^843 ||| 2^1605) 0 := propagate (add 1600 (c2024 s h eq) (add 1654 (c2022 s h eq) (add 1577 (c296 s h eq) (add 1744 (c1273 s h eq) (add 1559 (c1648 s h eq) (add 833 (c2010 s h eq) (add 491 (c2021 s h eq) (add 0 (c2020 s h eq) (nil (present s)))))))))) (by decide +kernel)
include s h eq in
private theorem c2027 : Cut (present s) (2^843) (2^1744 ||| 2^1654 ||| 2^1600 ||| 2^491) := propagate (add 833 (c2017 s h eq) (add 0 (c2020 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c2028 : Cut (present s) (2^843) (2^491) := propagate (add 941 (c1997 s h eq) (add 725 (c2005 s h eq) (add 1600 (c2024 s h eq) (add 1654 (c2022 s h eq) (add 1744 (c1922 s h eq) (add 0 (c2027 s h eq) (nil (present s)))))))) (by decide +kernel)
include s h eq in
private theorem c2029 : Cut (present s) (2^843) 0 := propagate (add 1606 (c1752 s h eq) (add 1582 (c1925 s h eq) (add 1653 (c1826 s h eq) (add 1743 (c1996 s h eq) (add 1749 (c1916 s h eq) (add 1654 (c2022 s h eq) (add 1600 (c2024 s h eq) (add 1599 (c2025 s h eq) (add 1605 (c2026 s h eq) (add 491 (c2028 s h eq) (add 1569 (c491 s h eq) (add 1641 (c511 s h eq) (add 833 (c2021 s h eq) (add 1750 (c513 s h eq) (add 1744 (c512 s h eq) (add 1581 (c214 s h eq) (add 1558 (c1712 s h eq) (add 1557 (c1702 s h eq) (add 0 (c198 s h eq) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c2030 : Cut (present s) (2^491) (2^1744 ||| 2^1654 ||| 2^1600) := propagate (add 1606 (c1752 s h eq) (add 1582 (c1925 s h eq) (add 1653 (c1826 s h eq) (add 1743 (c1996 s h eq) (add 1749 (c1916 s h eq) (add 1569 (c491 s h eq) (add 1641 (c511 s h eq) (add 1750 (c513 s h eq) (add 833 (c2021 s h eq) (add 1558 (c1712 s h eq) (add 1581 (c214 s h eq) (add 1599 (c249 s h eq) (add 1557 (c198 s h eq) (add 1605 (c285 s h eq) (add 0 (c1702 s h eq) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c2031 : Cut (present s) (2^849 ||| 2^1641) (2^683) := propagate (add 629 (c2003 s h eq) (add 593 (c1999 s h eq) (add 701 (c2004 s h eq) (add 689 (c1961 s h eq) (add 725 (c2005 s h eq) (add 676 (c1843 s h eq) (add 628 (c2002 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 490 (c183 s h eq) (add 508 (c654 s h eq) (add 688 (c1398 s h eq) (add 677 (c1827 s h eq) (add 592 (c1697 s h eq) (add 0 (c801 s h eq) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c2032 : Cut (present s) (2^508 ||| 2^833 ||| 2^849) (2^491) := propagate (add 725 (c2005 s h eq) (add 689 (c1961 s h eq) (add 593 (c1999 s h eq) (add 629 (c2003 s h eq) (add 701 (c2004 s h eq) (add 683 (c888 s h eq) (add 509 (c460 s h eq) (add 677 (c696 s h eq) (add 0 (c1698 s h eq) (nil (present s))))))))))) (by decide +kernel)
include s h eq in
private theorem c2033 : Cut (present s) 0 (2^1750 ||| 2^1744 ||| 2^1654 ||| 2^1600 ||| 2^1558 ||| 2^688 ||| 2^592 ||| 2^508) := propagate (add 676 (c1843 s h eq) (add 628 (c2002 s h eq) (add 700 (c1717 s h eq) (add 682 (c1769 s h eq) (add 724 (c1718 s h eq) (add 1582 (c1925 s h eq) (add 1606 (c1752 s h eq) (add 1642 (c2011 s h eq) (add 490 (c1697 s h eq) (add 1570 (c1703 s h eq) (add 0 (c184 s h eq) (nil (present s))))))))))))) (by decide +kernel)
include s h eq in
private theorem c2034 : Cut (present s) (2^833) (2^1744 ||| 2^1654 ||| 2^1600 ||| 2^1569) := propagate (add 628 (c2002 s h eq) (add 941 (c1997 s h eq) (add 1653 (c1826 s h eq) (add 1743 (c1996 s h eq) (add 1749 (c1916 s h eq) (add 725 (c2005 s h eq) (add 689 (c1961 s h eq) (add 593 (c1999 s h eq) (add 629 (c2003 s h eq) (add 701 (c2004 s h eq) (add 491 (c2030 s h eq) (add 1581 (c214 s h eq) (add 1599 (c249 s h eq) (add 855 (c272 s h eq) (add 831 (c508 s h eq) (add 939 (c509 s h eq) (add 1035 (c510 s h eq) (add 683 (c888 s h eq) (add 849 (c2018 s h eq) (add 1750 (c1899 s h eq) (add 1605 (c283 s h eq) (add 1641 (c2031 s h eq) (add 1557 (c1702 s h eq) (add 1558 (c198 s h eq) (add 592 (c859 s h eq) (add 508 (c2032 s h eq) (add 688 (c2033 s h eq) (add 509 (c1371 s h eq) (add 677 (c1394 s h eq) (add 0 (c1698 s h eq) (nil (present s)))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c2035 : Cut (present s) (2^688) (2^833 ||| 2^491) := propagate (add 725 (c2005 s h eq) (add 689 (c1961 s h eq) (add 593 (c1999 s h eq) (add 629 (c2003 s h eq) (add 701 (c2004 s h eq) (add 1013 (c1998 s h eq) (add 803 (c1811 s h eq) (add 941 (c1997 s h eq) (add 845 (c1751 s h eq) (add 1037 (c2000 s h eq) (add 509 (c1371 s h eq) (add 683 (c1374 s h eq) (add 405 (c1378 s h eq) (add 447 (c1379 s h eq) (add 495 (c1384 s h eq) (add 507 (c1385 s h eq) (add 591 (c1386 s h eq) (add 627 (c1387 s h eq) (add 639 (c1388 s h eq) (add 687 (c1390 s h eq) (add 723 (c1391 s h eq) (add 513 (c1404 s h eq) (add 585 (c1406 s h eq) (add 681 (c1408 s h eq) (add 699 (c1409 s h eq) (add 677 (c1698 s h eq) (add 675 (c419 s h eq) (add 851 (c689 s h eq) (add 857 (c690 s h eq) (add 531 (c1405 s h eq) (add 603 (c1407 s h eq) (add 489 (c1403 s h eq) (add 893 (c1701 s h eq) (add 417 (c1032 s h eq) (add 459 (c1033 s h eq) (add 0 (c1696 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c2036 : Cut (present s) (2^677) (2^893 ||| 2^833) := propagate (add 1013 (c1998 s h eq) (add 803 (c1811 s h eq) (add 941 (c1997 s h eq) (add 845 (c1751 s h eq) (add 1037 (c2000 s h eq) (add 851 (c689 s h eq) (add 857 (c690 s h eq) (add 0 (c1701 s h eq) (nil (present s)))))))))) (by decide +kernel)
include s h eq in
private theorem c2037 : Cut (present s) 0 (2^893 ||| 2^833) := propagate (add 1037 (c2000 s h eq) (add 845 (c1751 s h eq) (add 941 (c1997 s h eq) (add 803 (c1811 s h eq) (add 1013 (c1998 s h eq) (add 629 (c2003 s h eq) (add 677 (c2036 s h eq) (add 857 (c1974 s h eq) (add 851 (c1985 s h eq) (add 0 (c1701 s h eq) (nil (present s)))))))))))) (by decide +kernel)
include s h eq in
private theorem c2038 : Cut (present s) (2^1557) (2^1744 ||| 2^1654 ||| 2^1600 ||| 2^833) := propagate (add 628 (c2002 s h eq) (add 1582 (c1925 s h eq) (add 1606 (c1752 s h eq) (add 491 (c2030 s h eq) (add 688 (c2035 s h eq) (add 893 (c2037 s h eq) (add 592 (c1881 s h eq) (add 1570 (c844 s h eq) (add 1642 (c2011 s h eq) (add 1558 (c198 s h eq) (add 1750 (c895 s h eq) (add 0 (c1703 s h eq) (nil (present s)))))))))))))) (by decide +kernel)
include s h eq in
private theorem c2039 : Cut (present s) 0 (2^1744 ||| 2^1654 ||| 2^1600 ||| 2^1569) := propagate (add 628 (c2002 s h eq) (add 725 (c2005 s h eq) (add 689 (c1961 s h eq) (add 593 (c1999 s h eq) (add 629 (c2003 s h eq) (add 701 (c2004 s h eq) (add 1653 (c1826 s h eq) (add 1743 (c1996 s h eq) (add 1749 (c1916 s h eq) (add 1606 (c1752 s h eq) (add 1582 (c1925 s h eq) (add 491 (c2030 s h eq) (add 833 (c2034 s h eq) (add 688 (c2035 s h eq) (add 893 (c2037 s h eq) (add 509 (c839 s h eq) (add 683 (c841 s h eq) (add 592 (c1881 s h eq) (add 677 (c1698 s h eq) (add 1599 (c764 s h eq) (add 1605 (c1112 s h eq) (add 1641 (c840 s h eq) (add 1557 (c2038 s h eq) (add 1581 (c1702 s h eq) (add 1558 (c208 s h eq) (add 0 (c1500 s h eq) (nil (present s)))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c2040 : Cut (present s) (2^592) (2^1744 ||| 2^1654 ||| 2^1600) := propagate (add 1582 (c1925 s h eq) (add 1606 (c1752 s h eq) (add 1569 (c2039 s h eq) (add 893 (c784 s h eq) (add 833 (c2037 s h eq) (add 1750 (c662 s h eq) (add 1570 (c660 s h eq) (add 1642 (c768 s h eq) (add 1558 (c774 s h eq) (add 0 (c1703 s h eq) (nil (present s)))))))))))) (by decide +kernel)
include s h eq in
private theorem c2041 : Cut (present s) 0 (2^1744 ||| 2^1654 ||| 2^1600) := propagate (add 701 (c2004 s h eq) (add 629 (c2003 s h eq) (add 593 (c1999 s h eq) (add 689 (c1961 s h eq) (add 725 (c2005 s h eq) (add 724 (c1718 s h eq) (add 682 (c1769 s h eq) (add 700 (c1717 s h eq) (add 628 (c2002 s h eq) (add 676 (c1843 s h eq) (add 1011 (c2006 s h eq) (add 843 (c2029 s h eq) (add 491 (c2030 s h eq) (add 1569 (c2039 s h eq) (add 490 (c182 s h eq) (add 1035 (c659 s h eq) (add 893 (c784 s h eq) (add 849 (c1460 s h eq) (add 833 (c2037 s h eq) (add 508 (c2032 s h eq) (add 683 (c888 s h eq) (add 592 (c2040 s h eq) (add 688 (c1697 s h eq) (add 509 (c1371 s h eq) (add 677 (c1397 s h eq) (add 0 (c1698 s h eq) (nil (present s)))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c2042 : Cut (present s) 0 (2^1744 ||| 2^1600) := propagate (add 628 (c2002 s h eq) (add 1749 (c1916 s h eq) (add 1743 (c1996 s h eq) (add 1653 (c1826 s h eq) (add 1654 (c2041 s h eq) (add 1569 (c435 s h eq) (add 1581 (c436 s h eq) (add 1599 (c437 s h eq) (add 1605 (c438 s h eq) (add 1641 (c439 s h eq) (add 849 (c528 s h eq) (add 1035 (c529 s h eq) (add 592 (c769 s h eq) (add 688 (c1383 s h eq) (add 939 (c1876 s h eq) (add 1557 (c1702 s h eq) (add 893 (c1881 s h eq) (add 491 (c530 s h eq) (add 833 (c2037 s h eq) (add 855 (c272 s h eq) (add 831 (c508 s h eq) (add 0 (c2018 s h eq) (nil (present s)))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c2043 : Cut (present s) (2^1744) 0 := propagate (add 941 (c1997 s h eq) (add 725 (c2005 s h eq) (add 833 (c512 s h eq) (add 491 (c1922 s h eq) (add 0 (c2021 s h eq) (nil (present s))))))) (by decide +kernel)
include s h eq in
private theorem c2044 : Cut (present s) 0 (2^1600) := propagate (add 1744 (c2043 s h eq) (add 0 (c2042 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c2045 : Cut (present s) (2^833) 0 := propagate (add 1600 (c2044 s h eq) (add 0 (c364 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c2046 : Cut (present s) (2^592) 0 := propagate (add 1600 (c2044 s h eq) (add 0 (c766 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c2047 : Cut (present s) (2^491) 0 := propagate (add 1600 (c2044 s h eq) (add 941 (c1997 s h eq) (add 1037 (c2000 s h eq) (add 0 (c1940 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c2048 : Cut (present s) (2^688) 0 := propagate (add 833 (c2045 s h eq) (add 491 (c2047 s h eq) (add 0 (c2035 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c2049 : Cut (present s) 0 (2^893) := propagate (add 833 (c2045 s h eq) (add 0 (c2037 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c2050 : Cut (present s) 0 0 := propagate (add 893 (c2049 s h eq) (add 592 (c2046 s h eq) (add 628 (c2002 s h eq) (add 688 (c2048 s h eq) (add 0 (c1881 s h eq) (nil (present s))))))) (by decide +kernel)
include s h eq in
theorem close : False := c2050 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch5x32
